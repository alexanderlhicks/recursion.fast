import Lean
import RFTailLoops

open Lean Meta

namespace RFTailLowering

private def packState (ctor : Name) (values : Array Expr) : MetaM Expr := do
  let some last := values.back? | throwError "expected at least one accumulator"
  values.pop.foldrM (fun value rest => mkAppM ctor #[value, rest]) last

private def unpackState (state : Expr) (arity : Nat) : MetaM (Array Expr) := do
  let mut fields := #[]
  let mut rest := state
  for _ in [:arity - 1] do
    fields := fields.push (← mkAppM ``Prod.fst #[rest])
    rest ← mkAppM ``Prod.snd #[rest]
  return fields.push rest

private partial def extractStep (body history : Expr) (arity : Nat) : MetaM Expr := do
  let rhs ← withConfig (fun cfg => { cfg with zeta := false, zetaDelta := false }) (whnf body)
  if let .letE n ty value scope nondep := rhs then
    withLetDecl n ty value (nondep := nondep) fun x => do
      let state ← extractStep (scope.instantiate1 x) history arity
      mkLetFVars #[x] state
  else
    let .proj `PProd 0 h := rhs.getAppFn | throwError "not a direct tail call: {rhs}"
    let updates := rhs.getAppArgs
    unless h == history && updates.size == arity do throwError "unexpected tail-call arguments"
    packState ``Prod.mk updates

private structure ListLoop where
  listPos : Nat
  statePos : Array Nat
  fixedPos : Array Nat
  law : Expr

-- Recognize a direct tail call on the immediate suffix with nondependent accumulators.
private def deriveListProof (name : Name) : MetaM ListLoop := do
  let d ← getConstInfoDefn name
  lambdaTelescope d.value fun params body => do
    let .const `List.brecOn levels := body.getAppFn | throwError "expected a List.brecOn body"
    let call := body.getAppArgs
    unless call.size ≥ 5 do throwError "expected at least one accumulator"
    let paramPos (arg : Expr) : MetaM Nat := do
      let some pos := params.idxOf? arg | throwError "recursor argument is not a parameter: {arg}"
      pure pos
    let major := call[2]!
    let accumulators := call.extract 4 call.size
    let listPos ← paramPos major
    let statePos ← accumulators.mapM paramPos
    unless (Std.HashSet.ofArray (statePos.push listPos)).size == statePos.size + 1 do
      throwError "recursor arguments must be distinct parameters"
    let fixedPos := (List.range params.size).toArray.filter fun pos =>
      pos != listPos && !statePos.contains pos
    let fixed := fixedPos.map (params[·]!)
    let elemTy := call[0]!
    let motive := call[1]!
    let cases := call[3]!
    let stateTypes ← accumulators.mapM inferType
    let stateTy ← packState ``Prod stateTypes
    let xsTy ← inferType major
    let original := mkConst name (d.levelParams.map Level.param)
    let nil ← mkAppOptM ``List.nil #[some elemTy]
    let nilBelow ← whnf (mkAppN (mkConst ``List.below levels) #[elemTy, motive, nil])
    let .const `PUnit nilLevels := nilBelow | throwError "unexpected nil below: {nilBelow}"
    withLocalDeclD `s stateTy fun s => do
      let state ← unpackState s statePos.size
      let done ← whnf (mkAppN cases (#[nil, mkConst ``PUnit.unit nilLevels] ++ state))
      let finish ← mkLambdaFVars #[s] done
      let nilProof ← mkLambdaFVars #[s] (← mkEqRefl done)
      withLocalDeclD `row elemTy fun row => withLocalDeclD `tail xsTy fun tail => do
        let cons ← mkAppM ``List.cons #[row, tail]
        let historyTy := mkAppN (mkConst ``List.below levels) #[elemTy, motive, cons]
        withLocalDeclD `history historyTy fun history => do
          let update ← extractStep (mkAppN cases (#[cons, history] ++ state)) history statePos.size
          unless !(update.containsFVar history.fvarId!) && !(update.containsFVar tail.fvarId!) do
            throwError "state update depends on the recursion table or suffix"
          let step ← mkLambdaFVars #[row, s] update
          let args := (statePos.zip state).foldl (fun args (pos, value) => args.set! pos value)
            (params.set! listPos tail)
          let packed ← mkLambdaFVars #[tail, s] (mkAppN original args)
          let after := mkAppN packed #[tail, update]
          let consProof ← mkLambdaFVars #[row, tail, s] (← mkEqRefl after)
          let proof ← mkAppM ``RFTailLoop.run_eq #[packed, step, finish, nilProof, consProof]
          pure { listPos, statePos, fixedPos, law := ← mkLambdaFVars fixed proof }

/-- Add a compiler-owned curried definition and exactly one checked CSimp theorem. -/
def registerListReplacement (original target lemma : Name) : MetaM DefinitionVal := do
  let d ← getConstInfoDefn original
  let levels := d.levelParams.map Level.param
  let loop ← deriveListProof original
  let value ← forallTelescope d.type fun params _ => do
    let appliedLaw := mkAppN loop.law (loop.fixedPos.map (params[·]!))
    let some (_, _, packedTarget) := (← inferType appliedLaw).eq?
      | throwError "expected equality with packed target"
    let state ← packState ``Prod.mk (loop.statePos.map (params[·]!))
    mkLambdaFVars params (mkApp2 packedTarget params[loop.listPos]! state)
  let targetDef : DefinitionVal := { d with
    name := target, value, hints := .opaque, safety := .safe, all := [target] }
  addDecl (.defnDecl targetDef)

  let type ← mkEq (mkConst original levels) (mkConst target levels)
  let value ← forallTelescope d.type fun params _ => do
    let appliedLaw := mkAppN loop.law (loop.fixedPos.map (params[·]!))
    let listLaw ← mkAppM ``congrFun #[appliedLaw, params[loop.listPos]!]
    let state ← packState ``Prod.mk (loop.statePos.map (params[·]!))
    let stateLaw ← mkAppM ``congrFun #[listLaw, state]
    params.foldrM (fun param proof => do
      mkAppM ``funext #[← mkLambdaFVars #[param] proof]) stateLaw
  addDecl (.thmDecl { name := lemma, levelParams := d.levelParams, type, value })
  Compiler.CSimp.add lemma .global
  pure targetDef

/-- Elaborate a fixed organizer definition and register it only after kernel equality succeeds. -/
def registerRecipe (source : String) (original target lemma : Name) : MetaM DefinitionVal := do
  let env ← getEnv
  let d ← getConstInfoDefn original
  unless d.levelParams.isEmpty do throwError "unexpected universes in {original}"
  for name in #[target, Compiler.mkUnsafeRecName target, lemma] do
    if env.contains name then throwError "replacement declaration already exists: {name}"
  let fileName := "<checked-badge organizer recipe>"
  let cmd ← ofExcept <| Parser.runParserCategory env `command source fileName
  let ctx : Elab.Command.Context := {
    fileName, fileMap := FileMap.ofString source, snap? := none, cancelTk? := none }
  let opts := (← getOptions).setBool `autoImplicit false |>.setBool `Elab.async false
  let (_, state) ← (Elab.Command.elabCommand cmd ctx).run (Elab.Command.mkState env {} opts)
  if state.messages.hasErrors then
    let errors ← state.messages.toList.mapM (·.data.toString)
    throwError "organizer recipe elaboration failed: {String.intercalate "\n" errors}"
  setEnv state.env
  let replacement ← getConstInfoDefn target
  let type ← mkEq (mkConst original) (mkConst target)
  let value ← mkEqRefl (mkConst target)
  addDecl (.thmDecl { name := lemma, levelParams := [], type, value })
  Compiler.CSimp.add lemma .global
  pure replacement
end RFTailLowering
