/-
Experimental compiler for a solution export retained by `evaluate.py --capture-checked-export`.

Verify its SHA-256 against the certificate receipt before invoking this tool. Run it in a fresh
sandbox with the pinned Lean toolchain, pinned comparator and organizer artifacts on `LEAN_PATH`.
The export is data. No entry source, compiled artifact or environment extension is loaded.
The `field` option also loads the organizer's pinned CompPoly BF64 modules.
The `--half-leaf` profile loads those modules and checks the loop replacements
against the exported declarations before using them for native code generation.
The emitted C links against the native organizer artifacts for the selected imports.
-/
import Lean
import Comparator
import Export.Parse
import RFTailLowering

open Lean

namespace RFCheckedBadge

private def submissionName : Name := `RecursionFast.Challenge.submission
private def certificateName : Name := `RecursionFast.Challenge.certified
private def badgeModule : Name := `RFBadgeChecked
private def trustedImports (field halfLeaf : Bool) : Array Import := Id.run do
  let basic := #[{ module := `RecursionFast.Badge }, { module := `RecursionFast.Library.WitnessSending }]
  let imports := if field then
    basic ++ #[{ module := `CompPoly.Fields.Binary.BF64.Ext3 }, { module := `CompPoly.Fields.Binary.BF64.Bytes }]
    else basic
  return if halfLeaf then imports.push { module := `RFTailLoops } else imports

private def checkedField (constructor root : Expr) (index : Nat) (name : Name)
    (reduce := false) : CoreM Expr := do
  let some reduced := constructor.getAppArgs[index]?
    | throwError "missing submission field {index}"
  let env ← getEnv
  let reduced ← if reduce then ofExceptKernelException (Kernel.whnf env {} reduced) else pure reduced
  let field := Expr.proj `RecursionFast.Submission index root
  let fieldType ← ofExceptKernelException (Kernel.check env {} field)
  let type := mkApp3 (mkConst ``Eq [Level.succ Level.zero]) fieldType field reduced
  let value := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) fieldType reduced
  match env.toKernelEnv.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none with
  | .ok _ => pure reduced
  | .error e => throwError "projection check failed: {e.toMessageData {}}"

-- Lean4export drops metadata and normalizes the non-dependent let hint. Compare pinned
-- imports in that same representation, retaining declaration kinds and recursor shapes.
private partial def exportExpr (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ body => some (exportExpr body)
    | e@(.letE _ type value body true) =>
      some (exportExpr (e.updateLet! type value body false))
    | _ => none

private def canonical (info : ConstantInfo) : ConstantInfo :=
  match info with
  | .axiomInfo d => .axiomInfo { d with type := exportExpr d.type }
  | .defnInfo d => .defnInfo { d with type := exportExpr d.type, value := exportExpr d.value }
  | .thmInfo d => .thmInfo { d with type := exportExpr d.type, value := exportExpr d.value }
  | .opaqueInfo d => .opaqueInfo { d with type := exportExpr d.type, value := exportExpr d.value }
  | .quotInfo d => .quotInfo { d with type := exportExpr d.type }
  | .inductInfo d => .inductInfo { d with type := exportExpr d.type }
  | .ctorInfo d => .ctorInfo { d with type := exportExpr d.type }
  | .recInfo d => .recInfo { d with
      type := exportExpr d.type
      rules := d.rules.map fun r => { r with rhs := exportExpr r.rhs } }

-- The compiler treats the generated cases eliminators specially. Check the declaration against
-- Lean's own constructor before restoring that tag. Other entrant extensions are absent.
private def restoreCases (localDecls : Std.HashMap Name ConstantInfo) : CoreM Unit := do
  for (name, info) in localDecls do
    let .defnInfo actual := info | continue
    let .str inductiveName "casesOn" := name | continue
    let some (.inductInfo _) := localDecls[inductiveName]? | continue
    match Lean.mkCasesOnImp (← getEnv).toKernelEnv inductiveName with
    | .ok (.defnDecl generated) =>
      unless actual.levelParams == generated.levelParams &&
          exportExpr actual.type == exportExpr generated.type &&
          exportExpr actual.value == exportExpr generated.value && actual.safety == generated.safety do
        throwError "cases eliminator differs from Lean's generated definition: {name}"
      modifyEnv (Lean.markAuxRecursor · name)
    | _ => throwError "failed to reconstruct {name}"

private def sparseShape (type : Expr) : MetaM (Name × Array Name) := do
  Meta.forallTelescope type fun args result => do
    let some major := result.getAppArgs.back? | throwError "sparse cases eliminator lacks a major premise"
    let some discrPos := args.idxOf? major | throwError "sparse cases eliminator has an invalid major premise"
    let some indName := (← Meta.inferType major).getAppFn.constName?
      | throwError "sparse cases eliminator lacks an inductive type"
    let alts := args[(discrPos + 1)...(args.size - 1)].toArray
    let ctors ← alts.mapM fun alt => do
      Meta.forallTelescope (← Meta.inferType alt) fun _ result => do
        let some major := result.getAppArgs.back? | throwError "sparse alternative lacks an argument"
        let some ctor := major.getAppFn.constName? | throwError "sparse alternative lacks a constructor"
        pure ctor
    pure (indName, ctors)

-- A sparse eliminator computes by a primitive recursor in the kernel. Recover the compiler tag
-- only if the organizer's constructor produces the same type and definition.
private def restoreSparseCases (localDecls : Std.HashMap Name ConstantInfo) : CoreM Unit := do
  for (name, info) in localDecls do
    let .defnInfo actual := info | continue
    let .str _ suffix := name | continue
    unless suffix.startsWith "_sparseCasesOn_" do continue
    let (indName, ctors) ← (sparseShape actual.type).run'
    let generated ← withEnv (← getEnv) <| Meta.MetaM.run' do
      let generated ← Meta.mkSparseCasesOn indName ctors
      getConstInfoDefn generated
    unless actual.levelParams == generated.levelParams &&
        exportExpr actual.type == exportExpr generated.type &&
        exportExpr actual.value == exportExpr generated.value && actual.safety == generated.safety do
      throwError "sparse cases eliminator differs from Lean's generated definition: {name}"
    modifyEnv (Lean.markSparseCasesOn · name)

private partial def runtimeDefs (localDecls : Std.HashMap Name ConstantInfo)
    (todo : List Name) (seen : NameSet := {}) (defs : NameSet := {}) : CoreM NameSet := do
  match todo with
  | [] => pure defs
  | name :: remaining =>
    if seen.contains name then
      return ← runtimeDefs localDecls remaining seen defs
    let seen := seen.insert name
    let some (.defnInfo info) := localDecls[name]? | return ← runtimeDefs localDecls remaining seen defs
    unless info.safety == .safe do throwError "unsupported safety of {name}"
    if ← Compiler.LCNF.shouldGenerateCode name then
      let decl ← Compiler.LCNF.CompilerM.run (Compiler.LCNF.toDecl name)
      let found ← IO.mkRef ([] : List Name)
      decl.value.forCodeM fun code => code.forM fun part => do
        if let .let binding _ := part then
          if let .const dep .. := binding.value then
            found.modify fun names => dep :: names
      runtimeDefs localDecls ((← found.get) ++ remaining) seen (defs.insert name)
    else
      runtimeDefs localDecls remaining seen defs

private partial def declarationClosure (locals : Std.HashMap Name ConstantInfo)
    (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | name :: rest =>
    if seen.contains name then declarationClosure locals rest seen else
    match locals[name]? with
    | none => declarationClosure locals rest seen
    | some decl =>
      let deps := match decl with
        | .inductInfo info => info.all ++ decl.getUsedConstantsAsSet.toList
        | .recInfo info => info.rules.map (·.ctor) ++ decl.getUsedConstantsAsSet.toList
        | _ => decl.getUsedConstantsAsSet.toList
      declarationClosure locals (deps ++ rest) (seen.insert name)

private def reconstruct (exported : Export.ExportedEnv) (locals : Std.HashMap Name ConstantInfo)
    (needed : NameSet) : CoreM Unit := do
  for name in exported.constOrder do
    unless needed.contains name do continue
    if (Compiler.isUnsafeRecName? name).isSome then
      throwError "compiler-reserved declaration {name}"
    let decl := locals[name]!
    match decl with
    | .defnInfo info =>
      unless info.safety == .safe do throwError "unsupported definition {name}"
      addDecl (.defnDecl info)
    | .thmInfo info => addDecl (.thmDecl info)
    | .inductInfo info =>
      if !(← getEnv).contains name then
        let types ← info.all.mapM fun indName => do
          let ind := locals[indName]!.inductiveVal!
          let ctors := ind.ctors.map fun ctr => { name := ctr, type := locals[ctr]!.type : Constructor }
          pure { name := indName, type := ind.type, ctors }
        addDecl (.inductDecl info.levelParams info.numParams types false)
        Compiler.compile info.all.toArray
    | .ctorInfo _ | .recInfo _ =>
      let some generated := (← getEnv).find? name | throwError "missing generated declaration {name}"
      unless canonical generated == canonical decl do throwError "generated declaration differs from export: {name}"
    | _ => throwError "unsupported declaration {name}"

private def approvePreludeLoop (runtime : Std.HashMap Name ConstantInfo)
    (original target law : Name) : MetaM Unit := do
  let some (.defnInfo info) := runtime[original]? | throwError "missing verifier definition {original}"
  unless info.levelParams.isEmpty do throwError "unexpected universes in {original}"
  let target := mkConst target
  let type ← Meta.mkEq (mkConst original) target
  let value ← Meta.mkEqRefl target
  addDecl (.thmDecl { name := law, levelParams := [], type, value })
  Compiler.CSimp.add law .global
  IO.println s!"Kernel checked the replacement for {original}"

-- This fixed organizer source lets Lean generate a native structural loop for guarded branches.
-- The recipe resolves against reconstructed kernel definitions and supplies no entrant metadata.
private def tplOkRecipe : String := r#"
def RFBadgeChecked.tplOkTail (size nInK : Nat) :
    List Lvm.Loop.Row → List (Option Nat) → List Lvm.Typed.CSrc → List Lvm.Typed.CSrc → Nat → Bool
  | [], cr, sK, sE, _ => cr.isEmpty && sK.isEmpty && sE.isEmpty
  | _ :: _, [], _, _, _ => false
  | r :: rs, c :: cr, sK, sE, rC =>
    let isC := Lvm.Typed.Row.isCon r
    let okC := Lvm6.Gsp.conOk c isC rC
    let rC' := if isC then rC + 1 else rC
    match Lvm.Loop.Row.writes r, sK, sE with
    | some .K, s :: sK', _ =>
      okC && Lvm6.Gsp.srcOkH r size nInK s && RFBadgeChecked.tplOkTail size nInK rs cr sK' sE rC'
    | some .E, _, s :: sE' =>
      okC && Lvm6.Gsp.srcOkH r size nInK s && RFBadgeChecked.tplOkTail size nInK rs cr sK sE' rC'
    | none, _, _ => okC && RFBadgeChecked.tplOkTail size nInK rs cr sK sE rC'
    | _, _, _ => false
"#

-- Recreate the match in the organizer environment so it consumes the state directly.
-- Name the checked subtraction instance because its entrant attribute is not replayed.
private def stepKRecipe : String := r#"
def RFBadgeChecked.stepKOwned (ks : Array Nat) (ix : Lvm6.V.SlotIx) (st : Lvm6.V.CS)
    (q : Lvm6.V.Q4) : Lvm6.V.CS :=
  let ok := st.ok && (decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20))
  let k := Lvm6.V.idxOf q.2.1 q.2.2.1 q.2.2.2
  match Lvm6.V.findKs ks ix k with
  | some i => ⟨ok, st.D.modify i (fun d => @Sub.sub Lvm.FE2 Lvm.FE2.instSub d q.1), st.side⟩
  | none => ⟨ok, st.D, (q.1, k) :: st.side⟩
"#

private def tplOkLNRecipe : String := r#"
def RFBadgeChecked.tplOkLNTail (dims : List Nat) (tK tE : Nat) : Nat → Nat → List Lvm.Loop.Row → Bool
  | _, _, [] => true
  | k, e, r :: rs =>
    (Lvm6.Gsp.rowOkH k e dims tK tE r && Lvm6.Gsp.rowNoE3BH r) &&
      RFBadgeChecked.tplOkLNTail dims tK tE (k + Lvm6.Gsp.wF .K r) (e + Lvm6.Gsp.wF .E r) rs
"#

private def allRkRecipe : String := r#"
def RFBadgeChecked.allRkTail (f : Lvm.Loop.Row → Nat → Bool) : List Lvm.Loop.Row → Nat → Bool
  | [], _ => true
  | r :: rs, k => f r k && RFBadgeChecked.allRkTail f rs (k + Lvm6.Gsp.wF .K r)
"#

private def anyRkRecipe : String := r#"
def RFBadgeChecked.anyRkTail (f : Lvm.Loop.Row → Nat → Bool) : List Lvm.Loop.Row → Nat → Bool
  | [], _ => false
  | r :: rs, k => f r k || RFBadgeChecked.anyRkTail f rs (k + Lvm6.Gsp.wF .K r)
"#

private def twinsTplRecipe : String := r#"
def RFBadgeChecked.twinsTplTail : List Lvm.Loop.Row → Bool
  | [] => true
  | [r] =>
    match r.op with
    | .e2 _ _ => false
    | _ => true
  | r :: r' :: rs =>
    match r.op with
    | .e2 f false =>
      letI : DecidableEq Lvm.Loop.Op := Lvm.Loop.instDecidableEqOp
      letI : DecidableEq Lvm.Loop.Addr := Lvm.Loop.instDecidableEqAddr
      letI : DecidableEq Lvm.Loop.Ty := Lvm.Loop.instDecidableEqTy
      r'.op == .e2 f true && r'.args == r.args && r'.ty == r.ty && RFBadgeChecked.twinsTplTail rs
    | .e2 _ true => false
    | _ => RFBadgeChecked.twinsTplTail (r' :: rs)
"#

-- Preserve the early exit once the exponent is exhausted. Running Nat.brecOn instead would
-- build its recursion table up to the original fuel before any of the squarings.
private def powKRecipe : String := r#"
def RFBadgeChecked.powKTail : Nat → Lvm.FK → Nat → Lvm.FK → Lvm.FK
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else
      RFBadgeChecked.powKTail k (Lvm.FK.sq b) (e / 2) (if e % 2 = 1 then Lvm.FK.mul acc b else acc)
"#

private def powE2Recipe : String := r#"
def RFBadgeChecked.powE2Tail : Nat → Lvm.FE2 → Nat → Lvm.FE2 → Lvm.FE2
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else
      RFBadgeChecked.powE2Tail k (Lvm.FE2.sq b) (e / 2) (if e % 2 = 1 then Lvm.FE2.mul acc b else acc)
"#

-- Recompile the hot well-founded loops so their native bodies carry the words in registers
-- and Lean can specialize the calls on the supplied functions.
private def goSumURecipe : String := r#"
@[specialize] def RFBadgeChecked.goSumUTail (f : Nat → Lvm6.V.U6) (a b : Nat)
    (l0 l1 lm h0 h1 hm : UInt64) : Lvm6.V.U6 :=
  if a < b then
    let u := f a
    RFBadgeChecked.goSumUTail f (a + 1) b
      (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
  else ⟨l0, l1, lm, h0, h1, hm⟩
termination_by b - a
decreasing_by omega
"#

private def memGoRecipe : String := r#"
@[specialize] def RFBadgeChecked.memGoTail (MV : Array Lvm.FE2) (MK : Array Nat) (fm : Nat → Lvm.FE2)
    (mk : Array Nat) (e j : Nat) (re im : Lvm.FK) : Lvm.FE2 :=
  if j < e then
    let v := Lvm6.V.rd MV MK fm (mk.getD j 0)
    RFBadgeChecked.memGoTail MV MK fm mk e (j + 1) (Lvm.FK.add re v.re) (Lvm.FK.add im v.im)
  else ⟨re, im⟩
termination_by e - j
decreasing_by omega
"#

private def bkGoURecipe : String := r#"
@[specialize] def RFBadgeChecked.bkGoUTail (b : Lvm6.V.FBk) (KV MV : Array Lvm.FE2) (KK MK : Array Nat)
    (fk fm : Nat → Lvm.FE2) (g : Nat) (l0 l1 lm h0 h1 hm : UInt64) : Lvm6.V.U6 :=
  if g < b.gk.size then
    let sm := Lvm6.V.memGo MV MK fm b.mm (b.off.getD (g + 1) 0) (b.off.getD g 0) ⟨0⟩ ⟨0⟩
    let u := Lvm6.V.m2U (Lvm6.V.rd KV KK fk (b.gk.getD g 0)) sm
    RFBadgeChecked.bkGoUTail b KV MV KK MK fk fm (g + 1)
      (l0 ^^^ u.l0) (l1 ^^^ u.l1) (lm ^^^ u.lm) (h0 ^^^ u.h0) (h1 ^^^ u.h1) (hm ^^^ u.hm)
  else ⟨l0, l1, lm, h0, h1, hm⟩
termination_by b.gk.size - g
decreasing_by omega
"#

private def flushGoURecipe : String := r#"
@[specialize] def RFBadgeChecked.flushGoUTail {α : Type} (es : Array α) (same : α → α → Bool)
    (g : α → Lvm6.V.U6) (F : α → Lvm.FE2 → Lvm6.V.U6) (i : Nat) (r : α)
    (a0 a1 am b0 b1 bm c0 c1 cm d0 d1 dm : UInt64) : Lvm6.V.U6 :=
  if h : i < es.size then
    let t := es[i]
    let u := g t
    if same r t then
      RFBadgeChecked.flushGoUTail es same g F (i + 1) r (a0 ^^^ u.l0) (a1 ^^^ u.l1) (am ^^^ u.lm)
        (b0 ^^^ u.h0) (b1 ^^^ u.h1) (bm ^^^ u.hm) c0 c1 cm d0 d1 dm
    else
      let w := F r (Lvm6.V.U6.mk a0 a1 am b0 b1 bm).fin
      RFBadgeChecked.flushGoUTail es same g F (i + 1) t u.l0 u.l1 u.lm u.h0 u.h1 u.hm
        (c0 ^^^ w.l0) (c1 ^^^ w.l1) (cm ^^^ w.lm) (d0 ^^^ w.h0) (d1 ^^^ w.h1) (dm ^^^ w.hm)
  else (Lvm6.V.U6.mk c0 c1 cm d0 d1 dm).add (F r (Lvm6.V.U6.mk a0 a1 am b0 b1 bm).fin)
termination_by es.size - i
decreasing_by all_goals omega
"#

private def findGoRecipe : String := r#"
def RFBadgeChecked.findGoTail (ka : Array (Lvm.FE2 × Nat)) (pos : Array Nat) (k : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | p, n + 1 =>
    let i := pos.getD p 0
    if decide (i < ka.size) && (ka.getD i (⟨⟨0⟩, ⟨0⟩⟩, 0)).2 == k then some i
    else RFBadgeChecked.findGoTail ka pos k (p + 1) n
"#

private def kSumStRecipe : String := r#"
def RFBadgeChecked.kSumStTail (T : Array Lvm.FE2) (s d : Nat) : Nat → UInt64 → UInt64 → Lvm.FE2
  | 0, r, i => ⟨⟨r⟩, ⟨i⟩⟩
  | c + 1, r, i =>
    let v := T.getD (s + d * c) ⟨⟨0⟩, ⟨0⟩⟩
    RFBadgeChecked.kSumStTail T s d c (r ^^^ v.re.val) (i ^^^ v.im.val)
"#

private def val8Recipe : String := r#"
@[specialize] def RFBadgeChecked.val8Hoisted (k : Lvm6.V.CTpl) (fa : Nat → Lvm.FE2)
    (m b : List Lvm.FE2) (ka kb : Array (Array Lvm.FE2 × Nat))
    (fcvR fwR hwR lwR : Nat → Lvm.FE2) : Lvm.FE2 :=
  let T := Lvm6.V.twT b
  let mt := m.take k.a
  let bt := b.take k.bb
  let btTail := bt.tail
  let b0 := b.headD ⟨⟨0⟩, ⟨0⟩⟩
  let b1 := Lvm.FE2.add ⟨⟨1⟩, ⟨0⟩⟩ b0
  let xt := ka.getD k.a (#[], 0)
  let yt := kb.getD k.bb (#[], 0)
  let xlo : Nat → Lvm.FE2 := fun i => Lvm6.V.klF xt.1 xt.2 mt i
  let ytl : Nat → Lvm.FE2 := fun c => Lvm6.V.klF yt.1 yt.2 btTail c
  let ylo : Nat → Lvm.FE2 := fun w => Lvm6.V.mulE (if w % 2 = 1 then b0 else b1) (ytl (w / 2))
  let yod : Nat → Lvm.FE2 := fun c => Lvm.FE2.add (ylo (2 * c + 1)) (Lvm.Typed.KT.mX (ylo (2 * c + 2)))
  let hw0 : Nat → Lvm.FE2 := fun q => if q = 1 then b0 else b1
  let lw0 : Nat → Lvm.FE2 := fun w => ytl (w / 2)
  Lvm6.V.clsCombF2 k.n ((m.drop k.a).take k.L) ((b.drop k.bb).take k.L) (k.XH m) (k.YH b)
    (Lvm6.V.rsumK8 k.t0 fa T xlo ytl yod ylo mt btTail (· % 2) hw0 lw0)
    (Lvm6.V.rsumK8 k.t1 fa T xlo ytl yod ylo mt btTail (· % 2) hw0 lw0)
    (Lvm6.V.rsumK8 k.t2 fa T xlo fcvR (fun c => Lvm.FE2.add (fwR (2 * c + 1)) (Lvm.Typed.KT.mX (fwR (2 * c + 2))))
      fwR mt b.tail (· / 2048) hwR lwR)
"#

private def orderedDefs (order : Array Name) (names : NameSet)
    (loops : Array (Name × DefinitionVal)) : Array Name :=
  let replacements := loops.foldl (fun (table : Std.HashMap Name Name) (original, info) =>
    table.insert original info.name) {}
  order.foldl (fun defs name =>
    let defs := if names.contains name then defs.push name else defs
    if let some target := replacements[name]? then
      if names.contains target then defs.push target else defs
    else defs) (#[] : Array Name)

private def compileInOrder (defs : Array Name) : CoreM Unit := do
  IO.println s!"Compiling {defs.size} definitions"
  -- Export order puts dependencies first, so specialization can use already compiled callees.
  for name in defs do
    Compiler.compile #[name]

private def halfLeafLoops (runtime : Std.HashMap Name ConstantInfo) (order : Array Name) :
    CoreM (Array (Name × DefinitionVal) × NameSet) := do
  -- Only this organizer profile adds optimization hints to replayed definitions.
  for name in #[`Lvm.Loop.Build.BM.bind, `Lvm6.BF.St.push, `Lvm6.BF.FM.bind, `Lvm6.V.rd,
      `Lvm6.V.bmul64, `Lvm6.V.rev64, `Lvm6.V.m2B, `Lvm6.V.m2U, `Lvm6.V.U6.fin, `Lvm6.V.sumU] do
    if runtime.contains name then
      setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) name .inline))
  Meta.MetaM.run' do
    approvePreludeLoop runtime `Lvm6.LayData.ofHexGo ``RFTailLoop.decodeHex `RFBadgeChecked.decodeHex_eq
    approvePreludeLoop runtime `Lvm6.V.hexGo ``RFTailLoop.decodePhiHex `RFBadgeChecked.decodePhiHex_eq
    approvePreludeLoop runtime `Lvm6.V.phbGo ``RFTailLoop.decodePhiTokens `RFBadgeChecked.decodePhiTokens_eq
    approvePreludeLoop runtime `Lvm6.V.foldRange ``RFTailLoop.foldRange `RFBadgeChecked.foldRange_eq
    approvePreludeLoop runtime `Lvm.Typed.K.FL.bsRec ``RFTailLoop.findOwner `RFBadgeChecked.findOwner_eq
    approvePreludeLoop runtime `Lvm6.V.findGoK ``RFTailLoop.findKey `RFBadgeChecked.findKey_eq
    approvePreludeLoop runtime `Lvm6.V.lowerB ``RFTailLoop.lowerBound `RFBadgeChecked.lowerBound_eq
    let loops := #[(`Lvm6.Node.Mb.rdGo, `RFBadgeChecked.rdGoTail, `RFBadgeChecked.rdGoTail_eq),
      (`Lvm6.Node.Mb.capGo, `RFBadgeChecked.capGoTail, `RFBadgeChecked.capGoTail_eq),
      (`Lvm6.Gsp.cntGo, `RFBadgeChecked.cntGoTail, `RFBadgeChecked.cntGoTail_eq),
      (`Lvm6.Gsp.twGo, `RFBadgeChecked.twGoTail, `RFBadgeChecked.twGoTail_eq),
      (`Lvm6.BF.pushAll, `RFBadgeChecked.pushAllTail, `RFBadgeChecked.pushAllTail_eq)]
    let mut replacements ← loops.mapM fun (original, target, law) => do
      unless runtime.contains original do throwError "missing verifier definition {original}"
      let replacement ← RFTailLowering.registerListReplacement original target law
      IO.println s!"Kernel checked the replacement for {original}"
      pure (original, replacement)
    let recipes : Array (Name × Name × Name × String × List Name) := #[
      (`Lvm.FK.powGo, `RFBadgeChecked.powKTail, `RFBadgeChecked.powKTail_eq, powKRecipe,
        [`Lvm.FK.sq, `Lvm.FK.mul]),
      (`Lvm.FE2.powGo, `RFBadgeChecked.powE2Tail, `RFBadgeChecked.powE2Tail_eq, powE2Recipe,
        [`Lvm.FE2.sq, `Lvm.FE2.mul]),
      (`Lvm6.V.goSumU, `RFBadgeChecked.goSumUTail, `RFBadgeChecked.goSumUTail_eq, goSumURecipe,
        [`Lvm6.V.U6.l0, `Lvm6.V.U6.l1, `Lvm6.V.U6.lm, `Lvm6.V.U6.h0, `Lvm6.V.U6.h1, `Lvm6.V.U6.hm]),
      (`Lvm6.V.memGo, `RFBadgeChecked.memGoTail, `RFBadgeChecked.memGoTail_eq, memGoRecipe,
        [`Lvm6.V.rd, `Lvm.FK.add, `Lvm.FE2.re, `Lvm.FE2.im]),
      (`Lvm6.V.bkGoU, `RFBadgeChecked.bkGoUTail, `RFBadgeChecked.bkGoUTail_eq, bkGoURecipe,
        [`Lvm6.V.memGo, `Lvm6.V.rd, `Lvm6.V.m2U, `Lvm6.V.FBk.gk, `Lvm6.V.FBk.mm, `Lvm6.V.FBk.off]),
      (`Lvm6.V.flushGoU, `RFBadgeChecked.flushGoUTail, `RFBadgeChecked.flushGoUTail_eq, flushGoURecipe,
        [`Lvm6.V.U6.add, `Lvm6.V.U6.fin]),
      (`Lvm6.V.findGo, `RFBadgeChecked.findGoTail, `RFBadgeChecked.findGoTail_eq, findGoRecipe, []),
      (`Lvm6.V.kSumSt, `RFBadgeChecked.kSumStTail, `RFBadgeChecked.kSumStTail_eq, kSumStRecipe,
        [`Lvm.FE2.re, `Lvm.FE2.im, `Lvm.FK.val]),
      (`Lvm6.Gsp.tplOkH, `RFBadgeChecked.tplOkTail, `RFBadgeChecked.tplOkTail_eq, tplOkRecipe,
        [`Lvm.Typed.Row.isCon, `Lvm.Loop.Row.writes, `Lvm6.Gsp.conOk, `Lvm6.Gsp.srcOkH]),
      (`Lvm6.V.stepK, `RFBadgeChecked.stepKOwned, `RFBadgeChecked.stepKOwned_eq, stepKRecipe,
        [`Lvm6.V.idxOf, `Lvm6.V.findKs, `Lvm.FE2.instSub, `Lvm6.V.CS.ok, `Lvm6.V.CS.D, `Lvm6.V.CS.side]),
      (`Lvm6.Gsp.tplOkLN, `RFBadgeChecked.tplOkLNTail, `RFBadgeChecked.tplOkLNTail_eq, tplOkLNRecipe,
        [`Lvm6.Gsp.rowOkH, `Lvm6.Gsp.rowNoE3BH, `Lvm6.Gsp.wF]),
      (`Lvm6.Gsp.allRk, `RFBadgeChecked.allRkTail, `RFBadgeChecked.allRkTail_eq, allRkRecipe, [`Lvm6.Gsp.wF]),
      (`Lvm6.Gsp.anyRk, `RFBadgeChecked.anyRkTail, `RFBadgeChecked.anyRkTail_eq, anyRkRecipe, [`Lvm6.Gsp.wF]),
      (`Lvm6.Gsp.twinsTplH, `RFBadgeChecked.twinsTplTail, `RFBadgeChecked.twinsTplTail_eq, twinsTplRecipe,
        [`Lvm.Loop.instDecidableEqOp, `Lvm.Loop.instDecidableEqAddr, `Lvm.Loop.instDecidableEqTy]),
      (`Lvm6.V.CTpl.val8, `RFBadgeChecked.val8Hoisted, `RFBadgeChecked.val8Hoisted_eq, val8Recipe,
        [`Lvm6.V.twT, `Lvm6.V.klF, `Lvm6.V.mulE, `Lvm.Typed.KT.mX, `Lvm6.V.clsCombF2,
          `Lvm6.V.CTpl.XH, `Lvm6.V.CTpl.YH, `Lvm6.V.rsumK8, `Lvm.FE2.add,
          `Lvm6.V.CTpl.a, `Lvm6.V.CTpl.bb, `Lvm6.V.CTpl.n, `Lvm6.V.CTpl.L,
          `Lvm6.V.CTpl.t0, `Lvm6.V.CTpl.t1, `Lvm6.V.CTpl.t2])]
    let mut runtime := replacements.foldl (fun defs (_, info) => defs.insert info.name (.defnInfo info)) runtime
    let mut precompiled : NameSet := {}
    for (original, target, law, recipe, roots) in recipes do
      unless runtime.contains original do throwError "missing verifier definition {original}"
      -- Source elaboration compiles the recipe immediately and needs these native signatures.
      let deps ← runtimeDefs runtime roots
      let pending := (orderedDefs order deps replacements).filter fun name => !precompiled.contains name
      compileInOrder pending
      let replacement ← RFTailLowering.registerRecipe recipe original target law
      IO.println s!"Kernel checked the replacement for {original}"
      precompiled := pending.foldl (·.insert ·) (precompiled.insert replacement.name)
      runtime := runtime.insert replacement.name (.defnInfo replacement)
      replacements := replacements.push (original, replacement)
    pure (replacements, precompiled)

private def compile (exported : Export.ExportedEnv) (trusted : Environment) (halfLeaf : Bool) : CoreM String := do
  let differences := exported.constOrder.filter fun name =>
    if let some pinned := trusted.find? name then
      let actual := exported.constMap[name]!
      pinned != actual && canonical pinned != canonical actual
    else false
  unless differences.isEmpty do
    throwError "{differences.size} imported declarations differ from the checked export: {differences[:10].toArray}"
  let locals := exported.constMap.filter fun name _ => (trusted.find? name).isNone
  let some (.thmInfo _) := exported.constMap[certificateName]? | throwError "missing checked certificate"
  let some (.defnInfo _) := locals[submissionName]? | throwError "missing checked submission"
  -- The comparator already checked the certificate. Reconstruct the submission's dependency
  -- closure through addDecl, which kernel-checks the terms and registers them for the compiler.
  setEnv (trusted.setMainModule badgeModule)
  let needed := declarationClosure locals [submissionName]
  IO.println s!"Reconstructing {needed.toList.length} submission dependencies"
  reconstruct exported locals needed
  let root := mkConst submissionName
  let constructor ← ofExceptKernelException (Kernel.whnf (← getEnv) {} root)
  unless constructor.getAppFn.isConstOf `RecursionFast.Submission.mk do
    throwError "the checked submission did not reduce to its constructor: {constructor.getAppFn}"
  let v ← checkedField constructor root 0 `RFBadgeChecked.v_eq
  -- A record update can leave qV as a projection of a second submission. Reduce that projection
  -- so the compiler does not pull in the unused prover and extractor dependencies.
  let qV ← checkedField constructor root 6 `RFBadgeChecked.qV_eq (reduce := true)
  -- Submission.accF, which RFBadge.check uses after parsing, depends only on V and qV.
  let fallback := mkConst `RecursionFast.WitnessSending.submission
  let submit := mkAppN (mkConst `RecursionFast.Submission.mk) #[v, .proj `RecursionFast.Submission 1 fallback,
    .proj `RecursionFast.Submission 2 fallback, .proj `RecursionFast.Submission 3 fallback,
    .proj `RecursionFast.Submission 4 fallback, .proj `RecursionFast.Submission 5 fallback, qV,
    .proj `RecursionFast.Submission 7 fallback]
  let entryType ← mkArrow (mkApp (mkConst ``List [Level.zero]) (mkConst ``String))
    (mkApp (mkConst ``IO) (mkConst ``UInt32))
  let entry : DefinitionVal := {
    name := `main, levelParams := [], type := entryType
    value := mkApp (mkConst `RFBadge.main) submit, hints := .opaque, safety := .safe }
  addDecl (.defnDecl entry)
  let verifying := declarationClosure locals ((v.getUsedConstants ++ qV.getUsedConstants).toList)
  let runtime := (locals.filter fun name _ => verifying.contains name).insert entry.name (.defnInfo entry)
  restoreCases runtime
  restoreSparseCases runtime
  let (loops, precompiled) ← if halfLeaf then halfLeafLoops runtime exported.constOrder else pure (#[], {})
  let runtime := loops.foldl (fun defs (_, info) => defs.insert info.name (.defnInfo info)) runtime
  let names ← runtimeDefs runtime [entry.name]
  let defs := (orderedDefs exported.constOrder names loops).filter fun name => !precompiled.contains name
  compileInOrder (defs.push entry.name)
  let (reachable, _) ← Compiler.LCNF.collectUsedDecls #[`main]
  IO.println s!"Emitting {reachable.size} reachable declarations of {(← Compiler.LCNF.getLocalImpureDecls).size}"
  Compiler.LCNF.emitCForDecls badgeModule (reachable.map (·.name))

end RFCheckedBadge

unsafe def main (args : List String) : IO UInt32 := do
  let usage := IO.userError "usage: Compile.lean CHECKED_EXPORT C_OUTPUT [field | --half-leaf]"
  let input :: output :: other := args | throw usage
  let halfLeaf := other == ["--half-leaf"]
  unless other.isEmpty || other == ["field"] || halfLeaf do throw usage
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let trusted ← importModules (RFCheckedBadge.trustedImports (halfLeaf || other == ["field"]) halfLeaf)
    {} (loadExts := true)
  let handle ← IO.FS.Handle.mk input .read
  let exported ← Export.parseStream (IO.FS.Stream.ofHandle handle)
  IO.println s!"Read {exported.constMap.size} exported declarations"
  let opts := ({} : Options).set `maxHeartbeats (0 : Nat) |>.set `maxRecDepth (16384 : Nat)
  let (code, _) ← (RFCheckedBadge.compile exported trusted halfLeaf).toIO
    { fileName := "<checked verifier>", fileMap := default, options := opts } { env := trusted }
  IO.FS.writeFile output code
  pure 0
