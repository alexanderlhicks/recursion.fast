import Init

namespace RFTailLoop

/-- Evaluate a list loop with a packed accumulator using a native tail call. -/
def run {A : Type u} {S : Type v} {B : Type w}
    (step : A → S → S) (finish : S → B) (xs : List A) (s : S) : B :=
  finish (xs.foldl (fun acc a => step a acc) s)

/-- The two defining equations suffice for a list-loop replacement. -/
theorem run_eq {A : Type u} {S : Type v} {B : Type w}
    (original : List A → S → B) (step : A → S → S) (finish : S → B)
    (nil : ∀ s, original [] s = finish s)
    (cons : ∀ a as s, original (a :: as) s = original as (step a s)) :
    original = run step finish := by
  funext xs s
  induction xs generalizing s with
  | nil => exact nil s
  | cons a as ih => exact (cons a as s).trans (ih (step a s))

/-- Fold over a range without allocating the sequence of indices. -/
def foldRange {β : Type} (f : β → Nat → β) : Nat → Nat → β → β
  | _, 0, value => value
  | i, count + 1, value => foldRange f (i + 1) count (f value i)

/-- Search half-open owner intervals within a bounded number of steps. -/
def findOwner (a : Array (Nat × Nat × Nat)) (n : Nat) : Nat → Nat → Nat → Option Nat
  | _, _, 0 => none
  | lo, hi, fuel + 1 =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let p := a.getD mid (0, 0, 0)
      if n < p.1 then findOwner a n lo mid fuel
      else if p.2.1 ≤ n then findOwner a n (mid + 1) hi fuel
      else some p.2.2
    else none

private def lowercaseNibble (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48) else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87) else none

/-- Decode a bounded number of lowercase hexadecimal byte pairs. -/
def decodeHex (u : ByteArray) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, out => some out
  | fuel + 1, k, out =>
    match lowercaseNibble (u.get! k), lowercaseNibble (u.get! (k + 1)) with
    | some a, some b => decodeHex u fuel (k + 2) (out.push (16 * a + b).toUInt8)
    | _, _ => none

private def phiNibble (c : UInt8) : UInt8 := if c ≤ 57 then c - 48 else c - 87

/-- Decode the byte pairs in the verifier's PHB table. -/
def decodePhiHex (u : ByteArray) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | fuel + 1, k, out =>
    decodePhiHex u fuel (k + 2) (out.push (phiNibble (u.get! k) * 16 + phiNibble (u.get! (k + 1))))

private def phiKeyword (k : Nat) : Nat := 4611686018427387904 + k

/-- Decode the PHB table's varint tokens into rows. -/
def decodePhiTokens (b : ByteArray) (dict : Array Nat) (nl : Nat) :
    Nat → Nat → UInt64 → UInt64 → Nat → Array Nat → Array (Array Nat) → Array (Array Nat)
  | 0, _, _, _, _, _, out => out
  | fuel + 1, i, v, sh, left, row, out =>
    if out.size ≥ nl || i ≥ b.size then out else
    let c := b.get! i
    let v := v ||| ((c &&& 127).toUInt64 <<< sh)
    if c ≥ 128 then decodePhiTokens b dict nl fuel (i + 1) v (sh + 7) left row out
    else if left == 0 then
      if v == 0 then decodePhiTokens b dict nl fuel (i + 1) 0 0 0 #[] (out.push #[])
      else decodePhiTokens b dict nl fuel (i + 1) 0 0 v.toNat (Array.mkEmpty v.toNat) out
    else
      let token := if v % 4 == 1 then phiKeyword (v / 4).toNat
        else if v % 4 == 2 then dict.getD (v / 4).toNat 0 else (v / 4).toNat
      let row := row.push token
      if left == 1 then decodePhiTokens b dict nl fuel (i + 1) 0 0 0 #[] (out.push row)
      else decodePhiTokens b dict nl fuel (i + 1) 0 0 (left - 1) row out

/-- Scan a slot's candidate indices for a matching key. -/
def findKey (keys positions : Array Nat) (key : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | p, n + 1 =>
    let i := positions.getD p 0
    if decide (i < keys.size) && keys.getD i 0 == key then some i
    else findKey keys positions key (p + 1) n

/-- Find the first sorted key at or above the target within the given fuel. -/
def lowerBound (keys : Array Nat) (target : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let m := (lo + hi) / 2
      if keys[m]! < target then lowerBound keys target fuel (m + 1) hi
      else lowerBound keys target fuel lo m
    else lo

end RFTailLoop
