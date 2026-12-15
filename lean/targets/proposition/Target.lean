import Mathlib

/-- The stack is read from top to bottom. The first two positions in either
forbidden pattern must be consecutive. -/
private def avoidsZhaoStackPatterns : List Nat → Bool
  | [] => true
  | a :: rest =>
      let headAllowed :=
        match rest with
        | [] => true
        | b :: later =>
            !(later.any fun c => decide ((a < c ∧ c < b) ∨ (b < c ∧ c < a)))
      headAllowed && avoidsZhaoStackPatterns rest

/-- Pop until the next input can be pushed. Return the popped entries in output order
and the updated stack. -/
private def pushZhaoInput (next : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [next])
  | top :: rest =>
      if avoidsZhaoStackPatterns (next :: top :: rest) then
        ([], next :: top :: rest)
      else
        let (popped, stack) := pushZhaoInput next rest
        (top :: popped, stack)

private def zhaoRightGreedy : List Nat → List Nat → List Nat
  | [], stack => stack
  | next :: input, stack =>
      let (popped, updatedStack) := pushZhaoInput next stack
      popped ++ zhaoRightGreedy input updatedStack

private def hasZhao231After (a : Nat) : List Nat → Bool
  | [] => false
  | b :: rest =>
      (decide (a < b) && rest.any (fun c => decide (c < a))) || hasZhao231After a rest

private def avoidsZhao231 : List Nat → Bool
  | [] => true
  | a :: rest => !(hasZhao231After a rest) && avoidsZhao231 rest

/-- Zhao's Table 4 Catalan conjecture for the pair 13-2 and 31-2. -/
def wishpool_target_prop : Prop :=
  ∀ n : Nat, 0 < n →
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun permutation =>
      avoidsZhao231
        (zhaoRightGreedy (List.ofFn fun i : Fin n => (permutation i).val + 1) []) = true).card =
      Nat.choose (2 * n) n / (n + 1)
