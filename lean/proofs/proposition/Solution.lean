import Target
import WordPermutations
import TreeWordUnique

open private avoidsZhao231 zhaoRightGreedy from Target

noncomputable def zhaoTreeAvoidEquiv (n : ℕ) :
    {t : BinaryTree Unit // t ∈ BinaryTree.treesOfNumNodesEq n} ≃
      {w : ZhaoWords n // zhaoAvoid231 w.val} := by
  let encode (t : {t : BinaryTree Unit // t ∈ BinaryTree.treesOfNumNodesEq n}) :
      {w : ZhaoWords n // zhaoAvoid231 w.val} :=
    ⟨⟨zhaoTreeWord 1 t.val, by
      have ht := BinaryTree.mem_treesOfNumNodesEq.mp t.prop
      simpa only [ht, List.range_eq_range'] using zhaoTreeWord_perm t.val 1⟩,
      zhaoTreeWord_avoid t.val 1⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro t u h
    apply Subtype.ext
    exact zhaoTreeWord_injective 1 (congrArg (fun w => w.val.val) h)
  · rintro ⟨⟨word,hperm⟩, avoid⟩
    have hrange : word.Perm (List.range' 1 n) := by simpa only [List.range_eq_range'] using hperm
    obtain ⟨tree, size, code⟩ := zhaoTreeWord_exists n 1 word hrange avoid
    exact ⟨⟨tree,BinaryTree.mem_treesOfNumNodesEq.mpr size⟩, Subtype.ext (Subtype.ext code)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  let inputs := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p =>
    avoidsZhao231 (zhaoRightGreedy (List.ofFn (fun i => (p i).val + 1)) []) = true)
  let e : Equiv.Perm (Fin n) ≃ ZhaoWords n := (zhaoWordEquiv n).trans (zhaoStackWordEquiv n)
  let restricted : {p // p ∈ inputs} ≃ {w : ZhaoWords n // zhaoAvoid231 w.val} :=
    Equiv.subtypeEquiv e (fun p => by
      rw [show p ∈ inputs ↔
        avoidsZhao231 (zhaoRightGreedy (List.ofFn (fun i => (p i).val + 1)) []) = true by
          simp [inputs]]
      exact zhaoAvoid_true_iff _)
  have hc := Nat.card_congr (restricted.trans (zhaoTreeAvoidEquiv n).symm)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan] at hc
  have hf : catalan n = Nat.choose (2*n) n / (n+1) := by
    exact catalan_eq_centralBinom_div n
  exact hc.trans hf
