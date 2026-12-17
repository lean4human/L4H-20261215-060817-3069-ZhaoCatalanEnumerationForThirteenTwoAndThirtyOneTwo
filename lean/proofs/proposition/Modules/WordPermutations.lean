import StackTrace

open Function Equiv
open private zhaoRightGreedy from Target

abbrev ZhaoWords (n : ℕ) := {l : List ℕ // l.Perm (List.range' 1 n)}

theorem zhaoOfFn_perm (n : ℕ) (p : Perm (Fin n)) :
    (List.ofFn (fun i => (p i).val + 1)).Perm (List.range' 1 n) := by
  have hi : Injective (fun i => (p i).val + 1) := by
    intro i j h
    change (p i).val + 1 = (p j).val + 1 at h
    apply p.injective
    exact Fin.ext (Nat.add_right_cancel h)
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hi) (List.nodup_range' 1 (by decide))).mpr
  intro a
  rw [List.mem_ofFn, List.mem_range']
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(p i).val, (p i).isLt, by omega⟩
  · rintro ⟨j,hj,ha⟩
    obtain ⟨i,hi⟩ := p.surjective ⟨j,hj⟩
    have he := congrArg Fin.val hi
    change (p i).val = j at he
    exact ⟨i, by omega⟩

noncomputable def zhaoWordEquiv (n : ℕ) : Perm (Fin n) ≃ ZhaoWords n :=
  Equiv.ofBijective (fun p => ⟨_, zhaoOfFn_perm n p⟩) (by
    constructor
    · intro a b h
      ext i
      have he := congrFun (List.ofFn_inj.mp (congrArg Subtype.val h)) i
      omega
    · rintro ⟨word, hperm⟩
      have size : word.length = n := by simpa using hperm.length_eq
      have nodup := hperm.nodup_iff.mpr (List.nodup_range' 1 (by decide))
      have getRange (i : Fin n) : ∃ j < n,
          word.get (Fin.cast size.symm i) = 1 + j := by
        have hm : word.get (Fin.cast size.symm i) ∈ word := List.get_mem _ _
        simpa only [Nat.one_mul] using List.mem_range'.mp (hperm.mem_iff.mp hm)
      let get (i : Fin n) : Fin n :=
        ⟨word.get (Fin.cast size.symm i) - 1, by
          obtain ⟨j,hj,he⟩ := getRange i
          omega⟩
      have getInj : Injective get := by
        intro i j h
        apply Fin.ext
        apply nodup.eq_of_getElem_eq (i := i.val) (j := j.val)
          (by rw [size]; exact i.isLt) (by rw [size]; exact j.isLt)
        have hval := congrArg Fin.val h
        change word.get (Fin.cast size.symm i) - 1 = word.get (Fin.cast size.symm j) - 1 at hval
        obtain ⟨a,ha,hai⟩ := getRange i
        obtain ⟨b,hb,hbj⟩ := getRange j
        change word.get (Fin.cast size.symm i) = word.get (Fin.cast size.symm j)
        omega
      let p := Equiv.ofBijective get ⟨getInj, Finite.surjective_of_injective getInj⟩
      refine ⟨p, Subtype.ext ?_⟩
      refine List.ext_get (by simp [size]) (fun i hi hj => ?_)
      rw [List.get_ofFn]
      let j : Fin n := ⟨i, by simpa [size] using hj⟩
      change word.get (Fin.cast size.symm j) - 1 + 1 = word.get (Fin.cast size.symm j)
      obtain ⟨k,hk,he⟩ := getRange j
      omega)

theorem zhaoStack_word_perm (input : List ℕ) (distinct : input.Nodup) :
    (zhaoRightGreedy input []).Perm input := by
  let s : ZhaoState := ⟨input, [], []⟩
  obtain ⟨out, trace⟩ := zhaoTerminal_exists s
  have initial : s.content.Nodup := by simpa [s,ZhaoState.content] using distinct
  have sorted := zhaoTrace_result trace (zhaoReady_initial input) initial
  have result : zhaoRightGreedy input [] = out.reverse := by
    simpa [s,ZhaoState.result,zhaoRightGreedy] using sorted.1
  have hperm : input.Perm out := by simpa [s,ZhaoState.content] using sorted.2.1
  rw [result]
  exact (List.reverse_perm _).trans hperm.symm

noncomputable def zhaoStackWordEquiv (n : ℕ) : Perm (ZhaoWords n) := by
  let f : ZhaoWords n → ZhaoWords n := fun x =>
    ⟨zhaoRightGreedy x.val [], (zhaoStack_word_perm x.val (x.prop.nodup_iff.mpr (List.nodup_range' 1 (by decide)))).trans x.prop⟩
  have hinj : Injective f := by
    intro a b h
    have ha := zhaoStack_reverse_inverse a.val (a.prop.nodup_iff.mpr (List.nodup_range' 1 (by decide)))
    have hb := zhaoStack_reverse_inverse b.val (b.prop.nodup_iff.mpr (List.nodup_range' 1 (by decide)))
    have he : zhaoRightGreedy a.val [] = zhaoRightGreedy b.val [] := congrArg Subtype.val h
    rw [he,hb] at ha
    exact Subtype.ext (List.reverse_inj.mp ha.symm)
  letI : Finite (ZhaoWords n) := Finite.of_equiv _ (zhaoWordEquiv n)
  exact Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
