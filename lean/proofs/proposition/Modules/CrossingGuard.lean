import Target

open private avoidsZhaoStackPatterns from Target

def zhaoBetween (x y z : ℕ) : Prop := (x < z ∧ z < y) ∨ (y < z ∧ z < x)

def zhaoClassicalGuard (x : ℕ) : List ℕ → Prop
  | [] => False
  | b :: rest => (∃ c ∈ rest, zhaoBetween x b c) ∨ zhaoClassicalGuard x rest

def zhaoClassicalLegal : List ℕ → Prop
  | [] => True
  | x :: l => ¬ zhaoClassicalGuard x l ∧ zhaoClassicalLegal l

theorem zhaoClassicalGuard_cons {x : ℕ} {l : List ℕ} (h : zhaoClassicalGuard x l) (b : ℕ) :
    zhaoClassicalGuard x (b :: l) := Or.inr h

theorem zhaoClassicalGuard_swap {x y : ℕ} {l : List ℕ}
    (h : zhaoClassicalGuard x (y :: l)) (hbase : ¬ zhaoClassicalGuard x l) :
    zhaoClassicalGuard y (x :: l) := by
  rcases h with ⟨c, hc, h⟩ | h
  · exact Or.inl ⟨c, hc, h.symm⟩
  · exact (hbase h).elim

theorem zhaoGuard_move_to_top (x b : ℕ) (l : List ℕ)
    (hx : zhaoClassicalGuard x l) (hb : ¬ zhaoClassicalGuard b l) (hbnot : b ∉ l) :
    ∃ c ∈ l, zhaoBetween x b c := by
  induction l with
  | nil => exact hx.elim
  | cons a l ih =>
    rcases hx with ⟨c, hc, hx⟩ | hx
    · refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
      have hnot : ¬ zhaoBetween b a c := fun h => hb (Or.inl ⟨c,hc,h⟩)
      have hne : b ≠ c := fun h => hbnot (h ▸ List.mem_cons_of_mem _ hc)
      unfold zhaoBetween at *
      omega
    · obtain ⟨c,hc,hi⟩ := ih hx (fun h => hb (Or.inr h))
        (fun h => hbnot (List.mem_cons_of_mem _ h))
      exact ⟨c,List.mem_cons_of_mem _ hc,hi⟩

theorem zhaoBoolLegal_iff (l : List ℕ) (hn : l.Nodup) :
    avoidsZhaoStackPatterns l = true ↔ zhaoClassicalLegal l := by
  induction l with
  | nil => simp [avoidsZhaoStackPatterns,zhaoClassicalLegal]
  | cons x l ih =>
    have htail := (List.nodup_cons.mp hn).2
    rw [avoidsZhaoStackPatterns.eq_def, zhaoClassicalLegal, Bool.and_eq_true, ih htail]
    constructor
    · rintro ⟨hhead,hlegal⟩
      refine ⟨?_, hlegal⟩
      cases l with
      | nil => simp [zhaoClassicalGuard]
      | cons b rest =>
        intro h
        have hex : ∃ c ∈ rest, zhaoBetween x b c := by
          rcases h with h | h
          · exact h
          · exact zhaoGuard_move_to_top x b rest h hlegal.1 (List.nodup_cons.mp htail).1
        obtain ⟨c,hc,hbetween⟩ := hex
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hhead
        exact hhead c hc hbetween
    · rintro ⟨hguard,hlegal⟩
      refine ⟨?_,hlegal⟩
      cases l with
      | nil => rfl
      | cons b rest =>
        simp only [Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
        exact fun c hc h => hguard (Or.inl ⟨c,hc,h⟩)
