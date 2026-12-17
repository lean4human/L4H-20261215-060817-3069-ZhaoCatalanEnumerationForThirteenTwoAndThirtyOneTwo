import Target

open private hasZhao231After avoidsZhao231 from Target

def zhaoBad231 (word : List ℕ) : Prop :=
  ∃ a b c, [a, b, c].Sublist word ∧ a < b ∧ c < a

def zhaoAvoid231 (word : List ℕ) : Prop := ¬ zhaoBad231 word

theorem zhaoAfter_eq (a : ℕ) (word : List ℕ) :
    hasZhao231After a word = true ↔
      ∃ b c, [b, c].Sublist word ∧ a < b ∧ c < a := by
  induction word with
  | nil => simp [hasZhao231After]
  | cons b word ih =>
    rw [hasZhao231After, Bool.or_eq_true, ih]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.sublist_cons_iff, List.cons.injEq]
    constructor <;> aesop

theorem zhaoAvoid_true_iff (word : List ℕ) :
    avoidsZhao231 word = true ↔ zhaoAvoid231 word := by
  induction word with
  | nil => simp [avoidsZhao231,zhaoAvoid231,zhaoBad231]
  | cons a word ih =>
    rw [avoidsZhao231, Bool.and_eq_true, ih, Bool.not_eq_true', Bool.eq_false_iff]
    change ((¬ hasZhao231After a word = true) ∧ zhaoAvoid231 word) ↔ _
    rw [zhaoAfter_eq]
    simp only [zhaoAvoid231, zhaoBad231, List.sublist_cons_iff, List.cons.injEq]
    constructor <;> aesop

theorem zhaoAvoid_sublist {xs ys : List ℕ} (h : xs.Sublist ys) (ha : zhaoAvoid231 ys) :
    zhaoAvoid231 xs := fun ⟨a,b,c, hs, ab, ca⟩ => ha ⟨a,b,c,hs.trans h,ab,ca⟩

theorem zhaoBad_map {f : ℕ → ℕ} (hf : StrictMono f) (l : List ℕ) :
    zhaoBad231 (l.map f) ↔ zhaoBad231 l := by
  constructor
  · rintro ⟨a,b,c,h,ab,ca⟩
    obtain ⟨sub, hs, eq⟩ := List.sublist_map_iff.mp h
    obtain ⟨x,y,z, rfl, rfl, rfl, rfl⟩ : ∃ x y z, sub = [x,y,z] ∧ a = f x ∧ b = f y ∧ c = f z := by
      rcases sub with (_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩) <;> simp_all
    exact ⟨x,y,z,hs,(hf.lt_iff_lt).mp ab,(hf.lt_iff_lt).mp ca⟩
  · rintro ⟨a,b,c,h,ab,ca⟩
    exact ⟨f a,f b,f c,h.map f,hf ab,hf ca⟩
