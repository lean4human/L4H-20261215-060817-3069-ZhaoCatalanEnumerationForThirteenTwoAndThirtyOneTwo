import StackMoves

open private avoidsZhaoStackPatterns pushZhaoInput zhaoRightGreedy from Target

abbrev ZhaoTrace := Relation.ReflTransGen ZhaoMove

def ZhaoState.content (s : ZhaoState) : List ℕ :=
  s.input ++ s.stack ++ s.emitted

def ZhaoState.result (s : ZhaoState) : List ℕ :=
  s.emitted.reverse ++ zhaoRightGreedy s.input s.stack

def ZhaoState.measure (s : ZhaoState) : ℕ :=
  2 * s.input.length + s.stack.length

theorem ZhaoMove.measure_lt {s t : ZhaoState} (h : ZhaoMove s t) : t.measure < s.measure := by
  cases h <;> simp only [ZhaoState.measure, List.length_cons, List.length_nil] <;> omega

theorem zhaoTerminal_exists (s : ZhaoState) : ∃ out, ZhaoTrace s ⟨[], [], out⟩ := by
  by_cases h : ∃ t, ZhaoMove s t
  · obtain ⟨t, ht⟩ := h
    obtain ⟨out, endTrace⟩ := zhaoTerminal_exists t
    exact ⟨out, endTrace.head ht⟩
  · obtain ⟨input, stack, out⟩ := s
    cases input with
    | nil =>
      cases stack with
      | nil => exact ⟨out, Relation.ReflTransGen.refl⟩
      | cons y ys => exact (h ⟨_, ZhaoMove.drain y ys out⟩).elim
    | cons x xs =>
      by_cases guard : zhaoClassicalGuard x stack
      · cases stack with
        | nil => exact guard.elim
        | cons y ys => exact (h ⟨_, ZhaoMove.pop x y xs ys out guard⟩).elim
      · exact (h ⟨_, ZhaoMove.push x xs stack out guard⟩).elim
termination_by s.measure
decreasing_by exact ZhaoMove.measure_lt ht

theorem zhaoTrace_reverse {s t : ZhaoState} (trace : ZhaoTrace s t)
    (ready : s.ready) : t.ready ∧ ZhaoTrace t.flip s.flip := by
  induction trace with
  | refl => exact ⟨ready, Relation.ReflTransGen.refl⟩
  | tail trace move ih => exact ⟨move.ready ih.1, ih.2.head (move.reverse ih.1)⟩

theorem zhaoMove_content {s t : ZhaoState} (move : ZhaoMove s t) :
    s.content.Perm t.content := by
  cases move with
  | push x xs stack out _ =>
    simpa only [ZhaoState.content, List.cons_append, List.append_assoc] using
      (List.perm_middle.symm : (x :: (xs ++ (stack ++ out))).Perm (xs ++ x :: (stack ++ out)))
  | pop x y xs stack out _ =>
    simp only [ZhaoState.content, List.cons_append, List.append_assoc]
    exact List.Perm.cons _ ((List.perm_middle.symm : (y :: (stack ++ out)).Perm
      (stack ++ y :: out)).append_left xs)
  | drain y stack out =>
    simpa only [ZhaoState.content, List.nil_append, List.cons_append] using
      (List.perm_middle.symm : (y :: (stack ++ out)).Perm (stack ++ y :: out))

theorem zhaoProposedNodup (x : ℕ) (xs stack out : List ℕ)
    (distinct : (ZhaoState.mk (x::xs) stack out).content.Nodup) :
    (x::stack).Nodup := by
  exact List.Nodup.sublist (((List.sublist_append_right xs stack).cons_cons x).trans
    (List.sublist_append_left _ _)) distinct

theorem zhaoMove_result {s t : ZhaoState} (move : ZhaoMove s t)
    (ready : s.ready) (distinct : s.content.Nodup) : s.result = t.result := by
  cases move with
  | push x xs stack out guard =>
    have hn := zhaoProposedNodup x xs stack out distinct
    have allowed : avoidsZhaoStackPatterns (x::stack) = true :=
      (zhaoBoolLegal_iff _ hn).mpr ⟨guard, ready.1⟩
    cases stack with
    | nil => simp [ZhaoState.result, zhaoRightGreedy, pushZhaoInput]
    | cons y ys => simp [ZhaoState.result, zhaoRightGreedy, pushZhaoInput, allowed]
  | pop x y xs stack out guard =>
    have hn := zhaoProposedNodup x xs (y::stack) out distinct
    have blocked : avoidsZhaoStackPatterns (x::y::stack) = false :=
      Bool.eq_false_iff.mpr (fun h => ((zhaoBoolLegal_iff _ hn).mp h).1 guard)
    obtain ⟨popped, st⟩ := pushZhaoInput x stack
    simp [ZhaoState.result, zhaoRightGreedy, pushZhaoInput, List.append_assoc, *]
  | drain y stack out => simp [ZhaoState.result, zhaoRightGreedy, List.append_assoc]

theorem zhaoTrace_result {s t : ZhaoState} (trace : ZhaoTrace s t)
    (ready : s.ready) (distinct : s.content.Nodup) :
    s.result = t.result ∧ s.content.Perm t.content ∧ t.ready := by
  induction trace with
  | refl => exact ⟨rfl, List.Perm.refl _, ready⟩
  | tail trace move ih =>
    exact ⟨ih.1.trans (zhaoMove_result move ih.2.2 (ih.2.1.nodup_iff.mp distinct)),
      ih.2.1.trans (zhaoMove_content move), move.ready ih.2.2⟩

theorem zhaoStack_reverse_inverse (input : List ℕ) (distinct : input.Nodup) :
    zhaoRightGreedy ((zhaoRightGreedy input []).reverse) [] = input.reverse := by
  let s : ZhaoState := ⟨input, [], []⟩
  obtain ⟨out, trace⟩ := zhaoTerminal_exists s
  have initialDistinct : s.content.Nodup := by simpa [s, ZhaoState.content] using distinct
  have sorted := zhaoTrace_result trace (zhaoReady_initial input) initialDistinct
  have reverseTrace := (zhaoTrace_reverse trace (zhaoReady_initial input)).2
  have outDistinct : out.Nodup := by
    simpa [s, ZhaoState.content] using sorted.2.1.nodup_iff.mp initialDistinct
  have converse := zhaoTrace_result reverseTrace (zhaoReady_initial out) (by simpa [ZhaoState.flip, ZhaoState.content]
    using outDistinct)
  have hf : zhaoRightGreedy input [] = out.reverse := by simpa [s, ZhaoState.result, zhaoRightGreedy]
    using sorted.1
  have hb : zhaoRightGreedy out [] = input.reverse := by
    simpa [s, ZhaoState.flip, ZhaoState.result, zhaoRightGreedy] using converse.1
  simpa [hf] using hb
