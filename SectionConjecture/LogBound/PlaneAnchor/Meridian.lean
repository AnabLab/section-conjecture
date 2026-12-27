import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Basic

/-!
# Short closed words detect vanishing periods

Letters act on a finite set of sheets by permutations, and a word is read additively along its
lift starting at a sheet. If every letter has a reverse letter that undoes its step and negates
its value, then readings that vanish on the closed words of length at most `2 * card V - 1` at a
base sheet vanish on all closed words at that sheet. The proof shortens every route from the base
sheet to at most `card V - 1` letters by cutting out a segment between two visits of the same
sheet. The readings of these short routes then form a potential whose differences give the
reading of each letter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Meridian

variable {A V H : Type} [AddCommGroup H]

/-- Each letter of the word changes the current sheet. -/
def stop (p : A → Equiv.Perm V) (x : V) : List A → V
  | [] => x
  | a :: w => stop p (p a x) w

/-- The additive reading of the lifted word, starting on sheet x. -/
def read (p : A → Equiv.Perm V) (f : A → V → H) (x : V) : List A → H
  | [] => 0
  | a :: w => f a x + read p f (p a x) w

/-- Following a concatenation means following the first word, then the second. -/
theorem stop_append (p : A → Equiv.Perm V) (x : V) (u w : List A) :
    stop p x (u ++ w) = stop p (stop p x u) w := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (p a x)

/-- The reading of a concatenation is the sum of the readings of its two parts. -/
theorem read_append (p : A → Equiv.Perm V) (f : A → V → H) (x : V) (u w : List A) :
    read p f x (u ++ w) = read p f x u + read p f (stop p x u) w := by
  induction u generalizing x with
  | nil => simp [read, stop]
  | cons a u ih => simp [read, stop, ih, add_assoc]

/-- The reversed word, started at the endpoint, returns to the start sheet. -/
theorem stop_reverse (p : A → Equiv.Perm V) (rev : A → A)
    (hr : ∀ a x, p (rev a) (p a x) = x) (x : V) (w : List A) :
    stop p (stop p x w) (w.reverse.map rev) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [stop, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      stop_append, ih, hr]

/-- The reversed word, started at the endpoint, has the negated reading. -/
theorem read_reverse (p : A → Equiv.Perm V) (f : A → V → H) (rev : A → A)
    (hr : ∀ a x, p (rev a) (p a x) = x) (hf : ∀ a x, f (rev a) (p a x) = -f a x)
    (x : V) (w : List A) :
    read p f (stop p x w) (w.reverse.map rev) = -read p f x w := by
  induction w generalizing x with
  | nil => simp [read, stop]
  | cons a w ih =>
    simp only [stop, read, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      read_append, ih, stop_reverse p rev hr, hf, add_zero, neg_add_rev]

/-- A word with at least `card V` letters can be shortened without moving its endpoint. -/
theorem exists_shorter [Fintype V] (p : A → Equiv.Perm V) (x : V) (w : List A)
    (hw : Fintype.card V ≤ w.length) :
    ∃ u : List A, stop p x u = stop p x w ∧ u.length < w.length := by
  have cut : ∀ i j : ℕ, i < j → j ≤ w.length → stop p x (w.take i) = stop p x (w.take j) →
      ∃ u : List A, stop p x u = stop p x w ∧ u.length < w.length := by
    intro i j hij hj h
    refine ⟨w.take i ++ w.drop j, ?_, ?_⟩
    · rw [stop_append, h, ← stop_append, List.take_append_drop]
    · simp only [List.length_append, List.length_take, List.length_drop]
      omega
  have hni : ¬Function.Injective fun k : Fin (w.length + 1) ↦ stop p x (w.take k) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hni
  rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · exact cut i j h j.is_le heq
  · exact cut j i h i.is_le heq.symm

/-- Every word has a word with at most `card V - 1` letters and the same endpoint. -/
theorem exists_short_route [Fintype V] (p : A → Equiv.Perm V) (x : V) (w : List A) :
    ∃ u : List A, stop p x u = stop p x w ∧ u.length ≤ Fintype.card V - 1 := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : Fintype.card V ≤ w.length
    · obtain ⟨u, hu, hlen⟩ := exists_shorter p x w hw
      obtain ⟨v, hv, hvlen⟩ := ih u.length (hn ▸ hlen) u rfl
      exact ⟨v, hv.trans hu, hvlen⟩
    · exact ⟨w, rfl, by omega⟩

/-- For checking vanishing of periods it suffices to test short closed words,
even if the graph of sheets has several components. -/
theorem short_loops [Fintype V] (p : A → Equiv.Perm V) (f : A → V → H)
    (rev : A → A) (hr : ∀ a x, p (rev a) (p a x) = x)
    (hf : ∀ a x, f (rev a) (p a x) = -f a x)
    (base : V)
    (short : ∀ w : List A, w.length ≤ 2 * Fintype.card V - 1 →
      stop p base w = base → read p f base w = 0) :
    ∀ w : List A, stop p base w = base → read p f base w = 0 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨base⟩
  -- Out along `u ++ e` and back along `u'` is a short closed word.
  have hloop : ∀ u e u' : List A, u.length ≤ Fintype.card V - 1 → e.length ≤ 1 →
      u'.length ≤ Fintype.card V - 1 → stop p base (u ++ e) = stop p base u' →
      read p f base (u ++ e) = read p f base u' := by
    intro u e u' hu he hu' hs
    have h0 := short (u ++ e ++ u'.reverse.map rev)
      (by simp only [List.length_append, List.length_map, List.length_reverse]; omega)
      (by rw [stop_append, hs, stop_reverse p rev hr])
    rw [read_append, hs, read_reverse p f rev hr hf] at h0
    exact add_neg_eq_zero.mp h0
  -- The readings of short routes are a potential for the readings of all words.
  choose route hroute hlen using exists_short_route p base
  have key : ∀ w v : List A,
      read p f base (route v) + read p f (stop p base v) w = read p f base (route (v ++ w)) := by
    intro w
    induction w with
    | nil => simp [read]
    | cons a w ih =>
      intro v
      have hedge := hloop (route v) [a] (route (v ++ [a])) (hlen v) (by simp) (hlen _)
        (by rw [stop_append, hroute, ← stop_append, hroute])
      rw [read_append, hroute] at hedge
      have hw := ih (v ++ [a])
      rw [← hedge, stop_append, add_assoc, ← read_append, List.append_assoc,
        List.singleton_append] at hw
      exact hw
  intro w hw
  have hbase := hloop (route w) [] (route []) (hlen w) (by simp) (hlen [])
    (by simp [hroute, hw, stop])
  rw [List.append_nil] at hbase
  simpa [hbase, stop] using key w []

end SectionConjecture.LogBound.PlaneAnchor.Meridian
