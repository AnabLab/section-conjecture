import SectionConjecture.LogBound.RowLaws.Reports

/-!
# Payment on a longer list of rows

Lemma 22.4 and §23.8. A report keeps all its prices when further tests are imposed.
-/

namespace SectionConjecture.LogBound.RowExtension

noncomputable section

open JointPlan Sampling Planning Flags RowLaws
attribute [local instance] Model.space Model.prob Model.aux Model.markov

variable {B : Model} {h n m q b j : ℕ} {w : JointPlan.Source B b h}
  {xs : Fin n → Entry w} {ys : Fin m → Entry w} {z : B.Point b} {W A e : ℝ}
  (sub : ∀ i, ∃ j, xs i = ys j)

include sub

/-- Each original price is small if every price in the extended
list is small, on this very draw. -/
theorem small (h : ∀ j, (ys j).cost z < 1) (i : Fin n) : (xs i).cost z < 1 := by
  obtain ⟨j, hj⟩ := sub i
  rw [hj]
  exact h j

/-- Keep the same row, weight, and allowance after extending
the list. In particular no additional factor is required. -/
theorem paid (hp : Paid xs z W A e) : Paid ys z W A e := by
  intro a ha
  rcases hp a ha with h | ⟨i, hi⟩
  · exact Or.inl h
  obtain ⟨j, hj⟩ := sub i
  change 1 ≤ (xs i).cost z ∨ 5 * W * e ≤ a * (xs i).cost z at hi
  rw [hj] at hi
  exact Or.inr ⟨j, hi⟩

/-- Transport the complete four- or five-entry condition, with
the positive part of the same averaged signed quantity. -/
theorem entries {x : Signed.Block q} {Rp Rc : ℝ} {a : Test}
    (h : Entries x Rp Rc a (Paid xs z W A)) :
    Entries x Rp Rc a (Paid ys z W A) := by
  simp only [Entries] at h ⊢
  split_ifs at h ⊢
  · obtain ⟨a, b, c, d, e⟩ := h
    exact ⟨paid sub a, paid sub b, paid sub c, paid sub d, paid sub e⟩
  · obtain ⟨a, b, c, d⟩ := h
    exact ⟨paid sub a, paid sub b, paid sub c, paid sub d⟩

end
end SectionConjecture.LogBound.RowExtension
