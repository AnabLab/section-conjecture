import SectionConjecture.LogBound.ProductDisks.Book
import SectionConjecture.LogBound.BoundaryCosts.Charts

/-!
# The book of tests on a shared family of charts

Addendum, Proposition 15 with erratum A-3, and trchoice 425–442. Each group in
the finite sum is a whole family of markings with all of its windows. In particular
the number of markings over a lift does not enter the choice of accuracy.
-/

namespace SectionConjecture.LogBound.ProductDisks.Book

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open Construction JointPlan Flags

local instance : InterpolationSystem := recovery.sky

variable {I : Type} [Fintype I] {r : Regime} {k : ℝ} {d : ℕ}

/-- Accuracy per marking for allowance `α` and a group bound `J`
(`blueprint/Proof-NativePanel.md` §3, Addendum Proposition 15 and erratum A-3). -/
def accuracy (α : ℝ) (J : ℕ) : ℝ := α / (10 * √(J : ℝ))

/-- A positive phase allowance and a positive group bound give positive marking accuracy. -/
theorem accuracy_pos {α : ℝ} {J : ℕ} (hα : 0 < α) (hJ : 0 < J) :
    0 < accuracy α J := by
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  exact div_pos hα (mul_pos (by norm_num) (Real.sqrt_pos.2 hJ'))

/-- The uniform marking accuracy makes the sum for the whole book strictly less than `1 / 2`,
including the recovery error in the inner budget (`blueprint/Proof-NativePanel.md` §3). -/
theorem accuracy_small {α ε : ℝ} {J N : ℕ} (hα : 0 < α) (hJ : 0 < J)
    (hN : N ≤ J) (hε : 0 ≤ ε) (he : ε ≤ accuracy α J) :
    (N : ℝ) * ((4 * accuracy α J + ε) / α) ^ 2 < 1 / 2 := by
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hu := (accuracy_pos hα hJ).le
  have hratio : 5 * accuracy α J / α = 1 / (2 * √(J : ℝ)) := by
    unfold accuracy
    field_simp [hα.ne', (Real.sqrt_pos.2 hJ').ne']
    ring
  have hsq : ((4 * accuracy α J + ε) / α) ^ 2 ≤ (5 * accuracy α J / α) ^ 2 := by
    apply pow_le_pow_left₀ (div_nonneg (add_nonneg (mul_nonneg (by norm_num) hu) hε) hα.le)
    exact div_le_div_of_nonneg_right (by linarith only [he]) hα.le
  calc
    _ ≤ (J : ℝ) * (5 * accuracy α J / α) ^ 2 :=
      mul_le_mul (by exact_mod_cast hN) hsq (sq_nonneg _) hJ'.le
    _ = 1 / 4 := by
      rw [hratio, div_pow, mul_pow, Real.sq_sqrt hJ'.le]
      field_simp [hJ'.ne']
      norm_num
    _ < 1 / 2 := by norm_num

/-- One group for each request and each of the five tests gives a bound independent of the number
of markings and windows (`blueprint/Proof-NativePanel.md` §3). -/
theorem groups_card (h d : ℕ) : Fintype.card (Request h d × Test) = 5 * Request.count h d := by
  have ht : Fintype.card Test = 5 := by decide
  rw [Fintype.card_prod, ht, Request.count, Nat.mul_comm]

section Groups

variable (q : I → Grouped r k d) {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u)
    (hs : (Fintype.card I : ℝ) * ((4 * u + r.ε) / α) ^ 2 < 1 / 2)

/-- Index the book by whole groups before selecting the private rotation. The
boundary pays for both factors, and the inner comparison also pays the regime error. -/
def ofGroups : Book r k d where
  size := Fintype.card I
  group j := q ((Fintype.equivFin I).symm j)
  allowance _ := α
  pos _ := hα
  boundary _ := 2 * u
  inner _ := u + r.ε
  centre _ := u
  nonneg _ := ⟨by positivity, add_nonneg hu r.pos.le, hu⟩
  small := by
    rw [show 2 * u + (u + r.ε) + u = 4 * u + r.ε by ring]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hs

/-- At the corresponding slot we read the original charts in the original order. -/
theorem ofGroups_group (i : I) :
    (ofGroups q hα hu hs).group (Fintype.equivFin I i) = q i :=
  congrArg q ((Fintype.equivFin I).symm_apply_apply i)

/-- The separate estimates on each marking suffice for every label in the book. -/
theorem ofGroups_fits (h : ∀ i j, Nonempty (((q i).v j).Estimates u)) :
    ∀ l, (ofGroups q hα hu hs).Fits l :=
  fun l => ⟨u, h ((Fintype.equivFin I).symm l.1) l.2, le_rfl, le_rfl, le_rfl⟩

/-- The good phases test exactly the supplied groups, including the same windows
that will be used to form the arithmetic programs. -/
theorem ofGroups_good (z : UnitAddTorus (Fin d)) :
    (ofGroups q hα hu hs).list.Good z ↔ ∀ i, Flags.rms ((q i).read z) < α := by
  rw [good]
  change (∀ j, Flags.rms ((q ((Fintype.equivFin I).symm j)).read z) < α) ↔ _
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := (Fintype.equivFin I).symm.surjective i
    exact h j
  · exact fun h j => h _

include hα hu hs in
/-- In particular, the four estimates of Addendum Proposition 15 (A-3) on
the actual charts produce a book with no change of groups or of allowance. -/
theorem exists_of_paid (h : ∀ i j, BoundaryCosts.Cost.Paid ((q i).v j) u) :
    ∃ book : Book r k d, ∃ s : I ≃ Fin book.size,
      (∀ i, book.group (s i) = q i) ∧ (∀ l, book.Fits l) ∧ (∀ j, book.allowance j = α) :=
  ⟨ofGroups q hα hu hs, Fintype.equivFin I, ofGroups_group q hα hu hs,
    ofGroups_fits q hα hu hs (fun i j => BoundaryCosts.Cost.estimates _ (h i j)),
    fun _ => rfl⟩

end Groups

section Tests

variable {h D : ℕ} (q : Request h D × Test → Grouped r k d)
    {η : ℝ} (hη : 0 < η) (he : r.ε ≤ accuracy (η / 2) (5 * Request.count h D))

/-- The five tests on the request set have a positive uniform group count. -/
theorem groups_pos (h d : ℕ) : 0 < 5 * Request.count h d := by
  exact Nat.mul_pos (by decide) (Fintype.card_pos (α := Request h d))

/-- The pre-rotation book with half the phase error reserved as allowance in
native panel units. Its indices do not depend on the numbers of windows. -/
def ofTests : Book r k d :=
  ofGroups q (half_pos hη) (accuracy_pos (half_pos hη) (groups_pos h D)).le
    (accuracy_small (half_pos hη) (groups_pos h D) (groups_card h D).le r.pos.le he)

/-- The selected book uses the very group of the arithmetic enumeration. -/
theorem ofTests_group (i : Request h D × Test) :
    (ofTests q hη he).group (Fintype.equivFin _ i) = q i :=
  ofGroups_group _ _ _ _ i

/-- Label-by-label preparation from the two-factor estimates on the actual charts. -/
theorem ofTests_fits
    (hp : ∀ i j, Nonempty (((q i).v j).Estimates (accuracy (η / 2) (5 * Request.count h D)))) :
    ∀ l, (ofTests q hη he).Fits l :=
  ofGroups_fits _ _ _ _ hp

/-- At every good phase, read the unmodified groups in the request order. -/
theorem ofTests_good (z : UnitAddTorus (Fin d)) :
    (ofTests q hη he).list.Good z ↔ ∀ i, Flags.rms ((q i).read z) < η / 2 :=
  ofGroups_good _ _ _ _ z

end Tests

end
end SectionConjecture.LogBound.ProductDisks.Book
