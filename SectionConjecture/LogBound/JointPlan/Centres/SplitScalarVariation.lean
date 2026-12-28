import SectionConjecture.LogBound.JointPlan.Centres.CentredVariation
import SectionConjecture.LogBound.JointPlan.Centres.SplitScalarBounds

/-!
# Displacement of the long split scalar basis

The output slots contain the endpoint slots, so only the output
logarithms need a variation estimate. The two signed changes give
the frame and its inverse, on either list.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Restriction
open scoped Alphabet

private theorem slice_diff_le {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (e : ι → κ) (he : Function.Injective e) (f g : (ι → ℂ) →ₗ[ℂ] (ι → ℂ))
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ l a, ‖f (Pi.single a 1) l - g (Pi.single a 1) l‖ ≤ C)
    (l : ι) (a : κ) :
    ‖f (Pi.single a 1 ∘ e) l - g (Pi.single a 1 ∘ e) l‖ ≤ C := by
  by_cases ha : ∃ u, e u = a
  · obtain ⟨u, rfl⟩ := ha
    have eq : (Pi.single (e u) 1 : κ → ℂ) ∘ e = Pi.single u 1 := by
      funext i
      simp [Pi.single_apply, he.eq_iff]
    rw [eq]
    exact hf l u
  · have eq : (Pi.single a 1 : κ → ℂ) ∘ e = 0 := by
      funext i
      exact Pi.single_eq_of_ne (M := fun _ => ℂ) (show e i ≠ a from fun h => ha ⟨i, h⟩) 1
    rw [eq, map_zero, map_zero, sub_self, norm_zero]
    exact hC

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}

local notation "L" => LongScalar (systems W h d R I X O)

/-- The common entry error, with uniform bounds B for the logarithms
and δ for their differences. -/
def splitScalarError (h R N : ℕ) (B δ : ℝ) : ℝ :=
  ((2 * R - 1 : ℕ) : ℝ) * δ * splitScalarPrice h R N B

theorem splitScalarError_nonneg (h R N : ℕ) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    0 ≤ splitScalarError h R N B δ :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) (zero_le_one.trans (one_le_centredPrice _ _ hB))

variable (A : HodgeData (systems W h d R I X O).shape H) {B δ : ℝ}

set_option maxHeartbeats 400000 in
theorem scalarRecentre_entry_sub_le {z z' : Fin h → ℂ} {y y' : A.outputVariables.α → ℂ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hz : ∀ j, ‖z j‖ ≤ B) (hz' : ∀ j, ‖z' j‖ ≤ B) (dz : ∀ j, ‖z j - z' j‖ ≤ δ)
    (hy : ∀ j, ‖y j‖ ≤ B) (hy' : ∀ j, ‖y' j‖ ≤ B) (dy : ∀ j, ‖y j - y' j‖ ≤ δ)
    (l a : L) :
    ‖scalarRecentre A z y (Pi.single a 1) l - scalarRecentre A z' y' (Pi.single a 1) l‖ ≤
      splitScalarError h R (Fintype.card O.α) B δ := by
  have hC := splitScalarError_nonneg h R (Fintype.card O.α) hB hδ
  have same (u : ℂ) : ‖u - u‖ ≤ splitScalarError h R (Fintype.card O.α) B δ := by
    rwa [sub_self, norm_zero]
  have hR := A.order_pos
  rcases l with ((l | l) | ⟨⟩ | l | l | l)
  · exact slice_diff_le (fun j => (copySlot j : L)) (by
      intro i j hij; simpa [copySlot] using hij) (centredCoeff z) (centredCoeff z') hC
      (centredCoeff_entry_sub_le (n := 2 * R - 1) (le_max_left _ _) hR (by omega)
        hB hδ hz hz' dz) l a
  · exact same ((Pi.single a 1 : L → ℂ) (.inl (.inr l)))
  · exact same ((Pi.single a 1 : L → ℂ) (.inr (.inl ())))
  · exact same ((Pi.single a 1 : L → ℂ) (.inr (.inr (.inl l))))
  · exact same ((Pi.single a 1 : L → ℂ) (.inr (.inr (.inr (.inl l)))))
  · exact slice_diff_le (fun j => (outputSlot j : L)) (by
      intro i j hij; exact Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hij)))) (centredOut A y) (centredOut A y') hC
      (centredOut_entry_sub_le A (le_max_right _ _) le_rfl hB hδ hy hy' dy) l a

variable {A} {arc arc' : Bool} {p : Location A arc} {p' : Location A arc'}
    (E : Extension p) (E' : Extension p')

set_option maxHeartbeats 400000 in
/-- The original and displaced centres have the same scalar labels.
Neither the ramp nor a horizontal-logarithm equation occurs here. -/
theorem splitScalarFrame_entry_sub_le (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hy : ∀ j, ‖E.output j‖ ≤ B) (hy' : ∀ j, ‖E'.output j‖ ≤ B)
    (dy : ∀ j, ‖E.output j - E'.output j‖ ≤ δ) (l a : L) :
    ‖(splitScalarFrame E).mat l a - (splitScalarFrame E').mat l a‖ ≤
      splitScalarError h R (Fintype.card O.α) B δ ∧
    ‖(splitScalarFrame E).mat⁻¹ l a - (splitScalarFrame E').mat⁻¹ l a‖ ≤
      splitScalarError h R (Fintype.card O.α) B δ := by
  have hz (j : Fin h) : ‖E.endpoint j‖ ≤ B := by rw [E.same]; exact hy _
  have hz' (j : Fin h) : ‖E'.endpoint j‖ ≤ B := by rw [E'.same]; exact hy' _
  have dz (j : Fin h) : ‖E.endpoint j - E'.endpoint j‖ ≤ δ := by
    rw [E.same, E'.same]; exact dy _
  have neg (x y : ℂ) (hxy : ‖x - y‖ ≤ δ) : ‖-x - -y‖ ≤ δ := by
    rw [show -x - -y = -(x - y) by ring, norm_neg]
    exact hxy
  rw [splitScalarFrame_inv, splitScalarFrame_inv]
  exact ⟨scalarRecentre_entry_sub_le A (z := -E.endpoint) (z' := -E'.endpoint)
      (y := -E.output) (y' := -E'.output) hB hδ
      (fun j => by simpa using hz j) (fun j => by simpa using hz' j)
      (fun j => neg _ _ (dz j))
      (fun j => by simpa using hy j) (fun j => by simpa using hy' j)
      (fun j => neg _ _ (dy j)) l a,
    scalarRecentre_entry_sub_le A hB hδ hz hz' dz hy hy' dy l a⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
