import SectionConjecture.LogBound.JointPlan.Centres.SplitScalarVariation
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedTransport

/-!
# Entry errors in the scalar frame before imposing matching

The displaced correction is arbitrary. Only its difference from the
prescribed polynomial correction is priced on all inputs. For the
old correction itself only the copied polynomial inputs matter.
In particular the stationary time lists need no absolute bound here.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Restriction Matrix
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ}

local notation "L" => LongScalar (systems W h d R I X O)

/-- Subtract the displaced output contribution, still on the whole list. -/
def liftScalarMatrix (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) : Matrix L L ℂ :=
  LinearMap.toMatrix' (LinearMap.id - scalarPure ∘ₗ C)

theorem liftScalarMatrix_entry (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) (l a : L) :
    liftScalarMatrix C l a = (Pi.single a 1 : L → ℂ) l - scalarPure (C (Pi.single a 1)) l := rfl

private theorem pure_entry_norm {K : ℝ} (hK : 0 ≤ K) {x : O.α → ℂ}
    (hx : ∀ i, ‖x i‖ ≤ K) (l : L) : ‖scalarPure (W := W) x l‖ ≤ K := by
  have hz : ‖(0 : ℂ)‖ ≤ K := by rwa [norm_zero]
  rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> first | exact hz | exact hx _

theorem liftScalarMatrix_diff {η : ℝ} (hη : 0 ≤ η)
    {C C₀ : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)}
    (diff : ∀ a l, ‖C (Pi.single a 1) l - C₀ (Pi.single a 1) l‖ ≤ η) (l a : L) :
    ‖(liftScalarMatrix C - liftScalarMatrix C₀) l a‖ ≤ η := by
  rw [Matrix.sub_apply, liftScalarMatrix_entry, liftScalarMatrix_entry,
    sub_sub_sub_cancel_left, norm_sub_rev]
  have e : scalarPure (C (Pi.single a 1) - C₀ (Pi.single a 1)) l =
      scalarPure (C (Pi.single a 1)) l - scalarPure (C₀ (Pi.single a 1)) l := by
    rw [map_sub, Pi.sub_apply]
  rw [← e]
  exact pure_entry_norm hη (diff a) l

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
    {arc arc' : Bool} {p : Location A arc} {p' : Location A arc'}
    (E : Extension p) (E' : Extension p') (j : Fin R)

/-- The ideal correction as a map on the independent scalar list. -/
def scalarCorrectionMap : (L → ℂ) →ₗ[ℂ] (O.α → ℂ) :=
  polynomialCorrection E j ∘ₗ scalarIn

theorem liftScalarMatrix_ideal :
    liftScalarMatrix (scalarCorrectionMap E j) =
      LinearMap.toMatrix' (scalarTransport E j).symm.toLinearMap := by
  ext l a
  rfl

private theorem scalarCorrectionMap_output (a : O.α) :
    scalarCorrectionMap E j (Pi.single (outputSlot a) 1) = 0 := by
  have eq : (Pi.single (outputSlot a) 1 : L → ℂ) = scalarPure (Pi.single a 1) := by
    funext l
    rcases l with ((l | l) | ⟨⟩ | l | l | l)
    all_goals try
      rw [Pi.single_eq_of_ne (M := fun _ : L => ℂ) (by intro e; cases e)]
      rfl
    change (Pi.single (outputSlot a) 1 : L → ℂ) (outputSlot l) =
      (Pi.single a 1 : O.α → ℂ) l
    by_cases e : l = a
    · subst l
      simp
    · have h : (outputSlot l : L) ≠ outputSlot a := fun h =>
        e (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne e]
  rw [eq, scalarCorrectionMap, LinearMap.comp_apply, scalarIn_pure, polynomialCorrection_pure]

set_option maxHeartbeats 400000 in
private theorem split_change_support (t a : L)
    (ht : (splitScalarFrame E').mat t a ≠ (splitScalarFrame E).mat t a) :
    (∃ μ : Coeff h d R, t = copySlot μ) ∨ ∃ o : O.α, t = outputSlot o := by
  change scalarRecentre A (-E'.endpoint) (-E'.output) (Pi.single a 1) t ≠
    scalarRecentre A (-E.endpoint) (-E.output) (Pi.single a 1) t at ht
  rcases t with ((t | t) | ⟨⟩ | t | t | t)
  · exact Or.inl ⟨t, rfl⟩
  · exact (ht (Eq.refl ((Pi.single a 1 : L → ℂ) (.inl (.inr t))))).elim
  · exact (ht (Eq.refl ((Pi.single a 1 : L → ℂ) (.inr (.inl ()))))).elim
  · exact (ht (Eq.refl ((Pi.single a 1 : L → ℂ) (.inr (.inr (.inl t)))))).elim
  · exact (ht (Eq.refl ((Pi.single a 1 : L → ℂ) (.inr (.inr (.inr (.inl t))))))).elim
  · exact Or.inr ⟨t, rfl⟩

set_option maxHeartbeats 400000 in
private theorem liftScalarMatrix_split_diff {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (copied : ∀ μ : Coeff h d R, ∀ l,
      ‖scalarCorrectionMap E j (Pi.single (copySlot μ) 1) l‖ ≤ K)
    (split : ∀ t a, ‖(splitScalarFrame E').mat t a - (splitScalarFrame E).mat t a‖ ≤ ε)
    (l a : L) :
    ‖(liftScalarMatrix (scalarCorrectionMap E j) *
      ((splitScalarFrame E').mat - (splitScalarFrame E).mat)) l a‖ ≤
      Fintype.card L * ((1 + K) * ε) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t : L, (1 + K) * ε := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [Matrix.sub_apply]
      by_cases eq : (splitScalarFrame E').mat t a = (splitScalarFrame E).mat t a
      · rw [eq, sub_self, mul_zero, norm_zero]
        positivity
      have hc : ∀ u, ‖scalarCorrectionMap E j (Pi.single t 1) u‖ ≤ K := by
        rcases split_change_support E E' t a eq with ⟨μ, rfl⟩ | ⟨o, rfl⟩
        · exact copied μ
        · intro u
          rw [scalarCorrectionMap_output, Pi.zero_apply, norm_zero]
          exact hK
      have h1 : ‖(Pi.single t 1 : L → ℂ) l‖ ≤ 1 := by
        simpa only [Pi.norm_single, norm_one] using norm_le_pi_norm (Pi.single t 1 : L → ℂ) l
      rw [norm_mul, liftScalarMatrix_entry]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add h1 (pure_entry_norm hK hc l)))
        (split t a) (norm_nonneg _) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The total error is a sum of products with the split frame price
and its variation. The ideal transport is the inverse shear used to
lift the split frame to the active flag. -/
theorem activeScalarFrame_entry_sub_le (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    {B δ η K : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hy : ∀ l, ‖E.output l‖ ≤ B) (hy' : ∀ l, ‖E'.output l‖ ≤ B)
    (dy : ∀ l, ‖E'.output l - E.output l‖ ≤ δ)
    (copied : ∀ μ : Coeff h d R, ∀ l,
      ‖scalarCorrectionMap E j (Pi.single (copySlot μ) 1) l‖ ≤ K)
    (diff : ∀ a l, ‖C (Pi.single a 1) l - scalarCorrectionMap E j (Pi.single a 1) l‖ ≤ η)
    (l a : L) :
    ‖(liftScalarMatrix C * (splitScalarFrame E').mat) l a -
      (LinearMap.toMatrix' (scalarTransport E j).symm.toLinearMap * (splitScalarFrame E).mat) l a‖ ≤
      Fintype.card L * (η * splitScalarPrice h R (Fintype.card O.α) B) +
      Fintype.card L * ((1 + K) * splitScalarError h R (Fintype.card O.α) B δ) := by
  have eq {M M' S S' : Matrix L L ℂ} : M' * S' - M * S = (M' - M) * S' + M * (S' - S) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [← liftScalarMatrix_ideal, ← Matrix.sub_apply, eq, Matrix.add_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact transport_entry_mul_le (liftScalarMatrix_diff hη diff)
      (fun u v => (splitScalarFrame_bounded E' hB hy' u v).1) l a
  · exact liftScalarMatrix_split_diff E E' j hK (splitScalarError_nonneg _ _ _ hB hδ)
      copied (fun u v => (splitScalarFrame_entry_sub_le E' E hB hδ hy' hy dy u v).1) l a

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
