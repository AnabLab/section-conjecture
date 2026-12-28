import SectionConjecture.LogBound.JointPlan.Centres.ScalarTransport
import SectionConjecture.LogBound.JointPlan.Centres.BoundedCorrection

/-!
# Entry bounds for the scalar change of basis

Insertion sends each standard scalar vector to one standard parameter
vector outside the moving polynomial. Thus the correction bound applies
without a sum over the list. Both signs of the shear cost the same.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Restriction Equations.Jet Classical
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ}

local notation "Z₀" => systems W h d R I X O
local notation "Params" => Param (Systems.shape Z₀) h d R

/-- Inserting the zero moving polynomial just renumbers a scalar column. -/
theorem scalarIn_single (a : LongScalar Z₀) (t : ℂ) :
    ∃ l : Params, scalarIn (Pi.single a t) = Pi.single l t := by
  let e : LongScalar Z₀ ≃ (Coeff h d R ⊕ I.α ⊕ (Systems.shape Z₀).shared.α) :=
    Equiv.sumAssoc _ _ _
  have ev (i : LongScalar Z₀) :
      scalarIn (Pi.single a t) (.inr (e i)) = (Pi.single a t : LongScalar Z₀ → ℂ) i := by
    rcases i with ((i | i) | ⟨⟩ | i | i | i) <;> rfl
  refine ⟨.inr (e a), ?_⟩
  funext i
  rcases i with i | i
  · change (0 : ℂ) = (Pi.single (Sum.inr (e a) : Params) t : Params → ℂ) (.inl i)
    simp
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [ev]
    by_cases hi : i = a
    · subst i
      simp
    · have he : (Sum.inr (e i) : Params) ≠ Sum.inr (e a) := fun h => hi (e.injective (Sum.inr.inj h))
      rw [Pi.single_eq_of_ne hi]
      symm
      exact Pi.single_eq_of_ne (M := fun _ : Params => ℂ) he t

private theorem scalarPure_entry_le {C : ℝ} (hC : 0 ≤ C) {o : O.α → ℂ}
    (ho : ∀ i, ‖o i‖ ≤ C) (l : LongScalar Z₀) :
    ‖scalarPure (W := W) o l‖ ≤ C := by
  have hz : ‖(0 : ℂ)‖ ≤ C := by rwa [norm_zero]
  rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> first | exact hz | exact ho _

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
  {b : Location A false} {E : Extension b} {B : ℝ} {Bd : Scales.Band} {k : ℝ}

local notation "price" => polynomialCorrectionPrice (Systems.shape Z₀) d R B
  (Real.exp (k ^ (Bd.α + 10 * Bd.upper)))

set_option maxHeartbeats 400000 in
/-- Forward and inverse matrix entries in the standard scalar basis. -/
theorem scalarTransport_entry_le
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (hconv : Conversion E B) (j : Fin R) (l a : LongScalar Z₀) :
    ‖scalarTransport E j (Pi.single a 1) l‖ ≤ 1 + price ∧
    ‖(scalarTransport E j).symm (Pi.single a 1) l‖ ≤ 1 + price := by
  have hB := zero_le_one.trans hconv.one_le
  have hC : 0 ≤ price := by
    unfold polynomialCorrectionPrice outJetSectionPrice commonEffectPrice commonInputPrice
      copiedMultiplierPrice
    positivity
  have hδ : ‖scalarPure (W := W) (polynomialCorrection E j (scalarIn (Pi.single a 1))) l‖
      ≤ price := by
    apply scalarPure_entry_le hC
    obtain ⟨u, hu⟩ := scalarIn_single a 1
    rw [hu]
    exact polynomialCorrection_entry_le hA hconv j u (by rw [← hu]; rfl)
  have h1 : ‖(Pi.single a 1 : LongScalar Z₀ → ℂ) l‖ ≤ 1 := by
    simpa only [Pi.norm_single, norm_one] using norm_le_pi_norm (Pi.single a 1 : LongScalar Z₀ → ℂ) l
  rw [scalarTransport_apply, scalarTransport_symm_apply, Pi.add_apply, Pi.sub_apply]
  exact ⟨(norm_add_le _ _).trans (add_le_add h1 hδ),
    (norm_sub_le _ _).trans (add_le_add h1 hδ)⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
