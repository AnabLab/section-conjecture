import SectionConjecture.LogBound.PeriodFlags.JetPartials
import SectionConjecture.LogBound.PeriodFlags.JetRowGerm
import SectionConjecture.LogBound.JointPlan.Centres.SampledLocations

/-!
# The relative row equations in formal coordinates

The coefficient with index μ in the Lie variables acquires the sign
(-1)^|μ|. Work with the actual logarithm jet, the quotient of the
polynomial ring by the indicated power of the coordinate ideal.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open MvPowerSeries Matrix JointPlan.Centres

variable {h d R : ℕ}

/-- Vanishing in the point jet is detected by exactly the words
indexing this step of the matrix. -/
theorem logJet_iff_word (i : Fin R) (f : MvPowerSeries (Fin h) ℂ) :
    logJet i f = 0 ↔ ∀ w : Word h (i + 1),
      constantCoeff (word (fun j => (jetPartial j).toLinearMap) (List.ofFn w.2) f) = 0 := by
  have test : logJet i f = 0 ↔
      ∀ e : Fin h →₀ ℕ, e.degree < i.val + 1 → coeff e f = 0 := by
    change Ideal.Quotient.mk _ (f.truncTotal (i.val + 1)) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
    exact forall_congr' fun e => forall_congr' fun he => by
      rw [coeff_truncTotal f he]
  rw [test, ← partials_iff_coeff]
  constructor
  · exact fun h₀ w => h₀ (List.ofFn w.2) (by rw [List.length_ofFn]; exact w.1.isLt)
  · intro h₀ w hw
    simpa only [List.ofFn_get] using h₀ ⟨⟨w.length, hw⟩, w.get⟩

/-- The scalar discrepancy before differentiating. -/
def rowDifference {A : Type} [CommRing A] (v : Ix h d R → A) (μ : Request h d) : A :=
  v (.inr (μ, default)) - (-1 : A) ^ μ.degree * v (.inl μ)

theorem row_pair_map {K B : Type} [Field K] [CharZero K] [CommRing B]
    (σ : K →+* B) (v : Ix h d R → B) (μ : Request h d) :
    (σ ∘ row d R μ) ⬝ᵥ v = rowDifference v μ := by
  have e : σ ∘ row d R μ = Pi.single (Sum.inr (μ, default)) (1 : B) -
      ((-1 : B) ^ μ.degree) • Pi.single (Sum.inl μ) (1 : B) := by
    funext j
    simp [row, Pi.single_apply, apply_ite σ]
  rw [e, sub_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
    one_mul, one_mul, smul_eq_mul]
  rfl

end SectionConjecture.LogBound.PeriodFlags
