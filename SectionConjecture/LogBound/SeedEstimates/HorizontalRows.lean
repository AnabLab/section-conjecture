import SectionConjecture.LogBound.PeriodFlags.RowPartials
import SectionConjecture.LogBound.SeedEstimates.JetOpen

/-!
# Covariant rows at the centre of a horizontal lift

Only functions on the chart have to be regular power series at the
chosen point. The generic field and the series map into a common
differential algebra. Differentiate there, then descend the equations
to series and take constant terms. This allows relations among the
coordinates at the centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags
open PeriodFlags Matrix MvPowerSeries JointPlan.Centres

variable {K : IntermediateField ℚ ℂ} {h d R : ℕ} {S : FlagData K h}
    {t : FrameData S d R} {D : Desk K} (c : JetChart t D)
    {B : Type} [CommRing B] [Algebra ℚ B]

variable (σ : K →+* B) (ι : MvPowerSeries (Fin h) ℂ →+* B) (Δ : Fin h → Derivation ℚ B B)
    (hσ : ∀ j x, Δ j (σ x) = σ (S.δ j x))
    (hι : ∀ j x, Δ j (ι x) = ι (jetPartial j x))

include hι in
private theorem word_map (w : List (Fin h)) (a : MvPowerSeries (Fin h) ℂ) :
    word (fun j => (Δ j).toLinearMap) w (ι a) =
      ι (word (fun j => (jetPartial j).toLinearMap) w a) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [word_cons, LinearMap.comp_apply, ih, word_cons, LinearMap.comp_apply]
    exact hι j _

variable (inj : Function.Injective ι) (ρ : D.A →+* MvPowerSeries (Fin h) ℂ)
    (reg : ∀ a, ι (ρ a) = σ (D.val a)) (f : PeriodFlags.Ix h d R → MvPowerSeries (Fin h) ℂ)
    (flat : ∀ j, Δ j ∘ (ι ∘ f) + (conn S d R (S.δ j)).map σ *ᵥ (ι ∘ f) = 0)

include hσ hι inj reg flat

set_option maxHeartbeats 400000 in
/-- Take a single derivative in the listed family of words, before
specializing. The entire answer belongs to the ring of regular series. -/
theorem horizontal_row (i : Fin R) (μ : Request h d) (w : Word h (i + 1)) :
    ((rowsAt c.entry i).map ρ *ᵥ f) (μ, w) =
      word (fun j => (jetPartial j).toLinearMap) (List.ofFn w.2) (rowDifference f μ) := by
  have mat : ((rowsAt c.entry i).map ρ).map ι = (rows S d R (i + 1)).map σ := by
    ext p j
    simp only [rowsAt, Matrix.map_apply, Matrix.of_apply, reg, c.value, FrameData.val]
  apply inj
  rw [RingHom.map_mulVec, mat, rows_mulVec_of_horizontal S σ Δ hσ (ι ∘ f) flat,
    row_pair_map, ← word_map ι Δ hι]
  have eq : rowDifference (ι ∘ f) μ = ι (rowDifference f μ) := by
    simp only [rowDifference, Function.comp_apply, map_sub, map_mul, map_pow, map_neg, map_one]
  rw [eq]

set_option maxHeartbeats 400000 in
/-- The covariant row test at this return is exactly the vanishing
of the signed relative equations in its logarithm jet. -/
theorem horizontal_test (i : Fin R) :
    (rowsAt c.entry i).map (constantCoeff.comp ρ) *ᵥ (constantCoeff ∘ f) = 0 ↔
      ∀ μ : Request h d, logJet i (rowDifference f μ) = 0 := by
  have entry (μ : Request h d) (w : Word h (i + 1)) :
      ((rowsAt c.entry i).map (constantCoeff.comp ρ) *ᵥ (constantCoeff ∘ f)) (μ, w) =
        constantCoeff (word (fun j => (jetPartial j).toLinearMap) (List.ofFn w.2)
          (rowDifference f μ)) := by
    rw [← c.horizontal_row σ ι Δ hσ hι inj ρ reg f flat, RingHom.map_mulVec]
    rfl
  constructor
  · intro h₀ μ
    rw [logJet_iff_word]
    intro w
    rw [← entry, h₀, Pi.zero_apply]
  · intro h₀
    funext p
    obtain ⟨μ, w⟩ := p
    rw [entry]
    exact (logJet_iff_word _ _).mp (h₀ μ) w

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
