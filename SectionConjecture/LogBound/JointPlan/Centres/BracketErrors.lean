import SectionConjecture.LogBound.TorusExpansion.TranslatedTail
import SectionConjecture.LogBound.JointPlan.Centres.TableTimeReads

/-!
# Analytic error of the two brackets on the physical table

Use the global series over the coding field and the local series at
the sampled time. For the divided equation only the quotient needs
a coefficient bound. Its external factor is kept intact.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.RankCircuits.EC TorusExpansion
local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {F : Type} [Field F] [NumberField F] (e : F →ₐ[ℚ] ℂ)
    {r B a ρ ε : ℝ} {t : ℂ} {g : (Unit → ℂ) → ℂ} {G : PowerSeries ℂ}

local notation "s₀" => ((1 / 2 : ℝ) * (a * r))

/-- Bound a translated input coefficient by the discarded tail on the larger disc. -/
theorem translatedBracket_le (N : ℕ) (f : PowerSeries F)
    (hF : w∞.CoeffBound (fun _ : Unit => r) (PowerSeries.map e.toRingHom f) B)
    (ha : 0 < a) (ha' : a < 1)
    (glob : w∞.HasSeries (fun _ : Unit => s₀) g (PowerSeries.map e.toRingHom f))
    (loc : w∞.HasSeriesAt g (fun _ => t) G)
    (hρ : 0 < ρ) (ht : ‖t‖ + ρ ≤ s₀) (i : ℕ) (cost : B * a ^ (N + 1) * 2 ≤ ε * ρ ^ i) :
    ‖(translatedBracket e t N f).coeff i - PowerSeries.coeff i G‖ ≤ ε := by
  rw [norm_sub_rev, translatedBracket, ← PowerSeries.trunc_map]
  have err := TranslatedTail.gauss N hF ha ha'
  have h := TranslatedTail.coeff (PowerSeries.trunc (N + 1) (PowerSeries.map e.toRingHom f))
    glob loc err hρ ht i
  exact le_of_mul_le_mul_right (h.trans cost) (pow_pos hρ _)

/-- Charge the external factor once, after estimating the quotient tail. -/
theorem translatedQuotient_le (N R : ℕ) (θ : F) (f : PowerSeries F)
    (hF : w∞.CoeffBound (fun _ : Unit => r) (PowerSeries.map e.toRingHom f) B)
    (ha : 0 < a) (ha' : a < 1)
    (glob : w∞.HasSeries (fun _ : Unit => s₀) g
      (PowerSeries.map e.toRingHom ((PowerSeries.X - PowerSeries.C θ) ^ (2 * R - 1) * f)))
    (loc : w∞.HasSeriesAt g (fun _ => t) G)
    (hρ : 0 < ρ) (ht : ‖t‖ + ρ ≤ s₀) (i : ℕ)
    (cost : (s₀ + ‖e θ‖) ^ (2 * R - 1) * (B * a ^ (N + 1) * 2) ≤ ε * ρ ^ i) :
    ‖PowerSeries.coeff i G - (translatedQuotient e θ R t N f).coeff i‖ ≤ ε := by
  rw [map_mul, map_pow, map_sub, PowerSeries.map_X, PowerSeries.map_C] at glob
  rw [translatedQuotient, translatedBracket, ← PowerSeries.trunc_map]
  exact le_of_mul_le_mul_right
    ((TranslatedTail.multiplied N (2 * R - 1) (e θ) hF ha ha' glob loc hρ ht i).trans cost)
    (pow_pos hρ _)

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
