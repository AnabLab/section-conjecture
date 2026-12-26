import SectionConjecture.LogBound.ReceiverSize.Point
import SectionConjecture.LogBound.ReceiverRamp.Slots

/-!
# Norms of all letters at the end of the ramp

Proof-OrdinaryRun §§1 and 7. Only the two varying slots,
the point coefficients and the factorial can contribute.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters Groups
open Coding.OutputJets ShutterMonomials ReceiverRamp
open VolumeComparison Puiseux ArcGates
open LocalWeights LocalWeights.UltrametricAbsoluteValue

variable {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
  {β θ : K} (U : Marking N D g β θ) (hβ : β ≠ 0) {V : FI}
  {p : Nat.Primes} {L : Type} (l : Ramp L p N)
  (σ : K →+* completedAt (some p)) (τ : completedAt (some p) →+* ℂ)
  (P : V.α → K)

/-- Magnitudes of the values, independent of the choice of marked roots. -/
def magnitudes (θ : K) (g : EncodingParameters) : output V → ℝ :=
  Sum.elim (Sum.elim (fun i => ‖σ (P i ^ N)‖) (fun _ => 1))
    ![‖σ θ‖, 1, ‖l.z l.u ^ (l.e l.u : ℕ)‖, 1, 1, ‖(g.H : completedAt (some p))‖]

variable [HasFullValueGroup]

private theorem cast_norm (hν : ∀ x, ν (τ x) = ‖x‖) (n : ℕ) :
    ν (n : ℂ) = ‖(n : completedAt (some p))‖ := by
  rw [← hν, map_natCast τ]

/-- At a tame receiver the inverse denominator, the basis and both binary
letters have norm one. -/
theorem norm_values (hν : ∀ x, ν (τ x) = ‖x‖) (odd : ν (2 : ℂ) = 1)
    (unit : ‖σ β‖ = 1) (hc : p.val.Coprime D) (Y : V.α → ℂˣ) (t : ℂˣ)
    (ht : τ (σ U.time) = t) (hY : ∀ i, ν ((Y i ^ N : ℂˣ) : ℂ) = ‖σ (P i ^ N)‖)
    (i : output V) :
    ν (U.values hβ (τ.comp σ) Y (l.last τ) t i : ℂ) = magnitudes l σ P θ g i := by
  have hb := U.base hβ (τ.comp σ) Y (l.last τ) t
  rcases i with (i | i) | i
  · exact hY i
  · cases i
    rw [U.basis, RingHom.comp_apply, hν, unit]
    rfl
  · fin_cases i
    · change ν ((t ^ N : ℂˣ) : ℂ) = ‖σ θ‖
      rw [Units.val_pow_eq_pow_val, ← ht, ← map_pow, ← map_pow, U.clock, hν]
    · exact (congrArg ν hb.binary).trans odd
    · change ν ((l.last τ ^ N : ℂˣ) : ℂ) = ‖l.z l.u ^ (l.e l.u : ℕ)‖
      rw [l.last_pow, hν]
    · have : NeZero D := ⟨fun h => p.property.coprime_iff_not_dvd.mp hc
        (h.symm ▸ dvd_zero _)⟩
      have he := congrArg ν hb.denominator
      rw [map_mul, cast_norm τ hν, norm_natCast_of_wild (σ := σ)
        (LocalEstimates.Facet.wild_coprime (p.property.coprime_iff_not_dvd.mp hc)),
        one_mul, map_one] at he
      exact he
    · exact (congrArg ν (U.shutter hβ (τ.comp σ) Y (l.last τ) t)).trans odd
    · exact (congrArg ν hb.factorial).trans (cast_norm τ hν g.H)

end
end SectionConjecture.LogBound.ShutterRoots.Marking
