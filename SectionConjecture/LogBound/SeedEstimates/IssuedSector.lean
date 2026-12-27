import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf

/-!
# The sector bound from the actual cusp depth

An issued phase has logarithm of imaginary size controlled by the cusp
depth. Subtracting the chosen turn gives the polynomial spin parameter
without any arithmetic condition on the displaced mark.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.Displaced

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport

theorem sector_poly : ∀ᵂ M, ∀ {S : Transport.Scale}, Huge S.k → Limited S.C → 0 ≤ S.C →
    ∀ {β} (x : S.Phase β), Holds (Poly S.k) x.sector := by
  eventually M =>
  intro S hk hc pos β x
  have e : ☆(⬡(x.sector) + (⬡(x.turn) : ℂ)) = x.τ := by
    transfer
    simp
  refine ‡tau_poly hk hc pos x.sector ?_ ?_
  · have q : ☆(Puiseux.q (⬡(x.sector))) = x.w := by
      generalize x.sector = z at *
      transfer [e]
      rw [← e, Puiseux.q_add, Tangent.q_int, mul_one]
    transfer [q, x.radius_q]
    rwa [q]
  · transfer
    rw [Complex.sub_re, Complex.intCast_re, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le

end SectionConjecture.LogBound.SeedEstimates.Displaced
