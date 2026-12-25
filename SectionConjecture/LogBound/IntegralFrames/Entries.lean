import SectionConjecture.LogBound.IntegralFrames.Factors

/-!
# Coefficients of the pinned Fourier products

Lemma 21.5 (`lem:fixD`). Keep exactly the permutations and
series used by the frame. The same return group suffices for
both directions, with a possibly nonfaithful action.
-/

namespace SectionConjecture.LogBound.IntegralFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames PolyAction HeightBounds.RadicalBounds
open PowerSeries IntegralGerms

variable {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open Matrix
variable [UltrametricAbsoluteValue ℂ]
variable {ζ : ℂ} {a : EndpointRoots s c i N}
    (ha : a.Settled ν ζ) (hu : ν (a.r i ^ N) = 1)
    (hζ : IsPrimitiveRoot ζ N) (hN : ν (N : ℂ) = 1)

open LocalTaylor LocalFourier
open scoped Classical

variable {L : Type} [Fintype L] [DecidableEq L]
    (p : GL s.Wire (ZMod N) →* Equiv.Perm L)

/-- The representation used in both expansions. -/
def action (c : s.Code) (i : s.Q) :
    s.returns c i (ZMod N) →* Equiv.Perm L :=
  p.comp (s.returns c i (ZMod N)).subtype

include ha hu hζ hN

/-- All forward coefficients have integral weights in the
group algebra, in the actual additive parameter. -/
theorem direct (k : ℕ) :
    Coefficient (action p c i) (atDegree k
      (frameMatrix p ζ ((a.expand ζ).v i).val (fun j => ((a.expand ζ).w j).val))) :=
  product ((letters ha hu hζ hN).direct (action p c i) hζ hN)
    ((line ha hu hN).direct (action p c i) hζ hN) k

/-- Inverting the frame reverses the order of the factors. -/
theorem reverse (k : ℕ) :
    Coefficient (action p c i) (atDegree k
      (frameMatrixInv p ζ ((a.expand ζ).v i).val (fun j => ((a.expand ζ).w j).val))) := by
  have h := product ((line ha hu hN).reverse (action p c i) hζ hN)
    ((letters ha hu hζ hN).reverse (action p c i) hζ hN) k
  have hu' (u : ℂ⟦X⟧ˣ) : u.val⁻¹ = (u⁻¹).val :=
    left_inv_eq_right_inv
      (PowerSeries.inv_mul_cancel _ (u.isUnit.map constantCoeff).ne_zero) u.val_inv
  simp only [frameMatrixInv, Pi.inv_def, hu']
  exact h

end
end SectionConjecture.LogBound.IntegralFrames
