import SectionConjecture.LogBound.TransportBounds.Frame
import SectionConjecture.LogBound.TransportBounds.Cut

/-!
# Nonunit endpoints of the shared gates

Section 23, Taylor costs at the receiving place. When the
centre and inverse centre at both ends have value at most B,
the cost in logs is at most three times the cutoff times log B.
-/

namespace SectionConjecture.LogBound.TransportBounds

noncomputable section
open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames PolyAction HeightBounds.RadicalBounds
open PowerSeries IntegralGerms


open Matrix OAI.Analysis.Fourier
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open scoped Classical
variable [UltrametricAbsoluteValue ℂ]
    {L : Type} [Fintype L] [DecidableEq L]
    {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
    {ζ : ℂ} {a : EndpointRoots s c i N} {B : ℝ}
    (hN : ν (N : ℂ) = 1) (hζ : IsPrimitiveRoot ζ N) (ha : a.Settled ν ζ)
    (hB : 1 ≤ B) (hr : ν (a.r i ^ N) ≤ B) (hi : ν ((a.r i ^ N)⁻¹) ≤ B)
    (p : GL s.Wire (ZMod N) →* Equiv.Perm L)


variable {b : EndpointRoots s c i N} (hb : b.Settled ν ζ)
    (hk : ν (b.r i ^ N) ≤ B) (hl : ν ((b.r i ^ N)⁻¹) ≤ B)
include hN hζ ha hB hr hi hb hk hl

/-- The transport in arbitrary root markings has a bound
linear in the cutoff in logarithmic units. -/
theorem forward (D : ℕ) :
    EntrywiseNormBound (rootTransport D p ζ a b).val (B ^ (3 * D)) := by
  have gap : ν ((b.expand ζ).x - (a.expand ζ).x) ≤ B := by
    rw [sub_eq_add_neg]
    exact (ultrametric _ _).trans (by
      rw [ν.map_neg, EndpointRoots.expand_x, EndpointRoots.expand_x]
      exact max_le hk hr)
  rw [rootTransport_val _ _ hζ, transitionMatrix,
    show 3 * D = D + D + D by omega, pow_add, pow_add]
  exact ((cut hB (direct hN hζ hb hB hk hl p) D).mul (shift hB L D gap)).mul
    (cut hB (reverse hN hζ ha hB hr hi p) D)

/-- The same bound for the matrix and its actual inverse.
No choice of root orders enters the exponent. -/
theorem both (D : ℕ) :
    let T := rootTransport D p ζ a b
    EntrywiseNormBound T.val (B ^ (3 * D)) ∧
      EntrywiseNormBound T⁻¹.val (B ^ (3 * D)) := by
  intro T
  refine ⟨forward hN hζ ha hB hr hi p hb hk hl D, ?_⟩
  unfold T
  rw [rootTransport_inv _ _ hζ]
  exact forward hN hζ hb hB hk hl p ha hr hi D

end
end SectionConjecture.LogBound.TransportBounds
