import SectionConjecture.LogBound.TorusCovariance.Norm
import SectionConjecture.LogBound.TorusCovariance.Series

/-!
# Covariance in the original Tate weights

Proposition `prop:L202` (2). Relate the two normalized changes
by an exact matrix identity, for every finite action used by the gate.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {c : s.Code} {i : s.Q} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)
  {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)

include hζ in
/-- [S], markings, with the Tate normalization of the paths.
The same change works on the right and left gates of all jet orders. -/
theorem relabel (D : ℕ) {ζ' : ℂ} {χ : (ZMod n)ˣ} {d e : s.Q → ZMod n}
    {a a' b b' : EndpointRoots s c i n}
    (ha : Mark ζ ζ' χ d a a') (hb : Mark ζ ζ' χ e b b')
    (hde : ∀ j, j ≠ i → d j = e j) :
    rootTransport D p ζ' a' b' =
      shift p D χ e * rootTransport D p ζ a b * (shift p D χ d)⁻¹ := by
  have hζ' : IsPrimitiveRoot ζ' n := ha.gen.symm ▸ powVal_primitive hζ χ
  have h := _root_.eq_mul_inv_iff_mul_eq.mp
    (rootTransport_relabel p D hζ ha hb hde)
  rw [shift_eq, shift_eq, _root_.eq_mul_inv_iff_mul_eq, ← mul_assoc,
    ← gate p hζ', mul_assoc, h, mul_assoc]

omit [NeZero n] in
/-- Composition in relative markings uses the exponent of the
second step in the generator of the first. -/
theorem composition (χ ψ : (ZMod n)ˣ) (v w : s.Q → ZMod n) :
    normalized s ψ w * normalized s χ v =
      normalized s (χ * ψ) (v + χ.val • w) := by
  rw [normalized, normalized, normalized, mul_pow, map_mul, ← mul_assoc,
    mul_assoc _ (s.twist ψ w), ← GeneralLinearGroup.scalar_commute, ← mul_assoc,
    mul_assoc _ (s.twist ψ w), s.twist_mul_twist, GeneralLinearGroup.scalar_commute]

end
end SectionConjecture.LogBound.TorusCovariance
