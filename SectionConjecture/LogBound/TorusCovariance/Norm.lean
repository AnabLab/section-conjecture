import SectionConjecture.LogBound.TorusCovariance.Central
import SectionConjecture.LogBound.TorusActions.Pin

/-!
# The normalized change on columns and labels

Relate the computation in `TorusActions` to the finite permutation in
[S], `FourierFrames.rootTransport_relabel`.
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

/-- Normalize the full matrix by the common index offset. -/
def normalized (s : Shape) (χ : (ZMod n)ˣ) (v : s.Q → ZMod n) : GL s.Wire (ZMod n) :=
  GeneralLinearGroup.scalar s.Wire (χ ^ s.R) * s.twist χ v

omit [NeZero n] in
/-- The normalized matrix is the change already computed on columns. -/
theorem column (χ : (ZMod n)ˣ) (v : s.Q → ZMod n) (x : s.Wire → ZMod n) :
    (normalized s χ v).val *ᵥ x = TorusActions.wire s χ v x := by
  rw [normalized, Units.val_mul, ← mulVec_mulVec, GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Units.val_pow_eq_pow_val]
  funext j
  rw [mulVec_diagonal]
  rfl

/-- The normalized change acts on labels via the same finite representation. -/
def shift (D : ℕ) (χ : (ZMod n)ˣ) (v : s.Q → ZMod n) : GL (Fin D × m) ℂ :=
  permuteJets D (p (normalized s χ v))

omit [NeZero n] in
/-- The unnormalized permutation is followed by the common scale. -/
theorem shift_eq (D : ℕ) (χ : (ZMod n)ˣ) (v : s.Q → ZMod n) :
    shift p D χ v = permuteJets D (unitPerm p (χ ^ s.R)) *
      permuteJets D (p (s.twist χ v)) := by
  rw [shift, normalized, map_mul, map_mul]
  rfl

end
end SectionConjecture.LogBound.TorusCovariance
