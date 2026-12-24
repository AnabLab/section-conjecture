import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.MarkingCovariance

/-!
# The common scale on a finite Fourier frame

In the proof of Addendum `prop:L202` (2) the full input index
has to be recovered from the reversed grade used by [S].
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

/-- The common scale on a wire, acting on its finite labels. -/
def unitPerm (u : (ZMod n)ˣ) : Perm m :=
  p (GeneralLinearGroup.scalar s.Wire u)

omit [NeZero n] [Fintype m] [DecidableEq m] in
/-- A common scale commutes with the action of every wire matrix,
including each translation and each shear. -/
theorem commute (u : (ZMod n)ˣ) (g : GL s.Wire (ZMod n)) :
    unitPerm p u * p g = p g * unitPerm p u := by
  rw [unitPerm, ← map_mul, ← map_mul, GeneralLinearGroup.scalar_commute]

include hζ in
/-- A label permutation commuting with all characters commutes
with the Fourier frame. This also covers the one-element digit ring. -/
theorem characters {A J : Type} [CommSemiring A] [Algebra ℂ A]
    [Fintype J] [DecidableEq J] (P : (J → ZMod n) → Perm m) (g : Perm m)
    (hg : ∀ d, g * P d = P d * g) (v : J → A) :
    g.pmat A * characterMatrix ζ P v = characterMatrix ζ P v * g.pmat A := by
  have h1 : ζ ^ (1 : ZMod n).val = ζ := by
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hζ.pow_eq_one, pow_one]
  have hv : ∀ d, g * P d =
      P (((1 : (ZMod n)ˣ)⁻¹).val • (d ∘ Equiv.refl J)) * g := by
    intro d
    simpa using hg d
  have he := characterMatrix_relabel hζ 1 (Equiv.refl J) g hv v
  rw [Units.val_one, h1] at he
  exact he

end
end SectionConjecture.LogBound.TorusCovariance
