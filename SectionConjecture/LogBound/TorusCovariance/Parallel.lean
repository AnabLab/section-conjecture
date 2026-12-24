import SectionConjecture.LogBound.TorusCovariance.Leg

/-!
# Fresh modes for successive scalar gates

Appendix `sec:junction`. Act on every previous mode simultaneously
without identifying different mode coordinates.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {n : ℕ}
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)

open scoped Kronecker

/-- Permutation matrix on the whole current label space. -/
def matrix : Perm m →* GL m ℂ :=
  MonoidHom.toHomUnits {
    toFun := fun g => g.pmat ℂ
    map_one' := Equiv.pmat_one
    map_mul' := Equiv.pmat_mul_perm
  }

/-- Add one independent jet slot. All earlier operators act without
changing this new index. -/
def keep (D : ℕ) : GL m ℂ →* GL (Fin D × m) ℂ :=
  MonoidHom.toHomUnits {
    toFun := fun g => (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ g.val
    map_one' := by rw [Units.val_one, one_kronecker_one]
    map_mul' := by
      intro g f
      rw [Units.val_mul, ← mul_kronecker_mul, one_mul]
  }

/-- Extend the same label action, keeping all mode coordinates fixed. -/
def extend (D : ℕ) : GL s.Wire (ZMod n) →* Perm (Fin D × m) where
  toFun g := (Equiv.refl _).prodCongr (p g)
  map_one' := by rw [map_one]; rfl
  map_mul' g f := by rw [map_mul]; rfl

/-- The two extensions agree precisely with the action in the
pinned scalar gate. -/
theorem extend_eq (D : ℕ) (g : GL s.Wire (ZMod n)) :
    matrix (extend p D g) = permuteJets D (p g) := by
  apply Units.ext
  change ((Equiv.refl (Fin D)).prodCongr (p g)).pmat ℂ =
    (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (p g).pmat ℂ
  rw [Equiv.pmat_prodCongr, Equiv.pmat_refl]

/-- Any matrix from the earlier permutation action extends by the
same map as a general earlier operator. -/
theorem keep_matrix (D : ℕ) (g : Perm m) :
    keep D (matrix g) = permuteJets D g := Units.ext rfl

end
end SectionConjecture.LogBound.TorusCovariance
