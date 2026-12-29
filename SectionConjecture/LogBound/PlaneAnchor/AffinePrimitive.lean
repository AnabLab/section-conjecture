import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.Geo.Log.SecInto

/-!
# Regular primitives on smooth affine curves

This file proves that a ring one-form on a smooth affine complex curve has zero de Rham
class exactly when it has a global regular primitive, as required by C2.3 of the curve
construction for issue #2721 (issue #3319).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Geo LogFam

/-- A ring one-form on a smooth affine complex curve has zero de Rham
class exactly when it is the differential of a global regular function. -/
theorem affine_primitive_iff (Y : SchFT ℂ) [IsAffine Y.X] [Smooth Y.π]
    (hd : ∀ z, Y.π.rdim z = 1) (w : (rd (Sp.adj Y.π)).cdga.Piece 1) :
    ((Ninto ℂ).app (op Y)).H 1 (((NΓ ℂ).obj (op Y)).cl ((toNΓ Y).f 1 w)) = 0 ↔
      ∃ H : Γ(Y.X, ⊤), w = (rd (Sp.adj Y.π)).dx₁ H := by
  let S := (NΓ ℂ).obj (op Y)
  let D := rd (Sp.adj Y.π)
  have : Subsingleton (S.E (1 + 1)) :=
    NΓ_subsingleton_high Y (fun z ↦ by rw [hd z]; decide)
  have hcycle : S.Cycle ((toNΓ Y).f 1 w) := Subsingleton.elim _ _
  have hdiff (H : Γ(Y.X, ⊤)) :
      S.d (i := 0) (j := 1) (by decide) ((toNΓ Y).f 0 (D.base H)) =
        (toNΓ Y).f 1 (D.dx₁ H) := by
    rw [Cx.Hom.comm]
    exact congrArg ((toNΓ Y).f 1) (Diff.diff_base D H)
  rw [map_eq_zero_iff _ (Ninto_qiso_affine Y 1).injective,
    Cx.cl_eq_zero hcycle, Cx.bdry_iff (i := 0) (j := 1) (by decide)]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨a, rfl⟩ := (toNΓ_bijective Y 0).surjective u
    obtain ⟨H, rfl⟩ := D.base.surjective a
    refine ⟨H, (toNΓ_bijective Y 1).injective ?_⟩
    exact ((hdiff H).symm.trans hu).symm
  · rintro ⟨H, rfl⟩
    exact ⟨(toNΓ Y).f 0 (D.base H), hdiff H⟩

end SectionConjecture.LogBound.PlaneTest
