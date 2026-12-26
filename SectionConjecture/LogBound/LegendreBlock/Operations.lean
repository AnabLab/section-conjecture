import SectionConjecture.LogBound.LegendreBlock.Variation
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorAlgebra

/-!
# The logarithmic connection on a Hom

An invertible pairing over the whole chart permits dualization before
specialization. The two residues in the tensor connection commute.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix Groups IteratedPeriods
open scoped Kronecker

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι m n : Type} [Fintype ι] [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {B : BoundaryPair E ι}

/-- An extension with a perfect pairing on the boundary chart. -/
structure Perfect (V : Coeff B.U n) where
  J : GL n B.A
  ω : Option ι → Matrix n n B.A
  pairing (x : B.U.Mark) : GeneralLinearGroup.map (B.U.eval x) V.J =
    GeneralLinearGroup.map (B.loc.pt (B.U.loc x)).toRingHom J
  smooth (g : Plot B.U) : V.omega.map g.hit = along (B := B) ω g
  nil (y : B.D.Pt) : IsNilpotent ((ω none).map (B.base.pt y))

namespace Perfect

variable {V : Coeff B.U m} {W : Coeff B.U n} (d : Perfect (B := B) V)
    (e : Perfect (B := B) W)

/-- Forget invertibility after forming the Hom. -/
def extension : Extension (B := B) V where
  J := d.J.val
  ω := d.ω
  pairing x := congrArg Units.val (d.pairing x)
  smooth := d.smooth
  nil := d.nil

/-- Dualize in the constant dual frame. -/
def dual : Perfect (B := B) V.dual where
  J := glDual d.J
  ω i := -(d.ω i)ᵀ
  pairing x := by rw [Coeff.dual_J, map_glDual, d.pairing, map_glDual]
  smooth g := by
    rw [Coeff.dual_omega]
    have h : (-V.omegaᵀ).map g.hit = -(V.omega.map g.hit)ᵀ := by
      ext i j
      simp
    rw [h, d.smooth]
    ext i j
    simp [along, Matrix.sum_apply, Finset.sum_neg_distrib]
  nil y := by
    have h : (-(d.ω none)ᵀ).map (B.base.pt y) = -((d.ω none).map (B.base.pt y))ᵀ := by
      ext i j
      simp
    rw [h]
    apply IsNilpotent.neg
    obtain ⟨k, hk⟩ := d.nil y
    exact ⟨k, by rw [← transpose_pow, hk, transpose_zero]⟩

/-- Tensor the two extended connections in the original bases. -/
def tensor : Perfect (B := B) (V.tensor W) where
  J := glTens (d.J, e.J)
  ω i := d.ω i ⊗ₖ 1 + 1 ⊗ₖ e.ω i
  pairing x := by rw [Coeff.tensor_J, map_glTens, map_glTens, d.pairing, e.pairing]
  smooth g := by
    rw [Coeff.tensor_omega]
    have h : (tensorConnection V.omega W.omega).map g.hit =
        V.omega.map g.hit ⊗ₖ 1 + 1 ⊗ₖ W.omega.map g.hit := by
      ext ⟨i,i'⟩ ⟨j,j'⟩
      by_cases a : i = j <;> by_cases b : i' = j' <;>
        simp [tensorConnection, kroneckerMap_apply, a, b]
    rw [h, d.smooth, e.smooth]
    ext ⟨i,i'⟩ ⟨j,j'⟩
    by_cases a : i = j <;> by_cases b : i' = j' <;>
      simp [along, kroneckerMap_apply, a, b, Matrix.sum_apply,
        mul_add, Finset.sum_add_distrib]
  nil y := by
    convert isNilpotent_kroneckerSum (d.nil y) (e.nil y) using 1
    ext ⟨i,i'⟩ ⟨j,j'⟩
    by_cases a : i = j <;> by_cases b : i' = j' <;>
      simp [kroneckerSum, kroneckerMap_apply, a, b]

end Perfect
end
end SectionConjecture.LogBound.LegendreBlock
