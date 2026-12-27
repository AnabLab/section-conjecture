import SectionConjecture.LogBound.LegendreBlock.Mobius
import SectionConjecture.LogBound.LegendreBlock.Existence

/-!
# The rank-four Legendre block on the boundary chart

For the moving logarithm in the addendum, take Hom from the pullback
along c w to the pullback along c y w / (1 + (y-1) w). Retain the
lifts and their actual arithmetic transport for the marked comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix IteratedPeriods
open scoped Kronecker

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}

/-- Two lifts of the indicated maps, with no constraint on the
choice of initial marking. -/
structure Pair (c : E) where
  nz : c ≠ 0
  model : Model E
  x₁ : Pass (chart c).U (line E).H
  x₂ : Pass (chart c).U (line E).H
  first : x₁.toHom = Chart.map c nz false
  second : x₂.toHom = Chart.map c nz true

theorem pair_exists (hc : c ≠ 0) : Nonempty (Pair c) := by
  obtain ⟨m⟩ := model_exists E
  obtain ⟨x₁, h₁⟩ := (Chart.map c hc false).exists_pass
  obtain ⟨x₂, h₂⟩ := (Chart.map c hc true).exists_pass
  exact ⟨hc, m, x₁, x₂, h₁, h₂⟩

/-- The common residue in the de Rham basis of the Legendre equation. -/
def residue : Sq := -num 0

theorem residue_square : residue * residue = 0 := by
  rw [residue, neg_mul_neg, num_sq (by simp [den])]

theorem residue_ne : residue ≠ 0 := neg_ne_zero.mpr (num_ne _)

namespace Pair

variable (a : Pair c)

theorem coord₁ (x : (chart c).U.Mark) :
    coord (a.x₁.lift x) = (c : ℂ) * (chart c).U.eval x ((chart c).open.X none) := by
  simpa using Chart.formula c a.first x

theorem coord₂ (x : (chart c).U.Mark) :
    let w := (chart c).U.eval x ((chart c).open.X none)
    let y := (chart c).U.eval x ((chart c).open.X (some ()))
    coord (a.x₂.lift x) = (c : ℂ)*y*w / (1+(y-1)*w) :=
  Chart.formula c a.second x

/-- In these marked coordinates no change of lattice is made. -/
def extended : Perfect (B := chart c) (hom a.model.L a.x₁ a.x₂) :=
  ((Chart.data c a.second).perfect a.model).tensor
    ((Chart.data c a.first).perfect a.model).dual

def variation : PeriodVariation (chart c) (Ix × Ix) := a.extended.extension.variation

theorem good : a.variation.Good :=
  a.extended.extension.good (hom_good _ _ _ a.model.ok)

theorem weight : a.variation.w = 0 := hom_weight _ _ _

theorem system : a.variation.toArithmeticSystem =
    (a.model.X.toArithmeticSystem.pull a.x₂).tensor (a.model.X.toArithmeticSystem.pull a.x₁).dual :=
  hom_system _ _ _ a.model.system

theorem comparison (x : (chart c).U.Mark) :
    a.variation.P x = glTens (a.model.X.P (a.x₂.lift x), glDual (a.model.X.P (a.x₁.lift x))) := by
  change (hom a.model.L a.x₁ a.x₂).P x = _
  rw [hom, Coeff.tensor_P, Coeff.dual_P, Coeff.pull_P, Coeff.pull_P, a.model.period]

theorem filtration (x : (chart c).H.Pt) :
    a.variation.Fd x = FlagInterpolation.std
      (fun i : Ix × Ix => ![(1 : ℤ),0] i.1 + -![1,0] i.2) := by
  change FlagInterpolation.std (hom a.model.L a.x₁ a.x₂).grade = _
  simp only [hom, Coeff.tensor_grade, Coeff.dual_grade, Coeff.pull_grade, a.model.grade]
  rfl

theorem pull_residue {b : Bool} {f : Pass (chart c).U (line E).H}
    (h : f.toHom = Chart.map c a.nz b) (y : (chart c).D.Pt) :
    ((((Chart.data c h).perfect a.model).ω none).map ((chart c).base.pt y)) = residue := by
  change ((Chart.data c h).u none • factor (Chart.data c h).t).map _ = _
  rw [Parameter.eval]
  change (((chart c).base.pt y (Chart.coeff c b none)) *
    (((chart c).base.pt y (Chart.parameter c b))^2 - 1)⁻¹) •
    num ((chart c).base.pt y (Chart.parameter c b)) = _
  rw [Chart.coeff_face, Chart.vanishes]
  simp [residue]

/-- On the face the residue acts by commutation with the common
two-dimensional residue. -/
theorem boundary (y : (chart c).D.Pt) :
    (a.variation.ω none).map ((chart c).base.pt y) =
      kroneckerSum residue (-residueᵀ) := by
  let s := (chart c).base.pt y
  let A := ((Chart.data c a.second).perfect a.model).ω none
  let B := ((Chart.data c a.first).perfect a.model).ω none
  change (A ⊗ₖ 1 + 1 ⊗ₖ (-Bᵀ)).map s = _
  have h : (A ⊗ₖ 1 + 1 ⊗ₖ (-Bᵀ)).map s =
      kroneckerSum (A.map s) (-(B.map s)ᵀ) := by
    ext ⟨i,i'⟩ ⟨j,j'⟩
    by_cases hi : i = j <;> by_cases hj : i' = j' <;>
      simp [kroneckerSum, kroneckerMap_apply, hi, hj]
  rw [h, show A.map s = _ from a.pull_residue a.second y,
    show B.map s = _ from a.pull_residue a.first y]

end Pair
end
end SectionConjecture.LogBound.LegendreBlock
