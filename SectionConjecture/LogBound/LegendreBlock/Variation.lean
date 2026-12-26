import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Dual
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.QuasiUnipotence
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Variation

/-!
# The weight-zero coefficient of two marked Legendre pullbacks

For one Kummer coordinate in the moving system of the addendum,
retain both maps to the Legendre line and one common coefficient.
The order of the factors is target, dual source. To extend the
smooth coefficient over the boundary it suffices to extend the
pairing and give the logarithmic differential with nilpotent residue.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open KaehlerDifferential

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

section

variable {H : Hall} (L : Coeff (LegendreFamily.line E).H (Fin 2))
    (f₁ f₂ : Pass H (LegendreFamily.line E).H)

/-- The four integral coordinates represent maps from the first
marked Legendre fibre to the second. -/
def hom : Coeff H (Fin 2 × Fin 2) :=
  (L.pull f₂).tensor (L.pull f₁).dual

theorem hom_good (h : L.Good) : (hom L f₁ f₂).Good :=
  (h.pull f₂).tensor (h.pull f₁).dual

theorem hom_weight : (hom L f₁ f₂).w = 0 := by
  rw [hom, Coeff.tensor_w, Coeff.dual_w, Coeff.pull_w, Coeff.pull_w, add_neg_cancel]

/-- The scalar in the polarization cancels because both marks use
the same coefficient. -/
theorem hom_scalar : (hom L f₁ f₂).c = 1 := by
  rw [hom, Coeff.tensor_c, Coeff.dual_c, Coeff.pull_c, Coeff.pull_c, mul_inv_cancel]

/-- The maps on the actual marked Betti systems have the same
ordering, including for dyadic transport. -/
theorem hom_system {X : Panel 2 (LegendreFamily.line E).H (Fin 2)}
    (system : L.toArithmeticSystem = X.toArithmeticSystem) :
    (hom L f₁ f₂).toArithmeticSystem =
      (X.toArithmeticSystem.pull f₂).tensor (X.toArithmeticSystem.pull f₁).dual := by
  simp only [hom, Coeff.tensor_toArithmeticSystem, Coeff.dual_toArithmeticSystem,
    Coeff.pull_toArithmeticSystem, system]

end

variable {ι n : Type} [Fintype ι] [DecidableEq n] [Fintype n] {B : BoundaryPair E ι}

/-- The connection in the basis dw/w and the remaining ordinary
differentials, evaluated on a smooth plot. -/
def along (ω : Option ι → Matrix n n B.A) (g : Plot B.U) : Matrix n n ℂ :=
  ∑ i : Option ι, (g.hit (D ℚ B.U.A (B.open.X i)) /
    i.elim (B.U.eval (g.pt 0) (B.open.X none)) (fun _ => 1)) •
    (ω i).map (B.loc.pt (B.U.loc (g.pt 0)))

/-- Data still to be checked on a boundary chart. All equations
are in the coefficient's own frame. -/
structure Extension (R : Coeff B.U n) where
  J : Matrix n n B.A
  ω : Option ι → Matrix n n B.A
  pairing (x : B.U.Mark) : R.J.val.map (B.U.eval x) = J.map (B.loc.pt (B.U.loc x))
  smooth (g : Plot B.U) : R.omega.map g.hit = along (B := B) ω g
  nil (y : B.D.Pt) : IsNilpotent ((ω none).map (B.base.pt y))

namespace Extension

variable {R : Coeff B.U n} (d : Extension (B := B) R)

/-- Use the same integral local system, comparison, filtration and pairing. -/
def variation : PeriodVariation B n where
  toArithmeticSystem := R.toArithmeticSystem
  P := R.P
  Fd _ := FlagInterpolation.std R.grade
  w := R.w
  pairing := R.B
  J := d.J
  ω := d.ω

theorem flag (x : B.U.Mark) : d.variation.F x = R.flag x := rfl

theorem good (h : R.Good) : d.variation.Good where
  integral := h.integral
  bettiIntegral := h.bettiIntegral
  anti := h.anti
  sign := h.sign
  P_eq := h.P_eq
  pol := ⟨R.c, fun x => by
    have e := h.pol x
    rw [d.pairing] at e
    exact e⟩
  cont := h.cont
  fits g := by
    have e := h.hasDerivAt g
    rw [d.smooth] at e
    exact e
  nil := d.nil
  cover x := by
    refine ⟨1, R.grade, ?_, ?_⟩
    · intro y _
      rw [Matrix.map_one _ (map_zero y) (map_one y), FlagInterpolation.push_one]
      rfl
    · rw [Matrix.map_one _ (map_zero x) (map_one x)]
      exact isUnit_one
  griff g := h.horizontal (g := g.pt) (x := 0) ⟨g.cont, g.hol⟩

end Extension

/-- It suffices to extend the weight-zero Hom coefficient on the
chosen chart. The period and arithmetic identifications are literal. -/
theorem hom_variation (L : Coeff (LegendreFamily.line E).H (Fin 2))
    (f₁ f₂ : Pass B.U (LegendreFamily.line E).H) (h : L.Good)
    (d : Extension (B := B) (hom L f₁ f₂)) :
    let R := hom L f₁ f₂
    ∃ V : PeriodVariation B (Fin 2 × Fin 2),
      V.toArithmeticSystem = R.toArithmeticSystem ∧ V.P = R.P ∧
      V.pairing = R.B ∧ V.Fd = (fun _ => FlagInterpolation.std R.grade) ∧
      V.w = 0 ∧ V.Good :=
  ⟨d.variation, rfl, rfl, rfl, rfl, hom_weight .., d.good (hom_good L f₁ f₂ h)⟩

end
end SectionConjecture.LogBound.LegendreBlock
