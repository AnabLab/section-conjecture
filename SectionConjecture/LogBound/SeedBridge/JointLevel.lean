import SectionConjecture.LogBound.PlaneAnchor.LevelPair
import SectionConjecture.LogBound.PlaneAnchor.LevelTests
import SectionConjecture.LogBound.PlaneAnchor.PointedCover
import SectionConjecture.LogBound.PlaneAnchor.CoverAnchor
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Existence
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InductionTheorem
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# The common level cover before detection

For #2721, trperiod 1129–1155. Use a single pointed finite étale pass
for the abelian panel and the curve. Keep the specified unit of the
curve in its original Betti and de Rham frames. Induce the curve
anchor after this change of base, allowing enlarged constants.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink Jacobi FlagGeneration.CurveDetection Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Transport MvPolynomial PlaneAnchor

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-- For `joint_detectors` take `V = A.F.P`. The unit is supplied on Y
before the cover. Its two matrices are retained on that very cover. -/
theorem joint_level {S : Hall} (V : Panel 2 S m) (Y : Panel 2 S n)
    (u : (Panel.tate 2 S 0).Map Y) (hu : u.Mono) :
    ∃ (J : Hall) (f : Pass J S), f.Pointed ∧ f.ψ.Etale ∧ f.ψ.Finite ∧
      Period.LevelFour (V.pull f).toArithmeticSystem ∧
      Period.LevelFour (Y.pull f).toArithmeticSystem ∧
      ∃ v : (Panel.tate 2 J 0).Map (Y.pull f),
        v.Mono ∧ v.β = u.β ∧ v.dR = u.dR.map f.ψ := by
  obtain ⟨J, f, point, fin, et, fourV, fourY⟩ :=
    PlaneAnchor.Transport.level_four_pair V.toArithmeticSystem Y.toArithmeticSystem
      (PlaneAnchor.Transport.finite_level_tests _) (PlaneAnchor.Transport.finite_level_tests _)
      (PlaneAnchor.Transport.pointed_cover S)
  refine ⟨J, f, point, et, fin, fourV, fourY, ?_⟩
  have h : (Panel.tate 2 S 0).pull f = Panel.tate 2 J 0 := by
    simp only [Panel.tate, Panel.pull_powers]
  rw [← h]
  exact ⟨u.pull f, (Panel.Map.pull_mono u f).2 hu, rfl, rfl⟩

/-- Rebuild the anchor on the simultaneous cover using the original
plane projection and its span on one fibre. The given Hodge grades
for the curve provide the common lower bound needed by induction. -/
theorem joint_level_anchor [Tangent.Current] {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] {ι τ r : Type} [Finite ι] [Finite τ]
    [DecidableEq r] [Fintype r] {S : AffineChart E} {z : ι → S.A}
    {B : MvPolynomial (Option τ) S.A}
    (V : Panel 2 S.H m) (Y : Panel 2 S.H n)
    (u : (Panel.tate 2 S.H 0).Map Y) (hu : u.Mono)
    (hi : Complex.I ∈ E) (d : n → ℤ)
    (F : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d))
    (P : PlaneChart S z B) (hz : Charted E z)
    (hB : IsUnit (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) B))
    {L : Coeff P.star.U.H r}
    (projection : AtProjection Y (PlaneChart.induction S z B hz P) L)
    (span : ∃ s, FibreSpan P.base L.toArithmeticSystem s) :
    ∃ (J : Hall) (f : Pass J S.H), f.Pointed ∧ f.ψ.Etale ∧ f.ψ.Finite ∧
      Period.LevelFour (V.pull f).toArithmeticSystem ∧
      Period.LevelFour (Y.pull f).toArithmeticSystem ∧
      ∃ v : (Panel.tate 2 J 0).Map (Y.pull f),
        v.Mono ∧ v.β = u.β ∧ v.dR = u.dR.map f.ψ ∧ Anchor (Y.pull f) := by
  obtain ⟨J, f, point, et, fin, fourV, fourY, v, hv, β, a⟩ := joint_level V Y u hu
  let := Coefficients.inducing
  let := Jacobi.inductionAvailable
  refine ⟨J, f, point, et, fin, fourV, fourY, v, hv, β, a,
    cover_anchor P hz hB projection span f fin et hi ?_⟩
  obtain ⟨l, hl⟩ := (Set.finite_range d).bddBelow
  refine ⟨l, fun s => ?_⟩
  rw [F, push, std_top.mpr (fun i => hl (Set.mem_range_self i)), Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (msurj_gl _)

end SectionConjecture.LogBound.SeedBridge
