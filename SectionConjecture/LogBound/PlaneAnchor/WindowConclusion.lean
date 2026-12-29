import SectionConjecture.LogBound.PlaneAnchor.PencilSheetWindow

/-!
# Read one logarithmic window in the chosen coordinates

The initial integral basis fixes the change of marking. The affine
representatives on the other sheets can then vary. For trperiod,
Lemma `lem:gen`, C2.12–15.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open AlgebraicGeometry Matrix Filter PlaneTest Smoothing
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open scoped Topology

variable {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]
    {ι τ : Type} {J : AffineChart k} {z : ι → J.A}
    {f : MvPolynomial (Option τ) J.A} (P : PlaneChart J z f)
    {E B S G : Type} [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {Z : MarkedPlane P.star.U.H (E ⊕ B ⊕ E)} {join : E → Prop} [DecidablePred join]
    {p : S} {g : G}
    {A : CycleBlocks B join (p, g, (0 : ℂ)) (fun t : S × G × ℂ => t.2.2) (p, (0 : G), (0 : ℂ))}
    {mark : S × G × ℂ → ℂ → P.star.U.H.Mark}
    (W : Z.SheetWindow A mark) (a : Z.LoopCoordinates)

/-- Small task for trperiod.tex 1145–1151, #2721 C2.12–15.
Apply `MarkedPlane.window_rows` to `a.plane Z`. Use the
three tests of W on the *initial* loops, and `W.read` and `W.inc` on
the affine representatives of a. No equality of loop paths is needed. -/
theorem window_readings :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ v, Puiseux.q v = y.2.2 →
      ∀ h : (y, v) ∈ W.W,
        Nonempty ((a.plane Z).AffineSheet W.R W.comp W.curve W.line
          W.Z W.L W.loops ⟨(y, v), h⟩ (mark y v)) := by
  exact (a.plane Z).window_rows W.R W.comp W.curve W.line W.Z W.L W.loops
    W.h W.hc W.hr W.hl mark W.placements (W.read a) (W.inc a)

/-- Medium task for trperiod.tex 1145–1151, #2721 C2.12–15.
In `MarkedPlane.uniform_sheets` use `W.dual` after replacing
the basis by `a.m`. The route and the full positive turn are those of W
at the two specified logarithmic lifts. Rewrite the blocks by `W.same`. -/
theorem window_on_sheets (ha : a.m = W.basis)
    (readings : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ v, Puiseux.q v = y.2.2 →
      ∀ h : (y, v) ∈ W.W,
        Nonempty ((a.plane Z).AffineSheet W.R W.comp W.curve W.line
          W.Z W.L W.loops ⟨(y, v), h⟩ (mark y v))) :
    P.OnSheets Z a (logRows B (Necks.Loops.incidence join)) A.row mark := by
  have dual := W.dual
  rw [← ha] at dual
  rw [← W.same]
  exact (a.plane Z).uniform_sheets W.R W.comp W.curve W.line W.Z W.L W.loops
    W.base W.phase W.relation dual mark W.route readings W.turns

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
