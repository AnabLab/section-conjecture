import SectionConjecture.LogBound.SeedBridge.RegisteredWindows
import SectionConjecture.LogBound.TorusSelection.StageCalibration

/-!
# Select the register on the actual compact sets

Trmark 153–220. Fix the marks over the common desk before constructing
the prefix register. The window named by each reference contains its
own origin together with the two path legs on the issued cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ}
  [Algebra K ℂ] {D : Desk Kd} {Nd : Ordinary.Generators (SeedBridge.initialDesk D)}
  {Bt : Ordinary.Tests Nd} {e : Setup l} {ε : ℝ}

open SeedBridge SeedEstimates.CircleSeed.GeometricTree.Ordinary PeriodFlags


variable {src : MarkedSource D (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}


open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres

variable {closed : src.Closed} {a : StageAt e} {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}


section
open FormalFlags FlagRealization Transport SeedCategory MarkedWires

variable (w : StageOrder (U := U) (K := K) σ ε Bt src closed a n)
    {ι : Type} [Finite ι] (refs : ι → PreparedTilt.Reference w.display.plan)
    (marks : Option ι → w.display.Ed.1.Mark)
    {k' : Type} [Field k'] [IsAlgClosed k'] [CharZero k'] [Algebra.IsAlgebraic ℚ k']
    {G' : AbVar k'} {n' : ℕ} {V : Vertical.Family G' n'} {O : OriginChart G'}
    {T : V.B k'} {τ : Type} {U' : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} {P : U'.Pullback sec}
    {C : Type} [CommRing C] [Algebra (Localization.Away U'.h) C]
    [Module.Finite (Localization.Away U'.h) C] [Algebra.Etale (Localization.Away U'.h) C]
    [Module.Free (Localization.Away P.d) (P.Cover C)]
    [Module.Finite (Localization.Away P.d) (P.Cover C)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover C)]
    {δ : w.display.Ed.1.A →+* C}
    (ready : ∀ i, PreparedTilt.RegisteredAt.{0,0,0} (P := P) (B := Bt) (Z := src.Z)
      (w.display.prepared.withOriginal refs i).prepared δ w.display.chart closed
      w.display.π w.display.onto w.x (marks i)
      (src.home.comp (Desk.arrow (show D ≤ w.display.Ed.1 from w.display.le))))
    (tests : Set w.display.Ed.1.A) (fin : tests.Finite) (q : ℕ) (room : ℝ)

/-- Select windows and band at once, after fixing the whole marked family. -/
def stageCalibration : StageCalibration w :=
  StageCalibration.ofWindows w refs
    (w.display.registered_windows refs marks ready tests fin).choose q room

local notation "cal" => stageCalibration w refs marks ready tests fin q room

/-- The table retains the same basis changes, jet identity and ranks for the run. -/
theorem stageCalibration_window (i : Option ι) :
    w.display.AtOrigin (P := P) (w.display.prepared.withOriginal refs i)
      (marks i) tests ((cal).win i) δ w.x closed :=
  (w.display.registered_windows refs marks ready tests fin).choose_spec i

set_option maxHeartbeats 400000 in
/-- The same index selects both its mark and the compact used in the band. -/
theorem stageCalibration_legs (i : Option ι) :
    let l := (w.display.prepared.withOriginal refs i).prepared.cols.cold.live
    ∃ (W : Set w.display.Ed.1.Mark) (m m' : l.root.n.α → ℤ),
      W.Nonempty ∧ IsCompact W ∧
      JetChart.LegsOn (P := P) w.display.chart l w.display.π w.display.onto δ m m' W ∧
      ((cal).win i).W = insert (marks i) W ∧ ∀ y ∈ ((cal).win i).W, w.display.Ed.1.eval y w.x ≠ 0 :=
  ((w.display.registered_windows refs marks ready tests fin).choose_spec i).1

/-- Every original or rebased marked origin lies in its priced window. -/
theorem stageCalibration_mark (i : Option ι) : marks i ∈ ((cal).win i).W := by
  obtain ⟨W, _, _, _, _, _, hW, _⟩ :=
    ((w.display.registered_windows refs marks ready tests fin).choose_spec i).1
  exact hW.symm ▸ Set.mem_insert _ _

end
end
end SectionConjecture.LogBound.TorusSelection.Coverage
