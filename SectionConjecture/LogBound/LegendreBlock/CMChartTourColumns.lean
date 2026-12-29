import SectionConjecture.LogBound.LegendreBlock.CMChartTour
import SectionConjecture.LogBound.LegendreBlock.CMChartFrameCommon
import SectionConjecture.LogBound.LegendreBlock.CMChartTransportScalar
import SectionConjecture.LogBound.SeedEstimates.BoundedRows

/-!
# The scalar tours belonging to the simultaneous markings

Trmark 163–220 and trcal 194–258. Keep the designs used on the
working chart. Their common interpolation has one determinant bound
and one entry bound over all the powers and centre lifts. The
matrices of these particular visits read the marked columns after
winding the logarithmic lift.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.BlockModel.ChosenCM.Charts.Markings

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds SurfaceMetric
open OAI.AlgebraicGeometry.ZilberPink Transport PeriodCalibration Grid Matrix
open Coefficients LegendreFamily
open TorusCharts TorusCharts.Centre SAV AV Vertical Polynomial LegendreBlock
open PlaneAnchor.PlaneChart.Cubic.IntegralCusp SeedEstimates
open SeedEstimates.ArchSlice.Wire SeedEstimates.ArchSlice.Wire.ReferenceFeet
open scoped Grid Alphabet

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} [TopologicalSpace B.Fibre]
    {A : Type} [Finite A] {y : A → B.ring} {P : PuncturedLineData B.ring}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H : Holes P y} {σ : k →+* ℂ}
    {cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z)}
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ} {ρ : ℝ}
    {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
    {m : ℕ} {ε : ℝ} {S : ChosenCM H σ cont a w}
    {b : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2)}
    {r : (S.paths.routes.diagram b).OnCover s z σ}
    {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
    {Q : PuncturedLineData T} {Y : A → T} {M : BlockModel r p q P Q Y}
    {cm : M.HasCMHoles} {W : M.CMFibre cm} {D : S.Charts b r W ρ}
    {J : Type} {d : J → ℕ} (F : D.Markings d)

/-- Read the designs on the very lifts selected by the common chart. -/
abbrev scalarDesign (j : J) (x : B.Fibre) :
    PathDesign (F.block j).block.gen (D.atAux x).mark :=
  (D.atAux x).design (F.block j).block false

/-- One interpolating tour through the marked designs at all lifts. -/
abbrev Tour (j : J) :=
  W.ScalarTour (F.block j).block (fun x => (D.atAux x).mark) (F.scalarDesign j)

/-- Use the same auxiliary mark and the same scalar block already
selected by the simultaneous markings. -/
theorem scalar_tour (j : J) (extra : M.KeepsStops)
    (hz : Algebra.adjoin k (Set.range z) = ⊤) : Nonempty (F.Tour j) :=
  W.scalar_tour (F.block j).block (fun x => (D.atAux x).mark) (F.scalarDesign j)
    ((F.tower j).T 1) extra hz (fun x => (D.atAux_point x).1)
    (fun x => (D.atAux_point x).2.1)

/-- A finite list of powers needs a single length, determinant
bound and reduction bound, chosen before all levels and prices. -/
theorem scalar_tours [Finite J] (extra : M.KeepsStops)
    (hz : Algebra.adjoin k (Set.range z) = ⊤) :
    ∃ (u : ∀ j, F.Tour j) (len det rows : ℕ), ∀ j,
      2 * (u j).tour.n + 1 ≤ len ∧
      (∀ x, (routes (F.scalarDesign j x) (u j).tour.m).mat.det.natAbs ≤ det) ∧
      ∀ R : Region, Reduces (fullBand (d j) R).n det rows := by
  let u : ∀ j, F.Tour j := fun j => (F.scalar_tour j extra hz).some
  choose cap hcap using fun j => (u j).bounded
  obtain ⟨len, hlen⟩ := (Set.finite_range (fun j => 2 * (u j).tour.n + 1)).bddAbove
  obtain ⟨det, hdet⟩ := (Set.finite_range cap).bddAbove
  obtain ⟨rows, hrows⟩ := common_bound (fun j => Fin (2 * d j + 1)) det bounded_rows
  refine ⟨u, len, det, rows, fun j => ⟨hlen (Set.mem_range_self j),
    fun x => (hcap j x).trans (hdet (Set.mem_range_self j)), ?_⟩⟩
  exact fun R => (hrows j).band (L := fullBand (d j) R) rfl

/-- Read the interpolated matrices at the common logarithmic marks,
without perturbing or selecting a second set of routes. -/
theorem tour_columns (j : J) (u : F.Tour j) (x : B.Fibre)
    {period : ℂ} (g : D.Winding period) (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0)
    (v : ℂ) (hv : ‖Complex.exp v‖ < ρ) (l : ℕ) :
    let c := routes (F.scalarDesign j x) u.tour.m
    let γ := fun i => FibreChart.prepend w v ((D.atAux x).column (F.scalarDesign j x) i)
    let read := fun (v' : ℂ) i => (F.block j).block.gen.note (c.name i)
      (liftEnd W.lines ((D.chart x).mark v') (γ i))
    c.Sings (u.values x) (D.atAux x).mark ∧ read v = c.mat.col ∧
      (∀ i, read (v + l * period) i =
        (((D.chart x).sheet.mon (F.block j).block (g.op x)) ^ l).val *ᵥ c.mat.col i) ∧
      (AddSubgroup.closure (Set.range (read (v + l * period)))).index = c.mat.det.natAbs := by
  intro c γ read
  let a₀ := F.scalarDesign j x
  have first : read v = c.mat.col := by
    funext i
    have hit : liftEnd W.lines ((D.chart x).mark v) (γ i) = a₀.tip i :=
      ((D.atAux x).reaches_column a₀ hw hw₀ hv i).endpoint
    dsimp only [read]
    rw [hit]
    exact a₀.sample i
  have move (i) : read (v + l * period) i =
      (((D.chart x).sheet.mon (F.block j).block (g.op x)) ^ l).val *ᵥ c.mat.col i := by
    obtain ⟨path, tip, aux⟩ := (D.atAux x).working_column a₀ i
    have hit := g.note x l v hv _ path aux (F.block j).block false (a₀.name i)
    rw [tip] at hit
    exact hit.trans (congrArg
      (fun y => (((D.chart x).sheet.mon (F.block j).block (g.op x)) ^ l).val *ᵥ y)
      (a₀.sample i))
  exact ⟨u.sings x, first, move,
    (FibreChart.index_eq _ move).trans (FibreChart.column_index c.mat c.det)⟩

end SectionConjecture.LogBound.TraceCharts.BlockModel.ChosenCM.Charts.Markings
end
