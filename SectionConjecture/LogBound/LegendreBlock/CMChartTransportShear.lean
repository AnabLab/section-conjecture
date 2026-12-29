import SectionConjecture.LogBound.LegendreBlock.CMChartTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearRoutesProof
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Realizing the shear columns at an auxiliary mark on the chart

Trmark 163–220 and trcal 194–258. Choose the lift of the auxiliary
section once, before prescribing any of the scalar blocks. A generating
design there gives both a short itinerary and actual working paths,
by preceding each generating path with the same stem. The matrix on
the itinerary reads the transported vectors on every logarithmic
sample. Even after a deck translate, its absolute determinant is the
exact index of the lattice of these vectors.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.FibreChart

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds SurfaceMetric
open TorusCharts.Centre Matrix
open scoped UpperHalfPlane

variable {I : Type} [Fintype I] [DecidableEq I]

theorem column_index (M : Matrix I I ℤ) (h : M.det ≠ 0) :
    (AddSubgroup.closure (Set.range M.col)).index = M.det.natAbs := by
  let N := Submodule.span ℤ (Set.range M.col)
  let b : Module.Basis I ℤ N := Module.Basis.span (linearIndependent_cols_of_det_ne_zero h)
  have eq : N.subtype ∘ b = M.col :=
    funext fun i => Module.Basis.coe_span_apply (linearIndependent_cols_of_det_ne_zero h) i
  have det := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ I) N b
  change ((Pi.basisFun ℤ I).det (N.subtype ∘ b)).natAbs = _ at det
  rw [eq, Pi.basisFun_det_apply, show Matrix.of M.col = Mᵀ from rfl, det_transpose] at det
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact det.symm

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {t : T} {ρ : ℝ} {w : ℂ} {y : P.Y} (D : FibreChart P t ρ w y)

/-- The same auxiliary mark is available to all powers and both
orientations. The stem runs from the original working mark. -/
structure Auxiliary where
  u : ℍ
  point : (D.sheet.p u).val = P.aux t
  stem : Path D.sheet.start u

theorem auxiliary : Nonempty D.Auxiliary := by
  have onto : Function.Surjective D.sheet.p := D.sheet.fleet.surj
  obtain ⟨u, h⟩ := onto ⟨_, P.aux_mem_U t⟩
  exact ⟨⟨u, congrArg Subtype.val h, PathConnectedSpace.somePath _ _⟩⟩

namespace Auxiliary

variable {D} (A : D.Auxiliary)

def mark : P.Y := D.sheet.loft.mark A.u

theorem base : P.base A.mark = t := D.sheet.loft.base A.u

theorem coord : P.z A.mark = P.aux t := (D.sheet.loft.coord A.u).trans A.point

theorem lands : A.mark ∈ P.landing := by
  change P.z A.mark = P.aux (P.base A.mark)
  rw [A.base, A.coord]

def design (β : MarkedBlock P I) (hot : Bool) : PathDesign (β.bell hot) A.mark := by
  have span : (β.bell hot).Spans := by
    cases hot
    · exact β.spans
    · exact β.spans_dual
  exact (ShearRoutes.exists_design (span A.mark A.lands)).some

section Paths

variable {B : Bell P I} (d : PathDesign B A.mark)

def path (i : I) : Path D.sheet.atMark (d.tip i) :=
  (A.stem.map D.sheet.loft.continuous).trans (d.path i)

theorem inside (i : I) (j : unitInterval) :
    P.base (A.path d i j) = P.base D.sheet.atMark := by
  rw [show P.base D.sheet.atMark = t from D.sheet.loft.base _]
  refine (congrArg P.base
    (Path.trans_apply (A.stem.map D.sheet.loft.continuous) (d.path i) j)).trans ?_
  split_ifs
  · exact D.sheet.loft.base _
  · exact (d.inside i _).trans A.base

def column (i : I) (j : unitInterval) : ℂ := P.z (A.path d i j)

theorem working_column (i : I) :
    Liftable P y (A.column d i) ∧ liftEnd P y (A.column d i) = d.tip i ∧
      A.column d i 1 = P.aux t := by
  have h : Liftable P D.sheet.atMark (A.column d i) := by
    refine ⟨P.continuous_z.comp (A.path d i).continuous, ?_, fun j => ?_⟩
    · rw [column, Path.source]
    · rw [← A.inside d i j]
      exact P.mem (A.path d i j)
  have endpt : liftEnd P D.sheet.atMark (A.column d i) = d.tip i :=
    liftEnd_eq P (A.path d i) (A.inside d i)
  rw [D.atStart] at h endpt
  refine ⟨h, endpt, ?_⟩
  have tip := D.working h
  rw [endpt] at tip
  rw [tip.finish, show P.z (d.tip i) = P.aux (P.base (d.tip i)) from d.lands i, tip.endpoint_base]

theorem reaches_column (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) {z : ℂ}
    (hz : ‖Complex.exp z‖ < ρ) (i : I) :
    Reaches D.sheet (D.lift z) (prepend w z (A.column d i)) (d.tip i) := by
  obtain ⟨h, fin, -⟩ := A.working_column d i
  rw [← fin]
  exact D.reaches hw hw₀ hz h

end Paths

variable {Z : Type} {f : Z → ℂ} {ε : ℝ}
    (β : MarkedBlock P I) (hot : Bool)

/-- The design fixes the names, determinant and continuous paths
before the mesh or the alphabet of arithmetic vertices is chosen. -/
theorem follows (fd : DenseRange f) (he : 0 < ε) :
    ∃ c : ShearRoutes (β.bell hot) Z, c.Follows f (A.design β hot) ε ∧
      c.Sings f A.mark ∧ c.mat = (A.design β hot).mat := by
  obtain ⟨c, hc⟩ := ShearRoutes.exists_follows fd (A.design β hot) he
  exact ⟨c, hc, hc.sings, hc.2.1⟩

/-- Read the columns of the actual short itinerary from the
logarithmic sample. A translated lift uses the monodromy computed
at the working point, for the generator or its dual. -/
theorem samples {d : PathDesign (β.bell hot) A.mark}
    {c : ShearRoutes (β.bell hot) Z} (hc : c.Follows f d ε)
    (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) {z : ℂ} (hz : ‖Complex.exp z‖ < ρ)
    (g : SurfaceMetric.deck D.sheet.p) {z' : ℂ} (shift : D.lift z' = g.val (D.lift z)) :
    let read := fun (v : ℂ) (i : I) => (β.bell hot).note (c.name i)
      (liftEnd P (D.mark v) (prepend w z (A.column d i)))
    read z = c.mat.col ∧
      (∀ i, read z' i = (Lines.orient hot (D.sheet.mon β g)).val *ᵥ c.mat.col i) ∧
      (AddSubgroup.closure (Set.range (read z'))).index = c.mat.det.natAbs := by
  intro read
  have sample (i) : (β.bell hot).note (c.name i) (d.tip i) = c.mat.col i := by
    rw [hc.2.1, hc.2.2.1, d.sample]
  have first : read z = c.mat.col := by
    funext i
    have tip : liftEnd P (D.mark z) (prepend w z (A.column d i)) = d.tip i :=
      (A.reaches_column d hw hw₀ hz i).endpoint
    dsimp only [read]
    rw [tip, sample]
  have move (i) : read z' i = (Lines.orient hot (D.sheet.mon β g)).val *ᵥ c.mat.col i := by
    have he : D.mark z' = D.sheet.loft.mark (g.val (D.lift z)) :=
      congrArg D.sheet.loft.mark shift
    dsimp only [read]
    rw [he, ← sample i]
    exact (A.reaches_column d hw hw₀ hz i).note (d.lands i) g β hot (c.name i)
  exact ⟨first, move, (index_eq _ move).trans (column_index c.mat c.det)⟩

end Auxiliary
end SectionConjecture.LogBound.LegendreBlock.FibreChart
end
