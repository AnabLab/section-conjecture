import SectionConjecture.LogBound.LegendreBlock.CMChartTransportPaths
import SectionConjecture.LogBound.LegendreBlock.CMChartTransportShear
import SectionConjecture.LogBound.LegendreBlock.CMFibreChartPlays

/-!
# Scalar columns and their generating paths in the placed chart

Each lift of the centre receives a single mark at one. The continuous
paths are fixed on the working line before choosing a subdivision.
The itinerary used by the scalar visit has a square subfamily of
these very paths as columns. On the common chart its column lattice
has the same index at every depth, phase and nonnegative winding.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.BlockModel.ChosenCM.Charts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds SurfaceMetric
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open TorusCharts TorusCharts.Centre SAV AV Vertical Polynomial LegendreBlock Matrix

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
    {cm : M.HasCMHoles} {W : M.CMFibre cm} (D : S.Charts b r W ρ)

def atAux (x : B.Fibre) : (D.chart x).Auxiliary := (D.chart x).auxiliary.some

theorem atAux_point (x : B.Fibre) :
    let t := (D.atAux x).mark
    W.lines.base t = x ∧ W.lines.z t = 1 ∧ D.Reads x 1 t ∧
      (line M.hall.E).H.loc W.scalar.s =
        (line M.hall.E).H.loc (W.scalar.f.lift (W.placement.mark t)) := by
  intro t
  have hb : W.lines.base t = x := (D.atAux x).base
  have ht : W.lines.z t = 1 := (D.atAux x).coord.trans (W.aux x)
  exact ⟨hb, ht, D.reads_of_mark (Prod.ext hb ht), W.scalar.anchor t (D.atAux x).lands⟩

variable {I : Type} [Fintype I] [DecidableEq I] (β : MarkedBlock W.lines I) (hot : Bool)

/-- As in the ordinary (R4) convention, a path can be tested with
any name. The design records which name to use for the square minor. -/
def columns : (LineData.ofPunctured (B := B) P H.cusp).Paths σ w
    (fun _ : Fin (Fintype.card I) × (β.bell hot).Name => ()) where
  γ x j := (D.atAux x).column ((D.atAux x).design β hot) ((Fintype.equivFin I).symm j.1)
  cont x j := ((D.atAux x).working_column ((D.atAux x).design β hot)
    ((Fintype.equivFin I).symm j.1)).1.1
  source x j := by
    have h := ((D.atAux x).working_column ((D.atAux x).design β hot)
      ((Fintype.equivFin I).symm j.1)).1.2.1
    change _ = σ (x (0 : B.ring)) + w
    rw [map_zero, map_zero, zero_add]
    exact h.trans (congrArg Prod.snd (D.start_co x))
  finish x j := by
    have h := ((D.atAux x).working_column ((D.atAux x).design β hot)
      ((Fintype.equivFin I).symm j.1)).2.2
    change _ = σ (x P.aux)
    rw [H.aux, map_one, map_one]
    exact h.trans (W.aux x)
  mem x j u := by
    have h := ((D.atAux x).working_column ((D.atAux x).design β hot)
      ((Fintype.equivFin I).symm j.1)).1.2.2 u
    rw [show W.lines.base (D.start x) = x from congrArg Prod.fst (D.start_co x)] at h
    rw [← W.central H.cusp]
    exact h

theorem columns_apply (x : B.Fibre) (i : I) (j : (β.bell hot).Name) :
    (D.columns β hot).γ x (Fintype.equivFin I i, j) =
      (D.atAux x).column ((D.atAux x).design β hot) i := by
  change (D.atAux x).column ((D.atAux x).design β hot)
    ((Fintype.equivFin I).symm (Fintype.equivFin I i)) = _
  rw [Equiv.symm_apply_apply]

theorem columns_generate :
    LineData.Generates (LineData.noteTransport W.lines (β.bell hot) D.start)
      (D.columns β hot).γ := by
  intro x
  let d := (D.atAux x).design β hot
  let vec := fun j => LineData.noteTransport W.lines (β.bell hot) D.start x j
    ((D.columns β hot).γ x j)
  have sub : Set.range d.mat.col ⊆ Set.range vec := by
    rintro _ ⟨i, rfl⟩
    refine ⟨(Fintype.equivFin I i, d.name i), ?_⟩
    dsimp only [vec, LineData.noteTransport]
    rw [D.columns_apply, ((D.atAux x).working_column d i).2.1]
    exact d.sample i
  have dvd := AddSubgroup.index_dvd_of_le (AddSubgroup.closure_mono sub)
  rw [FibreChart.column_index d.mat d.det] at dvd
  exact ⟨ne_zero_of_dvd_ne_zero (Int.natAbs_ne_zero.mpr d.det) dvd⟩

namespace Winding

variable {D} {period : ℂ} (g : D.Winding period) (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0)

include g in
theorem columns_generate {v : ℂ} (hv : ‖Complex.exp v‖ < ρ) (a : ℕ) :
    LineData.Generates (LineData.noteTransport W.lines (β.bell hot)
      (fun x => (D.chart x).mark (v + a * period))) (D.samplePaths (D.columns β hot) hw hw₀ hv).γ :=
  g.generates (D.columns β hot) hw hw₀ hv β hot _ rfl id (D.columns_generate β hot) a

/-- Apply to any scalar power issued by `common_plays`. The auxiliary
mark and the working paths are independent of the approximation. The
itinerary can be used with `R.visits`, with its original determinant. -/
theorem scalar {e : ℕ} (R : W.scalar.FibreBlock e) (x : B.Fibre)
    {Z : Type} {f : Z → ℂ} (fd : DenseRange f) {δ : ℝ} (hδ : 0 < δ) :
    let u := D.atAux x
    let d := u.design R.block false
    ∃ c : ShearRoutes R.block.gen Z, c.Follows f d δ ∧ c.Sings f u.mark ∧
      c.mat = d.mat ∧ W.lines.base u.mark = x ∧ W.lines.z u.mark = 1 ∧
      ∀ (v : ℂ) (hv : ‖Complex.exp v‖ < ρ) (a : ℕ),
        let paths := D.samplePaths (D.columns R.block false) hw hw₀ hv
        let read := fun (v' : ℂ) (i : Fin (2*e+1)) =>
          let j := (Fintype.equivFin (Fin (2*e+1)) i, c.name i)
          LineData.noteTransport W.lines R.block.gen (fun x => (D.chart x).mark v')
            x j (paths.γ x j)
        read v = c.mat.col ∧
          (∀ i, read (v + a * period) i =
            (((D.chart x).sheet.mon R.block (g.op x)) ^ a).val *ᵥ c.mat.col i) ∧
          (AddSubgroup.closure (Set.range (read (v + a * period)))).index =
            c.mat.det.natAbs := by
  intro u d
  obtain ⟨c, hc, sings, mat⟩ := u.follows R.block false fd hδ
  refine ⟨c, hc, sings, mat, (D.atAux_point x).1, (D.atAux_point x).2.1, ?_⟩
  intro v hv a paths read
  have eq : read = fun (v' : ℂ) i => R.block.gen.note (c.name i)
      (liftEnd W.lines ((D.chart x).mark v') (FibreChart.prepend w v (u.column d i))) := by
    funext v' i
    change R.block.gen.note (c.name i) (liftEnd W.lines ((D.chart x).mark v')
      (FibreChart.prepend w v ((D.columns R.block false).γ x
        (Fintype.equivFin _ i, c.name i)))) = _
    rw [D.columns_apply]
  rw [eq]
  have got := u.samples R.block false hc hw hw₀ hv (g.op x ^ a) (g.shift x a v hv)
  simp only [map_pow] at got
  exact got

end Winding
end SectionConjecture.LogBound.TraceCharts.BlockModel.ChosenCM.Charts
end
