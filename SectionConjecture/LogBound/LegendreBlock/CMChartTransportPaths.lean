import SectionConjecture.LogBound.LegendreBlock.CMChartTransport
import SectionConjecture.LogBound.LegendreBlock.CMFibreChartRead

/-!
# Generating paths at every sample of the common chart

Trmark 163–220. Make the common prefix into paths on the actual
punctured lines. It preserves the ordinary interpolated endpoints and
works for additional scalar generators. No choice of level, root order
or block enters the choice of deck elements.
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
    {J : Type} {label : J → Unit}
    (d : (LineData.ofPunctured (B := B) P H.cusp).Paths σ w label)

theorem working_path (x : B.Fibre) (j : J) :
    Liftable W.lines (D.start x) (d.γ x j) ∧ d.γ x j 1 = W.lines.aux x := by
  refine ⟨⟨d.cont x j, ?_, ?_⟩, ?_⟩
  · rw [d.source]
    change σ (x (0 : B.ring)) + w = _
    rw [map_zero, map_zero, zero_add]
    exact (congrArg Prod.snd (D.start_co x)).symm
  · intro u
    rw [show W.lines.base (D.start x) = x from congrArg Prod.fst (D.start_co x)]
    apply W.lines.mem_U.mp
    have h := d.mem x j u
    rw [← W.central H.cusp] at h
    exact h
  · rw [d.finish, W.aux]
    change σ (x P.aux) = 1
    rw [H.aux, map_one, map_one]

variable (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) {v : ℂ} (hv : ‖Complex.exp v‖ < ρ)

/-- The same projected paths can be lifted from all translates.
The first half is the common prefix, the second is the prescribed
path with its original parametrization rescaled by two. -/
def samplePaths :
    (LineData.ofPunctured (B := B) P H.cusp).Paths σ (Complex.exp v) label where
  γ x j := FibreChart.prepend w v (d.γ x j)
  cont x j := ((D.chart x).reaches hw hw₀ hv (D.working_path d x j).1).liftable.1
  source x j := by
    have h := ((D.chart x).reaches hw hw₀ hv (D.working_path d x j).1).liftable.2.1
    change _ = σ (x (0 : B.ring)) + Complex.exp v
    rw [map_zero, map_zero, zero_add]
    exact h.trans ((D.chart x).z_eq hv)
  finish x j := by
    have h := (D.working_path d x j).1
    exact ((D.chart x).reaches hw hw₀ hv h).finish.trans
      (((D.chart x).working h).finish.symm.trans (d.finish x j))
  mem x j u := by
    have h := ((D.chart x).reaches hw hw₀ hv (D.working_path d x j).1).liftable.2.2 u
    rw [(D.chart x).sheet.loft.base] at h
    rw [← W.central H.cusp]
    exact h

theorem sample_end (x : B.Fibre) (j : J) :
    let t := liftEnd W.lines ((D.chart x).mark v) ((D.samplePaths d hw hw₀ hv).γ x j)
    t = liftEnd W.lines (D.start x) (d.γ x j) ∧ D.Reads x 1 t ∧
      (line M.hall.E).H.loc W.scalar.s =
        (line M.hall.E).H.loc (W.scalar.f.lift (W.placement.mark t)) := by
  intro t
  obtain ⟨h, fin⟩ := D.working_path d x j
  have endpt : t = liftEnd W.lines (D.start x) (d.γ x j) :=
    ((D.chart x).reaches hw hw₀ hv h).endpoint
  have tip := (D.chart x).working h
  have hb : W.lines.base t = x := by rw [endpt, tip.endpoint_base]
  have ht : W.lines.z t = 1 := by rw [endpt, ← tip.finish, fin, W.aux]
  refine ⟨endpt, D.reads_of_mark (Prod.ext hb ht), W.scalar.anchor t ?_⟩
  change W.lines.z t = W.lines.aux _
  rw [ht, W.aux]

theorem sample_interpolated (x : B.Fibre) (j : A × Bool × CMNames) :
    liftEnd W.lines ((D.chart x).mark v)
        ((D.samplePaths (S.paths.interpolated b r) hw hw₀ hv).γ x j) =
      liftEnd W.lines ((D.chart x).mark v) ((D.samplePaths S.paths hw hw₀ hv).γ x j) := by
  rw [(D.sample_end (S.paths.interpolated b r) hw hw₀ hv x j).1,
    (D.sample_end S.paths hw hw₀ hv x j).1]
  exact (D.ends x j).1

/-- The projection of the deck operator and its effect on every
auxiliary vector. The operator is selected before any blocks. -/
structure Winding (period : ℂ) where
  op : ∀ x, SurfaceMetric.deck (D.chart x).sheet.p
  shift : ∀ x (a : ℕ) v, ‖Complex.exp v‖ < ρ →
    (D.chart x).lift (v + a * period) = (op x ^ a).val ((D.chart x).lift v)
  note : ∀ x (a : ℕ) v, ‖Complex.exp v‖ < ρ →
    ∀ γ, Liftable W.lines (D.start x) γ → γ 1 = W.lines.aux x →
    ∀ {I : Type} [Fintype I] [DecidableEq I] (β : MarkedBlock W.lines I)
      (hot : Bool) (j : (β.bell hot).Name),
      (β.bell hot).note j (liftEnd W.lines ((D.chart x).mark (v + a * period))
        (FibreChart.prepend w v γ)) =
      (LegendreBlock.Lines.orient hot (((D.chart x).sheet.mon β (op x)) ^ a)).val *ᵥ
        (β.bell hot).note j (liftEnd W.lines (D.start x) γ)

include hw hw₀ in
theorem winding {period : ℂ} (hp : Complex.exp period = 1) :
    Nonempty (D.Winding period) := by
  choose op hop using fun x => (D.chart x).transport hw hw₀ hp
  refine ⟨⟨op, fun x a v hv => (hop x a v hv).1, ?_⟩⟩
  intro x a v hv γ h fin I _ _ β hot j
  exact ((hop x a v hv).2 γ h fin).2 β hot j

namespace Winding

variable {D} {period : ℂ} (g : D.Winding period)
    {I : Type} [Fintype I] [DecidableEq I]

include g in
/-- The index at a translated sample equals the index at the working
mark. The selector lets a single family of paths serve many blocks. -/
theorem indices (β : MarkedBlock W.lines I) (hot : Bool) (gen : Bell W.lines I)
    (eq : gen = β.bell hot) (select : Fin (Fintype.card I) × gen.Name → J)
    (a : ℕ) (x : B.Fibre) :
    let tr := LineData.noteTransport W.lines gen
    (AddSubgroup.closure (Set.range fun j =>
      tr (fun x => (D.chart x).mark (v + a * period)) x j
        ((D.samplePaths d hw hw₀ hv).γ x (select j)))).index =
      (AddSubgroup.closure (Set.range fun j =>
        tr D.start x j (d.γ x (select j)))).index := by
  subst gen
  intro tr
  refine FibreChart.index_eq
    (LegendreBlock.Lines.orient hot (((D.chart x).sheet.mon β (g.op x)) ^ a)) ?_
  intro j
  obtain ⟨h, fin⟩ := D.working_path d x (select j)
  exact g.note x a v hv _ h fin β hot j.2

include g in
theorem generates (β : MarkedBlock W.lines I) (hot : Bool) (gen : Bell W.lines I)
    (eq : gen = β.bell hot) (select : Fin (Fintype.card I) × gen.Name → J)
    (gen₀ : LineData.Generates (LineData.noteTransport W.lines gen D.start)
      (fun x j => d.γ x (select j))) (a : ℕ) :
    LineData.Generates (LineData.noteTransport W.lines gen
      (fun x => (D.chart x).mark (v + a * period)))
      (fun x j => (D.samplePaths d hw hw₀ hv).γ x (select j)) := by
  intro x
  rw [AddSubgroup.finiteIndex_iff, g.indices d hw hw₀ hv β hot gen eq select a x]
  exact (gen₀ x).index_ne_zero

include g in
/-- Choose the additional generating paths just once at the working
marks. Every sample and winding works for the chosen family. -/
theorem additional (β : MarkedBlock W.lines I) (hot : Bool) :
    let gen := β.bell hot
    ∃ d : (LineData.ofPunctured (B := B) P H.cusp).Paths σ w
        (fun _ : Fin (Fintype.card I) × gen.Name => ()),
      LineData.Generates (LineData.noteTransport W.lines gen D.start) d.γ ∧
      ∀ (v : ℂ) (hv : ‖Complex.exp v‖ < ρ) (a : ℕ),
        LineData.Generates (LineData.noteTransport W.lines gen
          (fun x => (D.chart x).mark (v + a * period))) (D.samplePaths d hw hw₀ hv).γ := by
  intro gen
  obtain ⟨d, hd⟩ := D.additional β hot
  exact ⟨d, hd, fun _ hv a => g.generates d hw hw₀ hv β hot gen rfl id hd a⟩

include g in
theorem ordinary (i : A) (hot : Bool) (a : ℕ) :
    let tr := LineData.noteTransport W.lines ((D.l i).bell W.aux hot)
      (fun x => (D.chart x).mark (v + a * period))
    LineData.Generates tr
        (fun x j => (D.samplePaths S.paths hw hw₀ hv).γ x (i, hot, j)) ∧
      LineData.Generates tr (fun x j =>
        (D.samplePaths (S.paths.interpolated b r) hw hw₀ hv).γ x (i, hot, j)) := by
  intro tr
  let β := (D.l i).marked W.aux
  have eq : (D.l i).bell W.aux hot = β.bell hot := by cases hot <;> rfl
  exact ⟨g.generates S.paths hw hw₀ hv β hot _ eq (fun j => (i, hot, j))
    (D.generates i hot).1 a,
    g.generates (S.paths.interpolated b r) hw hw₀ hv β hot _ eq (fun j => (i, hot, j))
      (D.generates i hot).2 a⟩

end Winding
end SectionConjecture.LogBound.TraceCharts.BlockModel.ChosenCM.Charts
end
