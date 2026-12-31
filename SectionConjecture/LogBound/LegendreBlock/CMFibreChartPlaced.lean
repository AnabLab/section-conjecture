import SectionConjecture.LogBound.LegendreBlock.CMFibreChart
import SectionConjecture.LogBound.LegendreBlock.CMRouteSpread

/-!
# The common chart through the generating paths

Trmark 163–220. Choose the radius using the punctures of the
original spread, before any interpolation, descent or level.
After descent the same radius works for the common marked line.
Its chart starts at the very marks from which the ordinary paths
generate, and it accepts further generators at those marks.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.BlockModel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open TorusCharts TorusCharts.Centre SAV AV Vertical Polynomial LegendreBlock
open Filter Topology

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
    {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} [TopologicalSpace B.Fibre]
    {A : Type} [Finite A] {y : A → B.ring} {P : PuncturedLineData B.ring}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H : Holes P y} {σ : k →+* ℂ}
    {cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z)}
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ} {ρ : ℝ}

/-- Clearance of all central punctures apart from the prescribed cusp. -/
def CMRoom (B : Centre U N K L) (P : PuncturedLineData B.ring) (σ : k →+* ℂ)
    (ρ : ℝ) : Prop :=
  ∀ (x : B.Fibre) (u : ℂ), ‖u‖ < ρ → u ≠ 0 → ∀ j : ↥P.holes, u ≠ σ (x j)

theorem cm_room (H : Holes P y) (σ : k →+* ℂ)
    (cont : ∀ z : B.ring, Continuous fun x : B.Fibre => σ (x z)) :
    ∃ ρ > 0, CMRoom B P σ ρ := by
  letI : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  let d := H.common (⊥ : IntermediateField ℚ ℂ)
  let F := fun x : B.Fibre => σ.comp x.toRingHom
  obtain ⟨ρ, hρ, room⟩ := d.centered F cont Set.univ (Set.finite_univ.isCompact)
  exact ⟨ρ, hρ, fun x u hu hn => (d.mem F cont x u).mp
    (room x (Set.mem_univ _) u hu (fun _ => hn))⟩

variable [CharZero k] [IsAlgClosed k] {O : OriginChart G} {s : V.family.Normalized O}
    {ι : Type} {z : ι → O.R} {m : ℕ} {ε : ℝ}

namespace ChosenCM

variable (S : ChosenCM H σ cont a w)
    (b : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2))
    (r : (S.paths.routes.diagram b).OnCover s z σ)
    {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
    {Q : PuncturedLineData T} {Y : A → T} {M : BlockModel r p q P Q Y}
    {cm : M.HasCMHoles} (W : M.CMFibre cm)

/-- Record the witnesses of the simultaneous placement. This keeps
the same frame tower, both generating path families and their starts
available when the order of the scalar root is chosen. -/
structure Charts (ρ : ℝ) where
  le : E ≤ M.hall.E
  f : A → Pass M.cage.W (LegendreBlock.chart (2 : E)⁻¹).U
  frames : ∀ i, BlockFrames M.cage a (f i)
  l : A → LegendreBlock.Lines W.lines a
  start : B.Fibre → W.lines.Y
  agree : ∀ i, (f i).toHom = (M.holes.common E).toChart (H := M.hall) le i ∧
    (∀ t, (l i).mark t = (f i).lift (W.placement.mark t)) ∧
    (∀ x, (l i).y x = σ (x (y i)))
  start_co : ∀ x, W.lines.co (start x) = (x, w)
  ends : ∀ x j, let t := liftEnd W.lines (start x) ((S.paths.interpolated b r).γ x j)
    t = liftEnd W.lines (start x) (S.paths.γ x j) ∧ t ∈ W.lines.landing ∧
    (line M.hall.E).H.loc W.scalar.s =
      (line M.hall.E).H.loc (W.scalar.f.lift (W.placement.mark t))
  generates : ∀ i hot, let tr := LineData.noteTransport W.lines ((l i).bell W.aux hot) start
    LineData.Generates tr (fun x j => S.paths.γ x (i, hot, j)) ∧
    LineData.Generates tr (fun x j => (S.paths.interpolated b r).γ x (i, hot, j))
  punctured : W.lines.Punctured
  chart : ∀ x, FibreChart W.lines x ρ w (start x)

variable {S b r W}

theorem Placed.charts (h : S.Placed b r W) (room : CMRoom B P σ ρ)
    (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) : Nonempty (S.Charts b r W ρ) := by
  obtain ⟨le, f, frames, l, start, agree, start_co, ends, gen⟩ := h
  let d := H.common E
  let F := fun x : B.Fibre => σ.comp x.toRingHom
  have same (x : B.Fibre) (u : ℂ) : u ∈ W.lines.U x ↔ u ∈ (d.lines F cont).U x := by
    change u ∈ (W.lines.U x : Set ℂ) ↔ _
    rw [W.central H.cusp]
    exact (d.mem F cont x u).symm
  have punctured : W.lines.Punctured := by
    obtain ⟨D, finite, many, g, cg, inj, mem⟩ := d.punctured F cont
    exact ⟨D, finite, many, g, cg, inj, fun x u => (same x u).trans (mem x u)⟩
  refine ⟨⟨le, f, frames, l, start, agree, start_co, ends, gen, punctured, fun x => ?_⟩⟩
  exact (FibreChart.exists_of_start punctured (fun u hu hn =>
    (same x u).mpr ((d.mem F cont x u).mpr (room x u hu hn))) hw hw₀ (start_co x)).some

namespace Charts

variable (D : S.Charts b r W ρ)

include D in
theorem placed : S.Placed b r W :=
  ⟨D.le, D.f, D.frames, D.l, D.start, D.agree, D.start_co, D.ends, D.generates⟩

/-- The scalar block and its dual can both start at the original
working marks. This assertion supplies paths on the fixed line,
without changing any of the ordinary interpolated paths. -/
theorem additional {I : Type} [Fintype I] [DecidableEq I]
    (V₀ : MarkedBlock W.lines I) (hot : Bool) :
    let gen := V₀.bell hot
    ∃ paths : (LineData.ofPunctured (B := B) P H.cusp).Paths σ w
      (fun _ : Fin (Fintype.card I) × gen.Name => ()),
      LineData.Generates (LineData.noteTransport W.lines gen D.start) paths.γ := by
  intro gen
  have span : gen.Spans := by
    cases hot
    · exact V₀.spans
    · exact V₀.spans_dual
  refine LineData.exists_generates (c := w) (y₀ := D.start) () (W.central H.cusp) ?_ span ?_
  · intro x
    change W.lines.aux x = σ (x P.aux)
    rw [W.aux, H.aux, map_one, map_one]
  · intro x
    change W.lines.co (D.start x) = (x, σ (x (0 : B.ring)) + w)
    rw [D.start_co, map_zero, map_zero, zero_add]

end Charts

variable (S b r)

/-- Keep the two specializations of every moving coordinate and
the fields of constants alongside the marked analytic chart. -/
def Charted (ρ : ℝ) (F₀ : IntermediateField ℚ k) (Z : A → B.ring[X]) : Prop :=
  let Y₀ := fun i => Polynomial.C (y i) + X * Z i
  ∃ (T' : Type) (_ : CommRing T') (j : B.ring[X] →+* T') (q' : T' →+* B.ring)
    (Q' : PuncturedLineData T') (M' : BlockModel r j q' P Q' (j ∘ Y₀))
    (_ : IsDomain T') (cm' : M'.HasCMHoles) (W' : M'.CMFibre cm'),
    j.Etale ∧ q'.comp j = evalRingHom 0 ∧
    (∀ i, M'.M.D.incl (M'.y i) = j (Y₀ i)) ∧ (∀ i, M'.M.D.toSpread (M'.y i) = y i) ∧
    F₀ ≤ M'.M.A.F ∧ F₀.map σ.toRatAlgHom ≤ M'.hall.E ∧ Nonempty (S.Charts b r W' ρ)

variable {S b r}

theorem Descended.charted {F₀ : IntermediateField ℚ k} {Z : A → B.ring[X]}
    (h : S.Descended b r F₀ Z) (room : CMRoom B P σ ρ)
    (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) : S.Charted b r ρ F₀ Z := by
  obtain ⟨T', _, j, q', Q', M', dom, cm', W', hj, hq, incl, centre, f, emb, placed⟩ := h
  exact ⟨T', inferInstance, j, q', Q', M', dom, cm', W', hj, hq, incl, centre, f, emb,
    placed.charts room hw hw₀⟩

end ChosenCM

/-- Apply directly to the last conclusion of `Setup.cm_routed_spread`.
One radius works even if the mesh, displacements, coefficient field
and prescribed passes all change. -/
theorem RoutedCM.charted {i : Fin (n + (model G).dim)}
    (h : RoutedCM (B := B) H s z i) (σ : k →+* ℂ)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (a : LegendreBlock.Pair (2 : E)⁻¹) :
    ∃ (cont : ∀ t : B.ring, Continuous (fun x : B.Fibre => σ (x t))) (ρ : ℝ),
      0 < ρ ∧ CMRoom B P σ ρ ∧
      ∀ᶠ (w : ℝ) in 𝓝[>] (0 : ℝ), 0 < w ∧ w < ρ ∧
        ∃ S : ChosenCM H σ cont a (w : ℂ), ∀ ε : ℝ, 0 < ε →
          ∃ (m : ℕ) (boxes : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2))
            (r : (S.paths.routes.diagram boxes).OnCover s z σ),
            (∀ t : Option Unit, r.w (.inl t) = t.elim 0 (fun _ => 1)) ∧
            IsUnit ((r.P.values.coord i).val - 1) ∧ r.P.values.atOrigin i ≠ 1 ∧
            (∃ δ > 0, S.paths.routes.Follows boxes r δ) ∧
            ∀ (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
              (Z : A → Polynomial B.ring), S.Charted boxes r ρ F₀ Z := by
  obtain ⟨cont, event⟩ := h σ E a
  obtain ⟨ρ, hρ, room⟩ := cm_room H σ cont
  refine ⟨cont, ρ, hρ, room, ?_⟩
  have small : ∀ᶠ (w : ℝ) in 𝓝[>] (0 : ℝ), w < ρ :=
    (gt_mem_nhds hρ : ∀ᶠ (w : ℝ) in 𝓝 0, w < ρ).filter_mono nhdsWithin_le_nhds
  filter_upwards [event, self_mem_nhdsWithin, small] with w h hw hw'
  change 0 < w at hw
  obtain ⟨S, chooseMesh⟩ := h
  refine ⟨hw, hw', S, fun ε he => ?_⟩
  obtain ⟨m, boxes, r, fixed, unit, apart, follows, descend⟩ := chooseMesh ε he
  refine ⟨m, boxes, r, fixed, unit, apart, follows, ?_⟩
  intro F₀ _ Z
  exact (descend F₀ Z).charted room (by rwa [Complex.norm_real, Real.norm_of_nonneg hw.le])
    (Complex.ofReal_ne_zero.mpr hw.ne')

end SectionConjecture.LogBound.TraceCharts.BlockModel
end
