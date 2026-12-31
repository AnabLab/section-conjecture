import SectionConjecture.LogBound.LegendreBlock.CMChartRequest
import SectionConjecture.LogBound.LegendreBlock.CMFibreChartPlaced

/-!
# Route the ordinary paths and retain the scalar interpolation request

Apply to the witnesses returned by `Setup.cm_routed_spread`. The
original choice of centre, working point, paths, mesh and ordinary
vertices is kept. At descent choose the model carrying the scalar
request, before selecting the common charts and scalar powers.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.BlockModel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open TorusCharts TorusCharts.Centre SAV AV Vertical Polynomial LegendreBlock
open Filter Topology

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} [TopologicalSpace B.Fibre]
    {O : OriginChart G} {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {σ : k →+* ℂ}

namespace ChosenCM

variable {A : Type} [Finite A] {y : A → B.ring} {P : PuncturedLineData B.ring}
    {H : Holes P y} {cont : ∀ t : B.ring, Continuous fun x : B.Fibre => σ (x t)}
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ} {m : ℕ} {ε : ℝ}
    (S : ChosenCM H σ cont a w)
    (b : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2))
    (r : (S.paths.routes.diagram b).OnCover s z σ)

/-- The inclusion and the logarithmic charts refer to a single
installed fibre, with both readings of each ordinary coordinate. -/
def TourCharted (ρ : ℝ) (F₀ : IntermediateField ℚ k) (Z : A → B.ring[X]) : Prop :=
  let Y := fun i => Polynomial.C (y i) + X * Z i
  ∃ (T : Type) (_ : CommRing T) (j : B.ring[X] →+* T) (q : T →+* B.ring)
    (Q : PuncturedLineData T) (M : BlockModel r j q P Q (j ∘ Y))
    (_ : IsDomain T) (cm : M.HasCMHoles) (W : M.CMFibre cm),
    j.Etale ∧ q.comp j = evalRingHom 0 ∧
    (∀ i, M.M.D.incl (M.y i) = j (Y i)) ∧ (∀ i, M.M.D.toSpread (M.y i) = y i) ∧
    F₀ ≤ M.M.A.F ∧ F₀.map σ.toRatAlgHom ≤ M.hall.E ∧ M.KeepsStops ∧ Nonempty (S.Charts b r W ρ)

variable {S b r} {ρ : ℝ} {F₀ : IntermediateField ℚ k} {Z : A → B.ring[X]}

theorem TourDescended.charted (h : S.TourDescended b r F₀ Z) (room : CMRoom B P σ ρ)
    (hw : ‖w‖ < ρ) (hw₀ : w ≠ 0) : S.TourCharted b r ρ F₀ Z := by
  obtain ⟨T, _, j, q, Q, M, dom, cm, W, et, zero, moving, centre, field, emb, extra, placed⟩ := h
  exact ⟨T, inferInstance, j, q, Q, M, dom, cm, W, et, zero, moving, centre, field, emb, extra,
    placed.charts room hw hw₀⟩

theorem TourCharted.charted (h : S.TourCharted b r ρ F₀ Z) : S.Charted b r ρ F₀ Z := by
  obtain ⟨T, _, j, q, Q, M, dom, cm, W, et, zero, moving, centre, field, emb, -, charts⟩ := h
  exact ⟨T, inferInstance, j, q, Q, M, dom, cm, W, et, zero, moving, centre, field, emb, charts⟩

end ChosenCM

open PeriodFlags TorusCharts.GenericData LegendreBlock.Sections

variable [Algebra.IsAlgebraic ℚ k] [DiscreteTopology B.Fibre]
    {F Ω K' J' A : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K'] [Algebra K' Ω] [CommRing A] {h d r : ℕ} {S : FlagData F h}
    {R : FrameData S d r} {θ : F →+* Ω} {xb : J' → Ω}
    {ρ : A →+* K'} {base : A →+* B.ring}
    {e : B.ring →+* markingField K' (entries R θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J' (Index h)) A)}
    (v : TorusCharts.GenericData.Reading ρ (entries R θ xb) base e τ)
    (u : MvPolynomial (ListIndex h d r J' (Index h)) A)
    (hu : generic ρ (entries R θ xb) u ^ 2 = -1)
    (sub : MarkedCharts.lineTests (cmListed u) 1 ⊆ τ)

/-- Use the mesh and its fixed vertices from the ordinary construction.
The inclusion is obtained by descent on that mesh. It is not assumed
of an arbitrary previously selected model. -/
theorem RoutedCM.charted_for_tours (hB : Nonempty B.Fibre)
    {H : Holes (cmLine v u hu sub) (LegendreBlock.Sections.coord v)}
    {i : Fin (n + (model G).dim)} (routed : RoutedCM (B := B) H s z i)
    (σ : k →+* ℂ) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (a : LegendreBlock.Pair (2 : E)⁻¹) :
    ∃ (cont : ∀ t : B.ring, Continuous (fun x : B.Fibre => σ (x t))) (ρ₀ : ℝ),
      0 < ρ₀ ∧ CMRoom B (cmLine v u hu sub) σ ρ₀ ∧
      ∀ᶠ (w : ℝ) in 𝓝[>] (0 : ℝ), 0 < w ∧ w < ρ₀ ∧
        ∃ S₀ : ChosenCM H σ cont a (w : ℂ), ∀ ε : ℝ, 0 < ε →
          ∃ (m : ℕ) (boxes : PathBoxes S₀.paths.routes.path S₀.paths.routes.patches ε (m + 2))
            (r₀ : (S₀.paths.routes.diagram boxes).OnCover s z σ),
            (∀ t : Option Unit, r₀.w (.inl t) = t.elim 0 (fun _ => 1)) ∧
            IsUnit ((r₀.P.values.coord i).val - 1) ∧ r₀.P.values.atOrigin i ≠ 1 ∧
            (∃ δ > 0, S₀.paths.routes.Follows boxes r₀ δ) ∧
            ∀ (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
              (Z : Fin h → Polynomial B.ring), S₀.TourCharted boxes r₀ ρ₀ F₀ Z := by
  obtain ⟨cont, ρ₀, pos, room, event⟩ := routed.charted σ E a
  refine ⟨cont, ρ₀, pos, room, ?_⟩
  filter_upwards [event] with w hw
  obtain ⟨positive, small, S₀, mesh⟩ := hw
  refine ⟨positive, small, S₀, fun ε hε => ?_⟩
  obtain ⟨m, boxes, r₀, fixed, unit, apart, follows, -⟩ := mesh ε hε
  refine ⟨m, boxes, r₀, fixed, unit, apart, follows, ?_⟩
  intro F₀ _ Z
  have installed := cm_install_for_tours v u hu sub hB S₀ boxes r₀ (fixed none) F₀ Z
  exact installed.charted room (by rwa [Complex.norm_real, Real.norm_of_nonneg positive.le])
    (Complex.ofReal_ne_zero.mpr positive.ne')

end SectionConjecture.LogBound.TraceCharts.BlockModel
end
