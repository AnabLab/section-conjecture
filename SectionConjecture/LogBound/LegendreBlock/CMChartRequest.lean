import SectionConjecture.LogBound.LegendreBlock.CMRouteInstallation
import SectionConjecture.LogBound.SeedEstimates.ChartTour
import SectionConjecture.LogBound.SeedEstimates.SpreadStops

/-!
# Keep the scalar interpolation functions in the CM descent

Trmark 163–209. The initial ordinary polygons and the two CM
punctures are already prescribed. Descend the finite request for
subsequent scalar tours at the same time as those data. Its inclusion
is in the rational base of this particular model and is independent
of the choice of scalar powers, paths and levels.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.BlockModel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open TorusCharts TorusCharts.Centre SAV AV Vertical MarkedCharts Polynomial LegendreBlock
open SeedEstimates.ArchSlice.Wire.ReferenceFeet

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
    {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
    {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
    {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
    {P : PuncturedLineData B.ring} {Q : PuncturedLineData T} {A : Type} {Y : A → T}

/-- The finite request is made on the centre, prior to all scalar
path designs. It includes the three fixed vertices. -/
def KeepsStops (M : BlockModel C p q P Q Y) : Prop :=
  ∀ h ∈ (chart_request (H := B) σ (endpoints B.ring)).choose, h ∈ Set.range M.M.A.incl

variable [Algebra.IsAlgebraic ℚ k]

/-- Retain the same inclusion in the very model carrying both CM holes. -/
theorem exists_cm_model_for_tours [IsDomain T] [Finite J]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    (hp : p.Etale) (he : q.comp p = evalRingHom 0) (d : Holes Q Y)
    (pair : ∃ a : T, a ∈ Q.holes ∧ -a ∈ Q.holes ∧ a ^ 2 = -1)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P 0) :
    ∃ R : BlockModel C p q P Q Y, F₀ ≤ R.M.A.F ∧
      F₀.map σ.toRatAlgHom ≤ R.hall.E ∧ R.HasCMHoles ∧ R.KeepsStops := by
  obtain ⟨F, hF, h₀, hI⟩ := exists_cm_field F₀
  let req := chart_request (H := B) σ (endpoints B.ring)
  obtain ⟨M, hM, extra, -⟩ := exists_lineModel_over F B.spreadChart_etale hp he Q 0 C.w
    req.choose req.choose_spec.1 ∅ Set.finite_empty
  obtain ⟨hc, y, hy, dy⟩ := Holes.on_model M d
  let R : BlockModel C p q P Q Y := ⟨M, hc, y, hy, dy, hB, hQ, h⟩
  have large : F.map σ.toRatAlgHom ≤ R.hall.E :=
    IntermediateField.map_mono σ.toRatAlgHom hM
  exact ⟨R, h₀.trans hM, (IntermediateField.map_mono _ h₀).trans large,
    R.hasCMHoles (large (hI σ)) pair, fun _ hm => extra hm⟩

section Reading

open PeriodFlags TorusCharts.GenericData LegendreBlock.Sections

variable {F Ω K' J' : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K'] [Algebra K' Ω] [CommRing A] {h d r : ℕ} {S : FlagData F h}
    {R : FrameData S d r} {θ : F →+* Ω} {xb : J' → Ω}
    {ρ : A →+* K'} {base : A →+* B.ring}
    {e : B.ring →+* markingField K' (entries R θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J' (Index h)) A)}
    (v : TorusCharts.GenericData.Reading ρ (entries R θ xb) base e τ)
    (u : MvPolynomial (ListIndex h d r J' (Index h)) A)
    (hu : generic ρ (entries R θ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ)

/-- The finite request stays on the original centre when the total
space is replaced by the domain supporting the separated sections. -/
theorem cm_of_reading_for_tours [Finite J]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    (hlist : C.Listed (cmLine v u hu sub) 0)
    (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (Y : Fin h → T) (eq : ∀ i, q (Y i) = LegendreBlock.Sections.coord v i) :
    ∃ (T' : Type) (_ : CommRing T') (j : T →+* T') (q' : T' →+* B.ring)
      (N : PuncturedLineData T')
      (M : BlockModel C (j.comp p) q' (cmLine v u hu sub) N (j ∘ Y)) (_ : IsDomain T'),
      (j.comp p).Etale ∧ q'.comp j = q ∧ q'.comp (j.comp p) = evalRingHom 0 ∧
      (∀ i, M.M.D.incl (M.y i) = j (Y i)) ∧
      (∀ i, M.M.D.toSpread (M.y i) = LegendreBlock.Sections.coord v i) ∧
      F₀ ≤ M.M.A.F ∧ F₀.map σ.toRatAlgHom ≤ M.hall.E ∧ M.HasCMHoles ∧ M.KeepsStops := by
  have : IsDomain B.ring := B.M.domain
  obtain ⟨T', _, j, q', N, hT, he, hj, hzero, hQ, d, pair⟩ :=
    cm_domain_line v u hu sub B.spreadChart B.spreadChart_etale p hp q hq Y eq
  obtain ⟨M, hf, le, hcm, extra⟩ :=
    exists_cm_model_for_tours F₀ C hB he hzero d pair hQ hlist
  refine ⟨T', inferInstance, j, q', N, M, hT, he, hj, hzero, M.moving, ?_, hf, le, hcm, extra⟩
  exact fun i => (M.origin i).trans ((RingHom.congr_fun hj (Y i)).trans (eq i))

variable [TopologicalSpace B.Fibre] [DiscreteTopology B.Fibre]

/-- Choose the actual CM placement on the model with the requested
functions. The displacement polynomials remain arbitrary. -/
theorem cm_routed_for_tours
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] (hB : Nonempty B.Fibre)
    (hc : (cmLine v u hu sub).cusp) {A' : Type} [Finite A'] {label : A' → Unit}
    {w : ℂ} {m : ℕ} {ε : ℝ}
    (paths : (LineData.ofPunctured (B := B) (cmLine v u hu sub) hc).Paths σ w label)
    (boxes : PathBoxes paths.routes.path paths.routes.patches ε (m + 2))
    (r₀ : (paths.routes.diagram boxes).OnCover s z σ)
    (h₀ : r₀.w (.inl none) = 0) (Z : Fin h → B.ring[X]) :
    let Y : Fin h → B.ring[X] := fun i =>
      Polynomial.C (LegendreBlock.Sections.coord v i) + Polynomial.X * Z i
    ∃ (T' : Type) (_ : CommRing T') (j : B.ring[X] →+* T') (q' : T' →+* B.ring)
      (N : PuncturedLineData T') (M : BlockModel r₀ j q' (cmLine v u hu sub) N (j ∘ Y))
      (_ : IsDomain T') (hcm : M.HasCMHoles) (_ : M.CMFibre hcm),
      j.Etale ∧ q'.comp j = evalRingHom 0 ∧
      (∀ i, M.M.D.incl (M.y i) = j (Y i)) ∧
      (∀ i, M.M.D.toSpread (M.y i) = LegendreBlock.Sections.coord v i) ∧
      F₀ ≤ M.M.A.F ∧ F₀.map σ.toRatAlgHom ≤ M.hall.E ∧ M.KeepsStops := by
  intro Y
  have hlist : r₀.Listed (cmLine v u hu sub) 0 :=
    LineData.listed_of_punctured (cmLine v u hu sub) hc paths boxes r₀.w h₀
  have he : (RingHom.id B.ring[X]).Etale :=
    RingHom.Etale.of_bijective Function.bijective_id
  have heq (i : Fin h) : evalRingHom (0 : B.ring) (Y i) =
      LegendreBlock.Sections.coord v i := by simp [Y]
  obtain ⟨T', _, j, q', N, M, hT, hj, eq, -, hY, hσ, hf, le, hcm, extra⟩ :=
    cm_of_reading_for_tours v u hu sub F₀ r₀ hB hlist he (q := evalRingHom 0) rfl Y heq
  obtain ⟨W⟩ := M.exists_cm_fibre hcm
  exact ⟨T', inferInstance, j, q', N, M, hT, hcm, W, hj, eq, hY, hσ, hf, le, extra⟩

end Reading

namespace ChosenCM

variable [TopologicalSpace B.Fibre] {y : A → B.ring} [Finite A] {H₀ : Holes P y}
    {cont : ∀ t : B.ring, Continuous fun x : B.Fibre => σ (x t)}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ} {m : ℕ} {ε : ℝ}
    (S : ChosenCM H₀ σ cont a w)
    (b : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2))
    (r : (S.paths.routes.diagram b).OnCover s z σ)

/-- The same descended witnesses as in `Descended`, with the
interpolation request retained on the identical rational chart. -/
def TourDescended (F₀ : IntermediateField ℚ k) (Z : A → B.ring[X]) : Prop :=
  let Y := fun i => Polynomial.C (y i) + Polynomial.X * Z i
  ∃ (T' : Type) (_ : CommRing T') (j : B.ring[X] →+* T') (q' : T' →+* B.ring)
    (Q' : PuncturedLineData T') (M : BlockModel r j q' P Q' (j ∘ Y))
    (_ : IsDomain T') (cm : M.HasCMHoles) (W : M.CMFibre cm),
    j.Etale ∧ q'.comp j = evalRingHom 0 ∧
    (∀ i, M.M.D.incl (M.y i) = j (Y i)) ∧
    (∀ i, M.M.D.toSpread (M.y i) = y i) ∧
    F₀ ≤ M.M.A.F ∧ F₀.map σ.toRatAlgHom ≤ M.hall.E ∧ M.KeepsStops ∧ S.Placed b r W

variable {S b r}

theorem TourDescended.descended {F₀ : IntermediateField ℚ k} {Z : A → B.ring[X]}
    (h : S.TourDescended b r F₀ Z) : S.Descended b r F₀ Z := by
  obtain ⟨T', _, j, q', Q', M, hT, cm, W, et, zero, moving, centre, field, le, -, placed⟩ := h
  exact ⟨T', inferInstance, j, q', Q', M, hT, cm, W, et, zero, moving, centre, field, le, placed⟩

end ChosenCM

section Install

open PeriodFlags TorusCharts.GenericData LegendreBlock.Sections SeedEstimates.GeneratingLine

variable [TopologicalSpace B.Fibre] [DiscreteTopology B.Fibre]
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {F Ω K' J' : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K'] [Algebra K' Ω] [CommRing A] {h d n' : ℕ} {S : FlagData F h}
    {R : FrameData S d n'} {θ : F →+* Ω} {xb : J' → Ω}
    {ρ : A →+* K'} {base : A →+* B.ring}
    {e : B.ring →+* markingField K' (entries R θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d n' J' (Index h)) A)}
    (v : TorusCharts.GenericData.Reading ρ (entries R θ xb) base e τ)
    (u : MvPolynomial (ListIndex h d n' J' (Index h)) A)
    (hu : generic ρ (entries R θ xb) u ^ 2 = -1)
    (sub : lineTests (cmListed u) 1 ⊆ τ)

/-- Install the chosen ordinary paths and the CM placement, reserving
the interpolation functions for subsequent scalar tours. -/
theorem cm_install_for_tours
    {cont : ∀ t : B.ring, Continuous fun x : B.Fibre => σ (x t)}
    {a : LegendreBlock.Pair (2 : E)⁻¹} {w : ℂ} {m : ℕ} {ε : ℝ}
    (hB : Nonempty B.Fibre)
    {H₀ : Holes (cmLine v u hu sub) (LegendreBlock.Sections.coord v)}
    (S₀ : ChosenCM H₀ σ cont a w)
    (boxes : PathBoxes S₀.paths.routes.path S₀.paths.routes.patches ε (m + 2))
    (r : (S₀.paths.routes.diagram boxes).OnCover s z σ)
    (h₀ : r.w (.inl none) = 0)
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] (Z : Fin h → B.ring[X]) :
    S₀.TourDescended boxes r F₀ Z := by
  obtain ⟨j, F', hF', hj, mem⟩ := exists_ground_lift σ E
  have : FiniteDimensional ℚ ↥(F₀ ⊔ F') := IntermediateField.finiteDimensional_sup _ _
  obtain ⟨T', _, p', q', Q', M, dom, cm, W, et, zero, moving, centre, field, large, extra⟩ :=
    cm_routed_for_tours v u hu sub (F₀ ⊔ F') hB H₀.cusp S₀.paths boxes r h₀ Z
  have le : E ≤ M.hall.E := by
    intro x hx
    exact large ⟨j ⟨x, hx⟩, le_sup_right (a := F₀) (mem ⟨x, hx⟩), hj ⟨x, hx⟩⟩
  have keep : F₀ ≤ M.M.A.F := le_sup_left.trans field
  exact ⟨T', inferInstance, p', q', Q', M, dom, cm, W, et, zero, moving, centre, keep,
    IntermediateField.map_mono σ.toRatAlgHom keep, extra,
    S₀.placed boxes r W le (fun i => (M.origin i).symm.trans (centre i))⟩

end Install

end SectionConjecture.LogBound.TraceCharts.BlockModel
end
