import SectionConjecture.LogBound.LegendreBlock.CMRouteInstallation
import SectionConjecture.LogBound.TorusCharts.RoutedAtCentre

/-!
# A simultaneous marked Legendre family from the generic spread

Trperiod 1129–1155, trmark 163–209 and fxstart 10–31. Enlarge the finite
tests before choosing the torsion centre. The resulting central line
is then fixed. At every sufficiently small positive working parameter
we choose one family of generating paths before choosing a subdivision.
The translation uses the given section at zero and the functions of
the given setup. All later displacements, fields and powers use this
same choice of vertices.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open LegendreBlock Filter Topology

namespace TraceCharts.BlockModel

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : AbVar k}
    {n N : ℕ} {V : Universal G n} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
    {B : Centre U N K L} [TopologicalSpace B.Fibre]
    {A : Type} [Finite A] {P : PuncturedLineData B.ring} {y : A → B.ring}
    {O : OriginChart G} {ι : Type}

/-- The centre and its marked line precede the working point and the
paths. Every mesh is interpolated on the specified origin chart. -/
def RoutedCM (H : Holes P y) (s : V.family.Normalized O) (z : ι → O.R)
    (i : Fin (n + (model G).dim)) : Prop :=
  ∀ (σ : k →+* ℂ) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (a : LegendreBlock.Pair (2 : E)⁻¹),
    ∃ cont : ∀ t : B.ring, Continuous (fun x : B.Fibre => σ (x t)),
      ∀ᶠ (w : ℝ) in 𝓝[>] (0 : ℝ),
        ∃ S : ChosenCM H σ cont a (w : ℂ), ∀ ε : ℝ, 0 < ε →
          ∃ (m : ℕ) (boxes : PathBoxes S.paths.routes.path S.paths.routes.patches ε (m + 2))
            (r : (S.paths.routes.diagram boxes).OnCover s z σ),
            (∀ t : Option Unit, r.w (.inl t) = t.elim 0 (fun _ => 1)) ∧
            IsUnit ((r.P.values.coord i).val - 1) ∧ r.P.values.atOrigin i ≠ 1 ∧
            (∃ δ > 0, S.paths.routes.Follows boxes r δ) ∧
            ∀ (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
              (Z : A → Polynomial B.ring), S.Descended boxes r F₀ Z

section Interpolation

open PeriodFlags TorusCharts.GenericData LegendreBlock.Sections

variable [Algebra.IsAlgebraic ℚ k] [DiscreteTopology B.Fibre]
    {F Ω K' R J : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K'] [Algebra K' Ω] [CommRing R] {h d r : ℕ} {S : FlagData F h}
    {T : FrameData S d r} {θ : F →+* Ω} {xb : J → Ω}
    {ρ : R →+* K'} {base : R →+* B.ring}
    {e : B.ring →+* markingField K' (entries T θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J (Index h)) R)}
    (v : TorusCharts.GenericData.Reading ρ (entries T θ xb) base e τ)
    (u : MvPolynomial (ListIndex h d r J (Index h)) R)
    (hu : generic ρ (entries T θ xb) u ^ 2 = -1)
    (sub : MarkedCharts.lineTests (cmListed u) 1 ⊆ τ)

/-- Once the centre is fixed, only interpolation on its enlarged
punctured line is needed to install the two families of generators. -/
private theorem routedCM_of_interpolation (hB : Nonempty B.Fibre)
    (H : Holes (cmLine v u hu sub) (LegendreBlock.Sections.coord v))
    (s : V.family.Normalized O) (z : ι → O.R) (i : Fin (n + (model G).dim))
    (routes : ∀ (σ : k →+* ℂ) {w : ℂ} {target : Fin h × Bool × CMNames → Unit}
      (P : (LineData.ofPunctured (B := B) (cmLine v u hu sub) H.cusp).Paths σ w target)
      {ε : ℝ}, 0 < ε →
      let paths := P.routes
      ∃ (m : ℕ) (boxes : PathBoxes paths.path paths.patches ε (m + 2))
        (r : (paths.diagram boxes).OnCover s z σ),
        (∀ q : Option Unit,
          r.w (.inl q) = v.atMap (RingHom.id _) (LineData.cuspAux q) ∧
          r.w (.inl q) = q.elim 0 (fun _ => 1)) ∧
        IsUnit ((r.P.values.coord i).val - 1) ∧ r.P.values.atOrigin i ≠ 1 ∧
        ∃ δ > 0, paths.Follows boxes r δ) :
    RoutedCM (B := B) H s z i := by
  intro σ E _ pair
  let cont : ∀ t : B.ring, Continuous (fun x : B.Fibre => σ (x t)) :=
    fun _ => continuous_of_discreteTopology
  refine ⟨cont, ?_⟩
  filter_upwards [Centre.eventually_avoids_holes (B := B) (cmLine v u hu sub) σ] with w hw
  obtain ⟨S₀⟩ := ChosenCM.exists_of_clear H σ cont pair (w : ℂ) hw
  refine ⟨S₀, fun ε hε => ?_⟩
  obtain ⟨m₀, boxes, cover, fixed, unit', ne, δ, hδ, follows⟩ := routes σ S₀.paths hε
  refine ⟨m₀, boxes, cover, fun t => (fixed t).2, unit', ne, ⟨δ, hδ, follows⟩, ?_⟩
  intro F₀ _ Z
  exact cm_install v u hu sub hB S₀ boxes cover (fixed none).2 F₀ Z

end Interpolation

end TraceCharts.BlockModel

namespace LegendreBlock.Sections

open PeriodFlags MvPolynomial TorusCharts.GenericData
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {F Ω K R J B : Type} [Field F] [CharZero F] [Field Ω]
    [Field K] [Algebra K Ω] [CommRing R] [CommRing B] {h d r : ℕ} {S : FlagData F h}
    {T : FrameData S d r} {θ : F →+* Ω} {xb : J → Ω}
    {ρ : R →+* K} {base : R →+* B} {e : B →+* markingField K (entries T θ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J (Index h)) R)}
    (v : TorusCharts.GenericData.Reading ρ (entries T θ xb) base e τ)

/-- Keep the chart exclusions of block 1 in the enlarged list. -/
def frameChecks (h d r : ℕ) (J R : Type) [CommRing R] :
    Set (MvPolynomial (ListIndex h d r J (Index h)) R) :=
  rename (Sum.inl : Entry h d r → ListIndex h d r J (Index h)) '' chartTests d r R

theorem frameChecks_finite (h d r : ℕ) (J R : Type) [CommRing R] :
    (frameChecks h d r J R).Finite :=
  (chartTests_finite (h := h) (d := d) (R := r) R).image _

/-- The frame is read on the very ring carrying the punctures.
All field-valued points have the prescribed row kernels. -/
def SpreadFlag : Prop :=
  let coord := fun j : Entry h d r => v.coord (.inl j)
  (∀ p ∈ chartTests d r R, IsUnit (eval₂Hom base coord p)) ∧
    ∀ {L : Type} [Field L] (z : B →+* L) (i : Fin r),
      LinearMap.ker ((rowsAt coord i).map z).mulVecLin =
        framed ((frameAt coord).map z) T.e ((i : ℤ) + 1 - r)

theorem spreadFlag (sub : frameChecks h d r J R ⊆ τ) : SpreadFlag v := by
  constructor
  · intro t ht
    have good : generic ρ (entries T θ xb) (rename Sum.inl t) ≠ 0 := by
      rw [generic, eval₂Hom_rename]
      exact T.chartTests_ne_zero ((algebraMap K Ω).comp ρ) θ ht
    have unit := v.unit _ (sub ⟨t, ht, rfl⟩) good
    rw [eval₂Hom_rename] at unit
    exact unit
  · intro L _ z i
    have entry (j : Entry h d r) : Reading.ambient e (v.coord (.inl j)) = θ (T.val j) := by
      simpa only [eval₂Hom_X', generic] using! v.ambient_eval (X (.inl j))
    exact T.spec θ (Reading.ambient e) v.ambient_injective (fun j => v.coord (.inl j)) entry z i

end LegendreBlock.Sections

namespace TorusSelection

open MvPolynomial GenericData PeriodFlags MarkedCharts LegendreBlock.Sections
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TraceCharts.BlockModel

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
    {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
    {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
    {U : ScalarOpen l.φ.W.family}

local notation "R" => MvPolynomial (Fin f.π.a) U.C.R

variable {K Ω F J : Type} [Field K] [CharZero K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Field Ω] [CharZero Ω] [Algebra K Ω] [Field F] [CharZero F] [Finite J]
    {h d r : ℕ} {S : FlagData F h} (T : FrameData S d r) (θ : F →+* Ω) (xb : J → Ω)

local notation "Pol" => MvPolynomial (ListIndex h d r J (Index h)) R
local notation "ρ" => algebraMap R K
local notation "ListValues" => entries T θ xb
local notation "FieldOfValues" => markingField K (entries T θ xb)

/-- Enlarge the original tests for the CM sections and the flag.
The centre is chosen before any paths. Interpolation and descent keep
the section at zero of the original chart. -/
theorem Setup.cm_routed_spread (e : Setup l) (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (hθ : ∀ x, IsAlgebraic K (θ x)) (hb : ∀ j, IsAlgebraic K (xb j))
    (tests : Set Pol) (ht : tests.Finite) (i : _) :
    ∃ (u : Pol) (τ : Set Pol) (hu : generic ρ ListValues u ^ 2 = -1)
      (sub : lineTests (cmListed u) 1 ⊆ τ)
      (B : Centre U (2 * p) K FieldOfValues)
      (v : GenericData.Reading ρ ListValues (baseMap ListValues B) B.M.e τ)
      (H : Holes (cmLine v u hu sub) (LegendreBlock.Sections.coord v)),
      τ.Finite ∧ tests ⊆ τ ∧ SpreadFlag v ∧
      (∀ x : B.Fibre, ∀ t ∈ τ, v.atMap x.toRingHom t = 0 ↔ generic ρ ListValues t = 0) ∧
      B.T ≠ 0 ∧ IsUnit ((B.chart.y i).val - 1) ∧
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K FieldOfValues ∧
      cmRoot v u ∈ (cmLine v u hu sub).holes ∧
      -cmRoot v u ∈ (cmLine v u hu sub).holes ∧ cmRoot v u ^ 2 = -1 ∧
      letI : TopologicalSpace B.Fibre := ⊥
      RoutedCM (B := B) H l.sectionAtZero (fun g : e.Y => g.val) i := by
  obtain ⟨u, τ, hu, finite, keep, sub⟩ :=
    cm_request (algebraMap k R) ρ T θ xb (ht.union (frameChecks_finite h d r J R))
  have hx := LegendreBlock.Sections.algebraic T θ xb hθ hb
  obtain ⟨B, v, hT, unit, hB, card, routes⟩ :=
    e.routed_spread_at_centre ListValues τ a one hx finite i
  have : IsDomain B.ring := B.M.domain
  obtain ⟨H, pos, neg, sq⟩ := cm_holes v u hu sub
  let _ : TopologicalSpace B.Fibre := ⊥
  have : DiscreteTopology B.Fibre := ⟨rfl⟩
  have flag := spreadFlag v (Set.subset_union_right.trans keep)
  refine ⟨u, τ, hu, sub, B, v, H, finite, Set.subset_union_left.trans keep, flag,
    fun x _ h => v.zero_iff x.toRingHom h, hT, unit, hB, card, pos, neg, sq, ?_⟩
  exact routedCM_of_interpolation (B := B) v u hu sub hB H l.sectionAtZero
    (fun g : e.Y => g.val) i
    (routes (A := Fin h × Bool × CMNames) (cmLine v u hu sub) H.cusp H.aux)

end TorusSelection
end SectionConjecture.LogBound
end
