import SectionConjecture.LogBound.TraceRows.Average
import SectionConjecture.LogBound.MarkedCentres.LabelGraph
import SectionConjecture.LogBound.MarkedCentres.LabelDomain

/-!
# A common graph for every label at a given observation

Trmark 437–483 and trmean 190–268. No choice of an archimedean
extension is built into the field of definition. For each compatible
embedding choose the actual evaluations on the whole region, then
allow any one label to serve as the reference for both lists.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCentres

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

variable {P : Packet r E D B W t i q} (C : ∀ a : P.Label, Centre P a H)
  {K₀ : IntermediateField ℚ k} (hK : TorusCharts.Contains E K₀)

open CategoryTheory AlgebraicGeometry Limits TraceCharts Trace TraceRows
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n}
  {Uᵣ : ScalarOpen V.family} {Kᵣ L : Type} [Field Kᵣ] [Field L]
  [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) Kᵣ] [Algebra Kᵣ L]
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L} {J I Hᵣ : Type} {Dᵣ : Bᵣ.Paths J I Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R} {Cᵣ : Dᵣ.OnCover sᵣ zᵣ σᵣ}
  {Tᵣ : Type} [CommRing Tᵣ] {pᵣ : Bᵣ.ring[X] →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Q : PuncturedLineData Tᵣ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable [IsDomain Tᵣ]
  {A : Type} {Y : A → Tᵣ} (R : BlockModel Cᵣ pᵣ qᵣ Pᵣ Q Y)
  {Eᵣ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ Eᵣ]
  {cᵣ : Eᵣ} {a : LegendreBlock.Pair cᵣ}

local notation "N₁" => Cᵣ.P.Cover Bᵣ.ring

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart cᵣ).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J]

local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

variable [Fintype Λ₀] [Fintype J] {Z : Type} [Fintype Z] [Nonempty Z]

local notation "R₁" => Localization.Away Cᵣ.P.d
local notation "π₀" => pullback.fst f.π.A.sch.hom (ground f.π.toProjector)
local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

section
variable {A₀ : Type} [CommRing A₀] [Algebra (Cᵣ.P.Cover Bᵣ.ring) A₀]
  (fixed : (Cᵣ.P.Cover Bᵣ.ring ≃+* Cᵣ.P.Cover Bᵣ.ring) → Prop)
  (same : (A₀ →+* qbar) → (A₀ →+* qbar) → Prop)

local notation "baseAt" => fun (u : A₀ →+* qbar) => RingHom.comp u (algebraMap N₁ A₀)

variable (lift : ∀ j, fixed j → ∃ e : A₀ ≃+* A₀,
    (∀ b, e (algebraMap (Cᵣ.P.Cover Bᵣ.ring) A₀ b) =
      algebraMap (Cᵣ.P.Cover Bᵣ.ring) A₀ (j b)) ∧
    ∀ u : A₀ →+* qbar, (u.comp (algebraMap (Cᵣ.P.Cover Bᵣ.ring) A₀)).comp j.toRingHom =
      (u.comp e.toRingHom).comp (algebraMap (Cᵣ.P.Cover Bᵣ.ring) A₀) ∧
      same u (u.comp e.toRingHom))

open PeriodBoxes

variable [Algebra f.π.F ℂ] {g : ℕ} (o₀ : Origin f.π.A g)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < g) (j₀ : ι₀)
    (c₀ : PeriodBoxes.Coordinates f.π.A (2 * g)) (L₀ : ℝ)
    (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts j₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors o₀ cuts hg) c₀)
local notation "S" => Region.domain zone L₀

open MeasureTheory VolumeComparison
open scoped EmbeddingLaw

omit [DecidableEq J] [Fintype J] in
include lift hK hT in
set_option maxHeartbeats 400000 in
/-- Simultaneous comparison for a joint algebra over the original outer law.
All labels use the same family of base maps. -/
theorem outer_graphs_of_transport {v : RowLaws.Parameters} (slots : Slots v g)
    (Y₀ : Roof qbar Set.univ) (b₁ : ℕ) {s₀ : Finset l.T.R}
    (ht : ∀ (u v : l.T.R →+* ℂ),
      (u.comp (algebraMap k l.T.R)).comp f.π.incl =
        (v.comp (algebraMap k l.T.R)).comp f.π.incl →
      (∀ z ∈ s₀, u z = v z) →
      Spec.map (CommRingCat.ofHom u) ≫ l.T.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom v) ≫ l.T.emb ≫ π₀)
    {t₀ : Finset k} (hfix : ∀ γ : k ≃+* k, (∀ a ∈ t₀, γ a = a) →
      ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁),
        (∀ c, d (algebraMap k R₁ c) = algebraMap k R₁ (γ.symm c)) ∧
        (∀ a ∈ s₀, d (algebraMap l.T.R R₁ a) = algebraMap l.T.R R₁ a) ∧
        fixed j ∧
        ∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a))
    (hk : ∀ x ∈ t₀, x ∈ K₀) :
    ∀ᵐ x ∂slots.outerLaw Y₀ b₁, ∀ φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
      ∀ he : φ.toRingHom = x.1.1.comp (subq P.point.C.sample.s.L),
    let τ : qbar →+* ℂ := x.1.1
    ∃ ev : P.Label → Evaluation Cᵣ (zone).B S,
      (∀ a : P.Label,
        letI : Algebra k ℂ := (τ.comp (C a).ext.toQ).toAlgebra
        have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl τ φ he
        (ev a).emb = τ.comp (C a).ext.toQ ∧
        ∀ v ∈ S, (ev a).u v =
          chartValue l.T (pointAt hi (targetCart f.π.toProjector) o₀.lie v)) ∧
      ∀ a₁ a₀ : P.Label, ∀ {x₀ : Space g} (hx : x₀ ∈ S),
        ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : A₀ ≃+* A₀),
          fixed j ∧
          (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a)) ∧
          (∀ a, e (algebraMap N₁ A₀ a) = algebraMap N₁ A₀ (j a)) ∧
          (∀ v ∈ S, ((ev a₁).ρ hx v).comp d.toRingHom = (ev a₀).ρ hx v) ∧
          ∀ u : A₀ →+* qbar, (baseAt u).comp j.toRingHom = baseAt (u.comp e.toRingHom) ∧
            same u (u.comp e.toRingHom) := by
  refine Filter.Eventually.of_forall fun x φ he => ?_
  let τ : qbar →+* ℂ := x.1.1
  refine (label_domain C o₀ cuts hg j₀ c₀ L₀ hT τ φ he (Cᵣ := Cᵣ)).elim fun ev h => ?_
  refine ⟨ev, (fun a => ⟨(h a).1, fun v hv => ((h a).2 v hv).2⟩), ?_⟩
  intro a₁ a₀ x₀ hx
  let : Algebra k ℂ := (τ.comp (C a₀).ext.toQ).toAlgebra
  have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ :=
    (C a₀).arch_incl τ φ he
  exact label_graph_of_transport C hK fixed same lift o₀.lie (ev a₁) (ev a₀) hx
    a₁ a₀ ht hfix hk τ φ he rfl hi (h a₁).2 (fun v hv => ((h a₀).2 v hv).2)

end

open PeriodBoxes

variable [Algebra f.π.F ℂ] {g : ℕ} (o₀ : Origin f.π.A g)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < g) (j₀ : ι₀)
    (c₀ : PeriodBoxes.Coordinates f.π.A (2 * g)) (L₀ : ℝ)
    (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts j₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors o₀ cuts hg) c₀)
local notation "S" => Region.domain zone L₀

open MeasureTheory VolumeComparison
open scoped EmbeddingLaw

include hK hT in
set_option maxHeartbeats 400000 in
/-- Use one family for the whole sample. The graph comparison
works for any reference label and both physical starting points. -/
theorem outer_graphs {v : RowLaws.Parameters} (slots : Slots v g)
    (Y₀ : Roof qbar Set.univ) (b₁ : ℕ) {s₀ : Finset l.T.R}
    (ht : ∀ (u v : l.T.R →+* ℂ),
      (u.comp (algebraMap k l.T.R)).comp f.π.incl =
        (v.comp (algebraMap k l.T.R)).comp f.π.incl →
      (∀ z ∈ s₀, u z = v z) →
      Spec.map (CommRingCat.ofHom u) ≫ l.T.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom v) ≫ l.T.emb ≫ π₀)
    {t₀ : Finset k} (hfix : ∀ γ : k ≃+* k, (∀ a ∈ t₀, γ a = a) →
      ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁),
        (∀ c, d (algebraMap k R₁ c) = algebraMap k R₁ (γ.symm c)) ∧
        (∀ a ∈ s₀, d (algebraMap l.T.R R₁ a) = algebraMap l.T.R R₁ a) ∧
        j.toRingHom.comp ((Cᵣ.P.fromSpread Bᵣ.ring).comp R.M.A.incl) =
          (Cᵣ.P.fromSpread Bᵣ.ring).comp R.M.A.incl ∧
        j.toRingHom.comp R.coverBase = R.coverBase ∧
        ∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a))
    (hk : ∀ x ∈ t₀, x ∈ K₀) :
    ∀ᵐ x ∂slots.outerLaw Y₀ b₁, ∀ φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
      ∀ he : φ.toRingHom = x.1.1.comp (subq P.point.C.sample.s.L),
    let τ : qbar →+* ℂ := x.1.1
    ∃ ev : P.Label → Evaluation Cᵣ (zone).B S,
      (∀ a : P.Label,
        letI : Algebra k ℂ := (τ.comp (C a).ext.toQ).toAlgebra
        have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl τ φ he
        (ev a).emb = τ.comp (C a).ext.toQ ∧
        ∀ v ∈ S, (ev a).u v =
          chartValue l.T (pointAt hi (targetCart f.π.toProjector) o₀.lie v)) ∧
      ∀ a₁ a₀ : P.Label, ∀ {x₀ : Space g} (hx : x₀ ∈ S),
        ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Towers ≃+* Towers),
          j.toRingHom.comp R.coverBase = R.coverBase ∧
          (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a)) ∧
          (∀ a, e (algebraMap N₁ Towers a) = algebraMap N₁ Towers (j a)) ∧
          (∀ v ∈ S, ((ev a₁).ρ hx v).comp d.toRingHom = (ev a₀).ρ hx v) ∧
          ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
            R.SameReadings paths frames levels u (u.comp e.toRingHom) := by
  refine outer_graphs_of_transport (A₀ := Towers) C hK
    (fun j => j.toRingHom.comp R.coverBase = R.coverBase)
    (R.SameReadings paths frames levels) (R.transport_levels paths frames levels)
    o₀ cuts hg j₀ c₀ L₀ hT slots Y₀ b₁ ht ?_ hk
  intro γ hγ
  obtain ⟨d, j, hd, hs, _, hb, he⟩ := hfix γ hγ
  exact ⟨d, j, hd, hs, hb, he⟩

end SectionConjecture.LogBound.MarkedCentres
