import SectionConjecture.LogBound.MarkedCentres.LabelWalk
import SectionConjecture.LogBound.MarkedCentres.LeftReading
import SectionConjecture.LogBound.MarkedCentres.TransportedProjection
import SectionConjecture.LogBound.TraceCharts.RebaseLevels
import SectionConjecture.LogBound.TraceCharts.RebaseLocalized

/-!
# One evaluation for a pair of labels

The finite field of definition comes from the translated cover with
its rational chart and a set of tests for the projection. It may be
fixed before choosing levels, labels or embeddings. Each comparison
is valid on the full marked graph over the common period region.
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

variable [Algebra f.π.F ℂ] [Algebra k ℂ] {g : ℕ}
  (ℓ : Space g ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ))
  {Λ : Trace.Basis g} {S : Set (Space g)} (ev₁ ev : Evaluation Cᵣ Λ S)
  {x₀ : Space g} (hx : x₀ ∈ S)

omit [DecidableEq J] [Fintype J] in
include lift hK in
set_option maxHeartbeats 400000 in
/-- A joint algebra over the translated cover can keep any family of
base maps fixed, provided that their symmetries lift to the algebra. -/
theorem label_graph_of_transport (a₁ a₀ : P.Label) {s₀ : Finset l.T.R}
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
    (hk : ∀ x ∈ t₀, x ∈ K₀)
    (τ : qbar →+* ℂ) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = τ.comp (subq P.point.C.sample.s.L))
    (hτ : τ.comp (C a₀).ext.toQ = algebraMap k ℂ)
    (hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ)
    (hE₁ : letI := (τ.comp (C a₁).ext.toQ).toAlgebra
           have hi' : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ :=
             (C a₁).arch_incl τ φ he
           ∀ v ∈ S,
             let b := pointAt hi' (targetCart f.π.toProjector) ℓ v
             (schemePt b).support ∈ l.T.emb.opensRange ∧ ev₁.u v = chartValue l.T b)
    (hE : ∀ v ∈ S, ev.u v = chartValue l.T (pointAt hi (targetCart f.π.toProjector) ℓ v)) :
    ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : A₀ ≃+* A₀),
      fixed j ∧
      (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a)) ∧
      (∀ a, e (algebraMap N₁ A₀ a) = algebraMap N₁ A₀ (j a)) ∧
      (∀ v ∈ S, (ev₁.ρ hx v).comp d.toRingHom = ev.ρ hx v) ∧
      ∀ u : A₀ →+* qbar, (baseAt u).comp j.toRingHom = baseAt (u.comp e.toRingHom) ∧
        same u (u.comp e.toRingHom) := by
  refine (change_constants C hK a₁ a₀).elim fun γ hγ => ?_
  have hχ := hγ.2
  refine (hfix γ fun a ha => hγ.1 a (hk a ha)).elim fun d hd => hd.elim fun j hj => ?_
  have hb := hj.2.2.1
  refine (lift j hb).elim fun e he' => ?_
  refine ⟨d, j, e, hb, hj.2.2.2, he'.1, ?_, he'.2⟩
  have hγ₀ (z) : γ (f.π.incl z) = f.π.incl z := by
    apply (C a₀).ext.toQ.injective
    exact (RingHom.congr_fun hχ _).trans (RingHom.congr_fun (common_incl C a₁ a₀) z)
  have hχ₁ : τ.comp (C a₁).ext.toQ = (algebraMap k ℂ).comp γ.toRingHom := by
    exact (congrArg (fun d => τ.comp d) hχ.symm).trans
      (congrArg (fun d : k →+* ℂ => d.comp γ.toRingHom) hτ)
  exact rebase_evaluation f.π.toProjector l.T hi ℓ ev₁ ev hx d γ hj.1 hj.2.1 ht hγ₀ _ hχ₁
    ((C a₁).arch_incl τ φ he) hE₁ hE

end

variable [Algebra f.π.F ℂ] [Algebra k ℂ] {g : ℕ}
  (ℓ : Space g ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ))
  {Λ : Trace.Basis g} {S : Set (Space g)} (ev₁ ev : Evaluation Cᵣ Λ S)
  {x₀ : Space g} (hx : x₀ ∈ S)

include hK in
set_option maxHeartbeats 400000 in
/-- Transport every room and the ordered graph over the entire period
region. The archimedean embedding can be chosen after the labels. -/
theorem label_graph (a₁ a₀ : P.Label) {s₀ : Finset l.T.R}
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
    (hk : ∀ x ∈ t₀, x ∈ K₀)
    (τ : qbar →+* ℂ) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = τ.comp (subq P.point.C.sample.s.L))
    (hτ : τ.comp (C a₀).ext.toQ = algebraMap k ℂ)
    (hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ)
    (hE₁ : letI := (τ.comp (C a₁).ext.toQ).toAlgebra
           have hi' : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ :=
             (C a₁).arch_incl τ φ he
           ∀ v ∈ S,
             let b := pointAt hi' (targetCart f.π.toProjector) ℓ v
             (schemePt b).support ∈ l.T.emb.opensRange ∧ ev₁.u v = chartValue l.T b)
    (hE : ∀ v ∈ S, ev.u v = chartValue l.T (pointAt hi (targetCart f.π.toProjector) ℓ v)) :
    ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Towers ≃+* Towers),
      j.toRingHom.comp R.coverBase = R.coverBase ∧
      (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a)) ∧
      (∀ a, e (algebraMap N₁ Towers a) = algebraMap N₁ Towers (j a)) ∧
      (∀ v ∈ S, (ev₁.ρ hx v).comp d.toRingHom = ev.ρ hx v) ∧
      ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
        R.SameReadings paths frames levels u (u.comp e.toRingHom) := by
  refine label_graph_of_transport (A₀ := Towers) C hK
    (fun j => j.toRingHom.comp R.coverBase = R.coverBase)
    (R.SameReadings paths frames levels) (R.transport_levels paths frames levels)
    ℓ ev₁ ev hx a₁ a₀ ht ?_ hk τ φ he hτ hi hE₁ hE
  intro γ hγ
  obtain ⟨d, j, hd, hs, _, hb, he⟩ := hfix γ hγ
  exact ⟨d, j, hd, hs, hb, he⟩

end SectionConjecture.LogBound.MarkedCentres
