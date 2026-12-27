import SectionConjecture.LogBound.MarkedCentres.LeftReading
import SectionConjecture.LogBound.TraceCharts.GrowthCover

/-!
# Period evaluations at all physical labels

For any embedding of the algebraic numbers extending the given
sample restriction, take the whole region of a common cut. Each
label gets a reading at its actual absolute embedding, on the same
translated cover. The period coordinates remain fixed.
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

open AlgebraicGeometry TraceCharts Trace TraceRows
open TorusCharts SAV AV Vertical

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n}
  {Uᵣ : ScalarOpen V.family} {Kᵣ L : Type} [Field Kᵣ] [Field L]
  [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) Kᵣ] [Algebra Kᵣ L]
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L} {J I Hᵣ : Type} {Dᵣ : Bᵣ.Paths J I Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R} {Cᵣ : Dᵣ.OnCover sᵣ zᵣ σᵣ}

open PeriodBoxes

variable [Algebra f.π.F ℂ] {g : ℕ} (o₀ : Origin f.π.A g)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < g) (j₀ : ι₀)
    (c₀ : PeriodBoxes.Coordinates f.π.A (2 * g)) (L₀ : ℝ)
    (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts j₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)
    (τ : qbar →+* ℂ) (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = τ.comp (subq P.point.C.sample.s.L))

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors o₀ cuts hg) c₀)
local notation "S" => Region.domain zone L₀

include hT in
omit [IsAlgClosed k] in
/-- Choose a reading for every label over the entire common domain.
This does not require interior membership at the new marking. -/
theorem label_domain :
    ∃ ev : P.Label → Evaluation Cᵣ (zone).B S, ∀ a : P.Label,
      letI := (τ.comp (C a).ext.toQ).toAlgebra
      have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl τ φ he
      (ev a).emb = τ.comp (C a).ext.toQ ∧
      ∀ v ∈ S,
        let b := pointAt hi (targetCart f.π.toProjector) o₀.lie v
        (schemePt b).support ∈ l.T.emb.opensRange ∧ (ev a).u v = chartValue l.T b := by
  have hper := exp_periodic o₀.lie (c₀.periods o₀.lie).choose_spec
  let read (a : P.Label) : Evaluation Cᵣ (zone).B S :=
    letI := (τ.comp (C a).ext.toQ).toAlgebra
    have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl τ φ he
    periodEvaluation (targetCart f.π.toProjector) Cᵣ o₀ cuts hg j₀ hi hper hT c₀ L₀
  refine ⟨read, fun a => ?_⟩
  let := (τ.comp (C a).ext.toQ).toAlgebra
  have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl τ φ he
  refine ⟨rfl, fun v hv => ⟨?_, rfl⟩⟩
  exact (period_inputs (targetCart f.π.toProjector) Cᵣ o₀ cuts hg j₀ hi hT c₀ L₀).2.1 v hv

end SectionConjecture.LogBound.MarkedCentres
