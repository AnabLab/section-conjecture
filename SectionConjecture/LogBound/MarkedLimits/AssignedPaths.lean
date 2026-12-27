import SectionConjecture.LogBound.MarkedLimits.CommonPaths
import SectionConjecture.LogBound.PathReadings.Pick

/-!
# One family of assigned paths for both places

Trmark 380–414 and trperiod 1050–1089. Assign the long marks on
all alternatives before choosing the thinning or drawing an outcome.
At the selected label use exactly the same mark for the complex
logarithm and the paired readings at all the receivers.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedLimits

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {ex : ℕ}
  {H : D.ListOnOpen z α K ex}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction

variable {F : Prescription D} {e : Level r E B t d R F i}
  (sel : ℕ → ℕ) (y₀ : (e.stage.T.retain sel).experiment.Outcome)
open AffinePackets.Graph.Extensions

open JointPlan.Centres.PeriodMarking PathReadings
attribute [local instance] PathReadings.base

open MarkedCentres

variable (C : Centre e.pkt (e.basePoint sel y₀).2.1 H)
  (T₀ : l.φ.W.family.B k) (M : ℕ) {j : ℕ} (a : Full C T₀ j)
  (v : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ))

local notation "atArch" => commonEmbedding sel y₀ C
local notation "projectAt" => proj f.π.toProjector l.φ.W.family
local notation "N" => (2 ^ (j + r.level i) : ℕ)

/-- Two logarithms and the family of paths selected before the
lower entries are chosen. The remaining predicate identifies the
ordinary exponential values at the actual draw. -/
structure BoxLogs (dim level mult : ℕ) (B : Trace.Basis dim)
    (reads : Trace.Space dim → Trace.Space dim → Prop) where
  rootLog : Trace.Space dim
  arcLog : Trace.Space dim
  values : reads rootLog arcLog
  path : Trace.Basis dim → (Bool → Fin (2 * dim) → ℂ) → TorusSamples.Reserved.Paths (2 * dim)
  spec : ∀ B₀ lower,
    let p₀ := path B₀ lower
    p₀.basis false = fromBox B₀ ∧ p₀.basis true = fromBox B ∧
    p₀.log false = logFromBox (level • rootLog) ∧ p₀.log true = logFromBox arcLog ∧
    p₀.lower = lower ∧ p₀.multiple = mult

/-- Specialize the two branches to the assigned long root, its
short image, the translated common point and the given torsion point. -/
abbrev OutcomeLogs :=
  BoxLogs f.π.a N M (F.w.c.periods v).choose fun rootLog arcLog =>
    (model f.π.A).exp (Vertical.base f.π.F ℂ) (v rootLog) =
      points f.π.A ℂ (f.π.A.map atArch (projectAt a.root)) ∧
    (model f.π.A).exp (Vertical.base f.π.F ℂ) (v ((2 ^ j : ℕ) • rootLog)) =
      points f.π.A ℂ (f.π.A.map (arch e sel y₀) (alternative e.pkt (e.basePoint sel y₀).2.1) +
        f.π.A.map atArch (projectAt (PathLifts.split M (2 ^ r.level i) T₀))) ∧
    (model f.π.A).exp (Vertical.base f.π.F ℂ) (v (N • rootLog)) =
      points f.π.A ℂ (archTorsion sel y₀ C T₀) + centre e sel y₀ ∧
    (model f.π.A).exp (Vertical.base f.π.F ℂ) (v arcLog) =
      points f.π.A ℂ (archTorsion sel y₀ C T₀)

/-- Choose both logarithms and the paths for all later markings at
once. The ordinary centre and its embedding stay fixed. -/
theorem outcome_logs (ha : Assigned C T₀ M a) (hM : M ≠ 0) (ht : M • T₀ = 0) :
    Nonempty (OutcomeLogs sel y₀ C T₀ M a v) := by
  have h := exists_paths_of_assigned sel y₀ C a ha v hM ht
  have h₀ := exists_box_log v (archTorsion sel y₀ C T₀)
  have hp := h.choose_spec.2.2.2 h₀.choose h₀.choose_spec
  exact ⟨{
    rootLog := h.choose
    arcLog := h₀.choose
    values := ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1, h₀.choose_spec⟩
    path := fun B₀ lower => (hp B₀ lower).choose
    spec := fun B₀ lower => (hp B₀ lower).choose_spec
  }⟩

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

set_option maxHeartbeats 400000 in
/-- The algebraic marks are independent of the thinning, the
outcome, the request and the choice of Lie coordinates. The place
is precisely that of the ordinary row. All request readings use
the same alternative as the complex logarithms. -/
theorem assign_outcomes (cs : ∀ b, Centre e.pkt b H) (T₁ : l.φ.W.family.B k)
    {m₀ : ℕ} (hm : Odd m₀) (ht : m₀ • T₁ = 0) (j₀ : ℕ) :
    ∃ marks : ∀ b, Full (cs b) T₁ j₀,
      (∀ b, Assigned (cs b) T₁ m₀ (marks b)) ∧
      ∀ (thin : ℕ → ℕ) (draw : (e.stage.T.retain thin).experiment.Outcome),
        let p₀ := (e.basePoint thin draw).2
        let c₀ := cs p₀.1
        JointPlan.Centres.Place.ofEmbedding (commonEmbedding thin draw c₀).toRingHom =
          JointPlan.Centres.Place.ofEmbedding (p₀.2.1.comp c₀.ext.toQ) ∧
        (∀ ν : Request (2 * f.π.a) d,
          let w := p₀.2.2 ν
          let ι := receive f.π.toProjector c₀.ext w (Centre.on_base c₀ w (e.records thin draw ν))
          Paired (r.level i) j₀
            (PathReadings.place f.π.toProjector l.φ.W.family ι (by positivity) (marks p₀.1))
            (arcRoot T₁ ι m₀ e.pkt j₀ (pick e thin draw ν).j) ν) ∧
        ∀ u₀ : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ),
          Nonempty (OutcomeLogs thin draw c₀ T₁ m₀ (marks p₀.1) u₀) := by
  obtain ⟨marks, ha⟩ := assign_all (F := F) (i := i) cs T₁ hm ht j₀
  refine ⟨marks, ha, ?_⟩
  intro thin draw p₀ c₀
  exact ⟨rfl, fun ν => at_index cs T₁ marks hm ht ha (pick e thin draw ν).seen,
    fun u₀ => outcome_logs thin draw c₀ T₁ m₀ (marks p₀.1) u₀ (ha p₀.1) hm.pos.ne' ht⟩

end
end SectionConjecture.LogBound.MarkedLimits
