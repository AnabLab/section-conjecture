import SectionConjecture.LogBound.OperandCosts.FixedGrid
import SectionConjecture.LogBound.TorusLevels.GrowingPlans
import SectionConjecture.LogBound.TorusLevels.PhysicalPrograms
import SectionConjecture.LogBound.CatalogueLevels.FullReadings
import SectionConjecture.LogBound.OperandLetters.FinitePlans

/-!
# Reserving the full source and score bounds before issuance

Trmean 126–133 and trchoice 371–425. Start with the full source
cap, then use the regime of that cap. Enlarge only the format of
each prescription, using the cutoff from its original tails and
the finite family of designs fixed for the whole plan. The bound
survives registration and delay, independently of frame degrees,
the raw day and the replica.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels.PricePlan

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds
open MarkedDraws MarkedCentres PriceRows Scales TorusCharts
open MarkedCatalogue MarkedSelection Construction ProgramModes

variable [Algebra f.π.F ℂ]
  {U : Opens D} {w : Working U} {z₀ : Regime}

open Volume CostedLists

open OperandLetters

namespace Prescription

variable {τ ι Λ : Type} [Finite τ] [Finite ι] [Finite Λ]

/-- A single bound on the actual pairs, including their shifts and
fills. The designed terms themselves range over the finite family. -/
theorem score_ceiling (templates : Λ → Five) :
    ∃ H : ℝ, ∀ a t, ((templates a).reading t).pair.scoreBound ≤ H := by
  let f (z : Λ × LogBound.Test) := ((templates z.1).reading z.2).pair.scoreBound
  obtain ⟨H, hH⟩ := (Set.finite_range f).bddAbove
  exact ⟨H, fun a t => hH (Set.mem_range_self (a, t))⟩

/-- Increase the format before registering the terms. This does not
alter the list of tails, its tolerance, or the physical dimensions. -/
def reserve (q : Prescription r E B t w τ) (templates : Λ → Five) :
    Prescription r E B t w τ :=
  let M := (Thresholds.choose q.tails q.hη).mesh.M
  { q with env := { q.env with
      F := max q.env.F ((score_ceiling templates).choose + (M + q.η / 4))
      one := q.env.one.trans (le_max_left _ _) } }

theorem reserve_room (q : Prescription r E B t w τ) (templates : Λ → Five)
    {depth N d : ℕ} {g : PricePlan r E B t w}
    (h : (q.reserve templates).Fits ι z₀ depth N g)
    (T : Instructions (2 * f.π.a) d g.Active)
    (issued : ∀ n j ν y, ∃ a, T.five n j ν y = templates a) :
    g.ScoreRoom T q.η := by
  intro n j ν y b
  obtain ⟨a, ha⟩ := issued n j ν y
  have hd : T.design n j ν y b = (templates a).reading b :=
    congrArg (fun x : Five => x.reading b) ha
  have hs := congrArg (fun x : Design => x.pair.scoreBound) hd
  refine le_trans (add_le_add_left (hs.le.trans ((score_ceiling templates).choose_spec a b)) _) ?_
  rw [h.cutoff_eq]
  exact (le_max_right _ _).trans h.format

/-- Use the tolerance of the physical reading for the tail cutoff
and its error budget, before computing the score allowance. -/
def forReading (q : Prescription r E B t w τ) {δ : ℝ} (hδ : 0 < δ) :
    Prescription r E B t w τ :=
  { q with η := δ / 100, hη := by positivity }

/-- The budget choices of `JointExperiment`. The physical cap is
selected before the regime. For that regime each list can then fix
its envelope before the packets pick among the finite designs. -/
theorem joint_room (S : MarkedWires.Shape) (width : ℝ) (t₀ d : ℕ) :
    ∃ (Bc : ℝ) (hB : JointPlan.Frame.sourceCap S width r.window.lambda₀ t₀ ≤ Bc),
      JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀ ≤ Bc ∧
      ∀ {δ D₀ C : ℝ} (hδ : 0 < δ) (hl : 0 < D₀) (hc : 0 < C),
        let z := PhysicalPrograms.regime r.window.toBand (2 * f.π.a) d hδ
          (JointPlan.Frame.sourceCap_nonneg.trans hB) hl hc
        ∀ {U : Opens D} {w : Working U}
          {τ Λ ι : Type} [Finite τ] [Finite Λ] [Finite ι]
          (q : Prescription r E B t w τ) (templates : Λ → Five)
          {depth N : ℕ} {g : PricePlan r E B t w},
          ((q.forReading hδ).reserve templates).Fits ι z depth N g →
          q.env.F ≤ g.env.F ∧ g.error = (δ / 100) ^ 2 / 12 ∧
          (∀ a, (q.tails a).start ≤ g.cutoff ∧
            (q.tails a).bound g.cutoff ^ 2 ≤ 2 * g.error) ∧
          ∀ T : Instructions (2 * f.π.a) d g.Active,
            (∀ n j ν y, ∃ a, T.five n j ν y = templates a) → g.ScoreRoom T (δ / 100) := by
  refine ⟨_, le_rfl, JointPlan.Frame.distanceCap_le_sourceCap, ?_⟩
  intro δ D₀ C hδ hl hc z U w τ Λ ι _ _ _ q templates depth N g h
  exact ⟨(le_max_left _ _).trans h.format, h.error_eq, h.small,
    (q.forReading hδ).reserve_room templates h⟩

end Prescription
end
end SectionConjecture.LogBound.TorusLevels.PricePlan
