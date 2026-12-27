import SectionConjecture.LogBound.TorusLevels.PricePlan
import SectionConjecture.LogBound.CatalogueLevels.OrderedModes

/-!
# One choice of raw orders on each issued level

Proof-PrescribedRows §§3–4, 13. The price plan fixes all positions
and both orders before the cloud index. After selection use the
same construction on the actual retained parameters, with the
arithmetic scale of their own packet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability


variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance packetModesLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

/-- Simultaneous weights and orders at the actual scale. -/
def modes (hi : g.threshold ≤ i) :
    ProgramModes (g.params i P) r.window.toBand g.depth (r.round.k i) :=
  (ProgramModes.of_powers (g.powers P hi) (P.two w.w)).some

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Use one table position for this triple across all replica meshes. -/
theorem strike (hi : g.threshold ≤ i) (x : r.window.toBand.ProgramMode g.depth)
    (j : ℕ) {y : ℝ} (hy : y ∈ (g.mesh P j).mesh.Q) :
    signal (r.round.k i) j * y ∈ scoreGrid p ((g.params i P).weight ((g.modes P hi).level x)) :=
  (g.modes P hi).exact x (g.mesh P j) hy

end PricePlan

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

open Construction

/-- A family of programs on the retained levels, available before
choosing the physical exponents and amplitude. -/
theorem retained_programs (q : Selected P) {ha : r.Affine} {z₀ : Regime}
    {sel : ℕ → ℕ → ℕ → ℕ}
    (u : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    {depth : ℕ → ℕ} (hP : ∀ n, (P n).ListsPowers (depth n)) :
    Nonempty (∀ j, ProgramModes (retained u j).params r.window.toBand
      (depth (u.depth (j + 2))) ((Register.schedule u r.round).scale j ^ 2)) := by
  refine ⟨fun j => ?_⟩
  rw [← RowAssembly.Lists.scale u j]
  exact (ProgramModes.of_powers ((hP _).verified (q.satisfies _ _ _))
    ((retained u j).pkt.two ((w _).w))).some

end
end SectionConjecture.LogBound.TorusLevels
