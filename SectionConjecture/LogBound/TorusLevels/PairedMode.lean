import SectionConjecture.LogBound.CatalogueLevels.PairedReady
import SectionConjecture.LogBound.CatalogueLevels.OrderedModes
import SectionConjecture.LogBound.TorusLevels.InstalledSequence

/-!
# One amplitude for the paired tests on the issued lists

Trwindow 73–90, Proof-Selection §4, Proof-Schedule §§4–5 and erratum A-1.
The choice is made on the already selected layer, after retention of the
exponents. Only the positions on the issued programmes enter the tests.
The mode is fixed at the arithmetic index throughout the replica tail.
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
local instance pairedModeLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance pairedModeDigit : Digit := ⟨2, Nat.prime_two⟩
local instance pairedModeArena : Arena.Facts := Arena.Facts.holds

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}


open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

namespace PriceSequence

variable (g : PriceSequence r E B t d place pair L hv he w)
  (q : Selected g.data) {ha : r.Affine} {z₀ : Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
  (M : ∀ i, g.modesAt q u₀ i)
  {N l₀ : ℕ} (y : PhysicalLayer u₀ N l₀)
  (common arc : ℕ → ℚ → ℚ → ℕ → Prop)

/-- At the selected mode one has the actual level and both physical tests.
All lower paired modes stay available on the very same programme. -/
def PairedAt (i : ℕ) (a s : ℚ) (m : ℕ) : Prop :=
  g.Listed q u₀ i a s m ∧ 2 ≤ m ∧ m ≤ (g.plans (u₀.depth (i + 2))).depth ∧
    common i a s m ∧ arc i a s m ∧
      ∀ n, 2 ≤ n → n ≤ m → common i a s n ∧ arc i a s n ∧ (M i).Uses a s n

section

variable {g q u₀ M common arc}

/-- The selected mode passes the same predicate as the one used in the
retained pair. This is the readiness input to the calculation of both displays. -/
theorem PairedAt.ready {i m : ℕ} {a s : ℚ} (h : g.PairedAt q u₀ M common arc i a s m) :
    g.Listed q u₀ i a s m ∧ PairedReady common arc i a s m :=
  ⟨h.1, fun _ => ⟨h.2.2.2.1, h.2.2.2.2.1⟩⟩

end

/-- Select the mode before the replicas or clouds. Both calibration tests
hold at this one choice, along with growth at the retained arithmetic scale. -/
theorem paired_mode {a s : ℝ}
    (v : (Register.retained u₀ r.round).RetainedPair r.window.toBand y.L
      (fun i a s n => g.Listed q u₀ i a s n ∧ PairedReady common arc i a s n) a s)
    {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (R : y.budget.Radii c₀) (T : y.budget.ListAt a₀ c₀)
    (π : ℕ → Demand) :
    let P := y.region ha₀ R T
    ∃ A : P.fields.E.calibration.Amplitudes,
      (∀ᶠ i in y.L.toFilter, g.PairedAt q u₀ M common arc i (v.α i) (v.σ i) (A.m i)) ∧
      (∀ᶠ i in y.L.toFilter,
        Calibration.Usable (r := Register.schedule u₀ r.round) P.fields.ok i (A.m i)) ∧
      (∀ᶠ i in y.L.toFilter,
        Calibration.Usable (r := Register.schedule u₀ r.round) (impose P π).fields.ok i (A.m i)) ∧
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u₀ r.round).k i))
        y.L.toFilter atTop := by
  obtain ⟨A, hp, hu, hi, ht⟩ :=
    y.ordered (fun i => (g.plans (u₀.depth (i + 2))).depth) M v ha₀ R T π
  refine ⟨A, ?_, hu, hi, ht⟩
  filter_upwards [hp] with i h
  obtain ⟨hm, hall⟩ := h
  obtain ⟨hready, huse⟩ := hall (A.m i) le_rfl
  obtain ⟨hl, _, hd⟩ := (huse hm).on_list
  exact ⟨hl, hm, hd, (hready hm).1, (hready hm).2, fun n hn hn' =>
    ⟨((hall n hn').1 hn).1, ((hall n hn').1 hn).2, (hall n hn').2 hn⟩⟩

end PriceSequence
end
end SectionConjecture.LogBound.TorusLevels
