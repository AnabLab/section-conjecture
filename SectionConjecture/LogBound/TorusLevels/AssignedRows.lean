import SectionConjecture.LogBound.MarkedLimits.AssignedPaths
import SectionConjecture.LogBound.TorusLevels.ReservedRows

/-!
# The actual assigned root on retained rows

The algebraic assignment is made before the choice of representatives.
For that assignment we can read both holomorphic markings in the
same working period box. This does not identify its integral cycles
with the finite marking or determine the inverse period matrices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedLimits

noncomputable section

open MvPolynomial JointPlan.Centres JointPlan.Centres.PeriodMarking
open OAI.NumberTheory.Transcendence.Groups

variable {g N M : ℕ} {B : Trace.Basis g} {reads : Trace.Space g → Trace.Space g → Prop}
  (h : BoxLogs g N M B reads)

/-- Both markings use this very basis. -/
def BoxLogs.paths (h : BoxLogs g N M B reads) (lower : Bool → Fin (2 * g) → ℂ) :=
  h.path B lower

/-- The same two holomorphic identities are required of the markings
on the chart and of the paths before they enter the chart. -/
def BoxLogs.Read (m : Bool → PeriodMarking (even_two_mul g)) : Prop :=
  ∀ (x : Fin (2 * g) → ℝ) (i : Fin (2 * g / 2)),
    let X₀ : MvPolynomial (Fin (2 * g)) ℂ := X (holomorphic (even_two_mul g) i)
    eval (fun j => (x j : ℂ)) ((m false).coord X₀) =
      fromBox B x i - logFromBox (N • h.rootLog) i ∧
    eval (fun j => (x j : ℂ)) ((m true).coord X₀) = fromBox B x i

/-- Read both markings of an assigned path in the working period box. -/
theorem BoxLogs.evaluations (lower : Bool → Fin (2 * g) → ℂ) :
    h.Read ((h.paths lower).marking (even_two_mul g)) := by
  intro x i X₀
  let p := h.path B lower
  obtain ⟨hc, ha, hl, _⟩ := h.spec B lower
  constructor
  · refine (pair_common (even_two_mul g) p.numerator (n := p.multiple)
      p.basis p.log p.lower x i).trans ?_
    exact congrArg₂ (· - ·) (congrArg (fun a => a x i) hc) (congrFun hl i)
  · refine (pair_arc (even_two_mul g) p.numerator p.basis p.log p.lower
      p.nonzero p.period x i).trans ?_
    exact congrArg (fun a => a x i) ha

/-- The marked row uses exactly the path in the chosen period box. -/
theorem BoxLogs.read_mark (lower : Bool → Fin (2 * g) → ℂ)
    {S : MarkedWires.Shape} {R : ℕ} {v : Place} (row : TorusSamples.Reserved.Row S (2 * g) R v) :
    h.Read (row.mark (even_two_mul g) (h.paths lower)).marking :=
  h.evaluations lower

end
end SectionConjecture.LogBound.MarkedLimits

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
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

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
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}
  {P : ∀ j, ListData r E B t d place pair L hv he (w j)}

open OAI.NumberTheory.Transcendence.Groups JointPlan.Centres TorusSamples

variable (q : Selected P) {ha : r.Affine} {z₀ : Construction.Regime}
    {sel : ℕ → ℕ → ℕ → ℕ}
    (u₀ : ((design ha q.costs z₀).plan.experiments sel).s.Schedule)
    (C : ∀ j, ∀ a : (retained u₀ j).pkt.Label, Centre (retained u₀ j).pkt a H)

open PathReadings
attribute [local instance] PathReadings.base

variable (T₀ : l.φ.W.family.B k) {m₀ : ℕ} (depth : ℕ → ℕ)

set_option maxHeartbeats 400000 in
/-- For every row choose the long marks on all alternatives. The
complex logarithms use the actual label at the retained place. -/
theorem assigned_rows [IsAlgClosed k] (hm : Odd m₀) (ht : m₀ • T₀ = 0) :
    ∃ marks : ∀ j a, Full (C j a) T₀ (depth j),
      (∀ j a, Assigned (C j a) T₀ m₀ (marks j a)) ∧
      ∀ j, let b₀ := ((retained u₀ j).basePoint (thin u₀ j) (result u₀ j)).2.1
        Place.ofEmbedding (commonEmbedding (e := retained u₀ j)
          (thin u₀ j) (result u₀ j) (C j b₀)).toRingHom = retainedPlace q u₀ C j ∧
        ∀ v : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ),
          Nonempty (OutcomeLogs (e := retained u₀ j) (thin u₀ j) (result u₀ j)
            (C j b₀) T₀ m₀ (marks j b₀) v) := by
  choose marks hmarks hrows using fun j =>
    assign_outcomes (e := retained u₀ j) (C j) T₀ hm ht (depth j)
  refine ⟨marks, hmarks, fun j => ?_⟩
  have h := hrows j (thin u₀ j) (result u₀ j)
  exact ⟨h.1, h.2.2⟩

variable (graph : RationalJets.ExtendsChange) (smooth : H.Smooth) (M : FI) (R : ℕ)
    (η : Fin (2 * f.π.a) ↪ τ) (ι : Fin (2 * f.π.a) ↪ Slots σ ρ f.π.a)
    {ok : ℕ → Prop}
    (sample : ∀ j, (P (u₀.depth (j + 2))).ReservedAt (retained u₀ j) (C j)
        (thin u₀ j) (result u₀ j) ((Register.retained u₀ r.round).k j))
    (order : ∀ j, ok j → (P (u₀.depth (j + 2))).order = R)
    (ultra : Ultrafilter ℕ) (hok : ∀ᶠ j in ultra.toFilter, ok j)

attribute [local instance] JointPlan.Centres.Place.field

include sample order hok in
set_option maxHeartbeats 400000 in
/-- Read the two holomorphic markings of each chosen root at the
same reference as the two sampled locations. Use the witnesses
of `assign_outcomes` or `outcome_logs` for each chosen mark. The
predicate `reads` retains the actual exponential identities of this
representative. The finite marking still has to be identified. -/
theorem assigned_locations (hR : 0 < R) (Γ : ℕ → Type) (hΓ : ∀ j, ok j → Nonempty (Γ j))
    {level : ℕ → ℕ} {box : ℕ → Trace.Basis f.π.a}
    {reads : ∀ j, ok j → Γ j → Trace.Space f.π.a → Trace.Space f.π.a → Prop}
    (logs : ∀ j hj y, BoxLogs f.π.a (level j) m₀ (box j) (reads j hj y))
    (lower : ∀ j, ok j → Γ j → Bool → Fin (2 * f.π.a) → ℂ)
    (U : ∀ j, ok j → Reserved.Sample (Reserved.select η ι)) :
    let ev := even_two_mul f.π.a
    let path := fun j hj y => BoxLogs.paths (logs j hj y) (lower j hj y)
    let row := retainedRow q u₀ C graph smooth M R η ι U
    let g := fun j hj x => (row j hj).mark ev (path j hj x)
    ∃ i hi x, let b := g i hi x
      (b.initial d).omitted = 0 ∧
      ∀ᶠ j in ultra.toFilter, ∀ hj y,
        let z := g j hj y
        ∃ (r₀ : b.chart.SameRanks z.chart) (h : z.omitted d = b.omitted d),
          let A := b.data z d 0 0 0 0 0 r₀ h hR
          A.jets.atPlace (retainedPlace q u₀ C j) ∧
          OrdinaryAt r.window.toBand ((Register.retained u₀ r.round).k j) R
            A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding ∧
          BoxLogs.Read (logs j hj y) z.marking ∧
          ∀ {a : ℕ} {θ : ℂ}, 0 < a → θ ≠ 0 →
            ∀ (common : Fin (2 * f.π.a) → MvPowerSeries (Fin (2 * f.π.a)) ℂ)
              (inv : Bool → Matrix (Fin (2 * f.π.a)) (Fin (2 * f.π.a)) ℂ),
              let l := retainedBranches q u₀ C graph smooth M R η ι U j hj common inv
              l.Realized b z d r₀ h hR a θ (U j hj).time := by
  intro ev path row g
  obtain ⟨i, hi, x, hz, ht⟩ := reserved_locations q u₀ C graph smooth M R η ι
    sample order ultra hok hR Γ hΓ path U
  refine ⟨i, hi, x, hz, ?_⟩
  filter_upwards [ht] with j hj' hj y
  obtain ⟨r₀, h, hp, ho, hl⟩ := hj' hj y
  refine ⟨r₀, h, hp, ho, ?_, hl⟩
  exact BoxLogs.read_mark (logs j hj y) (lower j hj y) (row j hj)

end
end SectionConjecture.LogBound.TorusLevels
