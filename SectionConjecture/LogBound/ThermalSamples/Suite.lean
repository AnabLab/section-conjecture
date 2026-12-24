import SectionConjecture.LogBound.ThermalSamples.Arch
import SectionConjecture.LogBound.ThermalSamples.Receiver

/-!
# A finite template test on the full marked tuple

Section 23.8 and addendum Supplement 4. The working and
receiver restrictions are already present when testing a
single common tuple.
-/

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open MarkedDraws SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory ProbabilityTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws
open scoped ENNReal

open FlagTests PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
open Construction
attribute [local instance] Observation.space JointPlan.Source.finite


local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

attribute [local instance] Parameters.finite

local notation "W₀" => P.initial w d v R
local notation "Tags" => Option (Request (2 * f.π.a) d × v.Λ)

/-- One choice of the two template laws, before choosing
any marked point, arithmetic level or cloud. -/
structure Pair (p : ℕ) [Fact p.Prime] (R : Roof qbar Set.univ) where
  top : Lease R none trivial
  loc : Lease R (JointSampling.prime p) trivial

variable (e : Pair p R)

/-- The tests use all retained charges. None of the
coordinates refers to a private rotation. -/
def miss (n : ℕ) : Tags → Set ((W₀).Ω × (W₀).Y n)
  | none => arch w P d v R n ⁻¹' bad e.top tick n
  | some (ν, a) => receiver w P d v R ν a n ⁻¹' bad e.loc (fun b => v.charge b a) n

/-- Each of the finitely many tests is measurable before
choosing the working representative. -/
theorem miss_measurable (n : ℕ) (j : Tags) : MeasurableSet (miss w P d v R e n j) := by
  rcases j with _ | ⟨ν, a⟩
  · exact (bad_measurable e.top tick n).preimage (arch_measurable w P d v R n)
  · exact (bad_measurable e.loc _ n).preimage (receiver_measurable w P d v R ν a n)

/-- The combined failure mass vanishes at a fixed marked
level. This does not require any bound on the number of tests
as the level changes. -/
theorem limit :
    Tendsto (fun n => ((W₀).μ ⊗ₘ (W₀).κ n).real (⋃ j, miss w P d v R e n j))
      atTop (𝓝 0) := by
  have h (j : Tags) :
      Tendsto (fun n => ((W₀).μ ⊗ₘ (W₀).κ n).real (miss w P d v R e n j)) atTop (𝓝 0) := by
    rcases j with _ | ⟨ν, a⟩
    · exact arch_limit w P d v R e.top
    · exact receiver_limit w P d v R e.loc ν a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => measureReal_nonneg)
    (fun n => measureReal_iUnion_fintype_le (μ := (W₀).μ ⊗ₘ (W₀).κ n) (miss w P d v R e n))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun j (_ : j ∈ (Finset.univ : Finset Tags)) => h j)

/-- The requirement at list entry 0. All later entries can
still be used by the private and arithmetic tests. -/
def Includes (T : Templates W₀) : Prop :=
  ∀ n j, (⋃ tag, miss w P d v R e n tag) ⊆ T.fail n j 0

/-- Include the thermal tests without changing any existing
test, law, cloud number or replica. -/
def prepend (T : Templates W₀) : Templates W₀ where
  fail n j
    | 0 => ⋃ tag, miss w P d v R e n tag
    | k + 1 => T.fail n j k
  measurable n j k := by
    cases k with
    | zero => exact MeasurableSet.iUnion (miss_measurable w P d v R e n)
    | succ k => exact T.measurable n j k

/-- The new zeroth test really contains every required
receiver condition. -/
theorem includes (T : Templates W₀) :
    Includes w P d v R e (prepend w P d v R e T) :=
  fun _ _ => Set.Subset.rfl

/-- The resulting template list is admissible on the very same
filter as the original. -/
theorem prepend_vanishes {T : Templates W₀} {l : Filter ℕ} (hl : l ≤ atTop)
    (h : T.Vanishes l) : (prepend w P d v R e T).Vanishes l := by
  intro j k
  cases k with
  | zero => exact (limit w P d v R e).mono_left hl
  | succ k => exact h j k

end
end SectionConjecture.LogBound.ThermalSamples
