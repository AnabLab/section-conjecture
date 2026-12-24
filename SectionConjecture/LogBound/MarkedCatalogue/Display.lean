import SectionConjecture.LogBound.MarkedCatalogue.Cloud

/-!
# Original readings at all successful points

Section 23.8. There is no exceptional null set in the definition of the readings.
-/

namespace SectionConjecture.LogBound.MarkedCatalogue

noncomputable section

open SAV IntermediateField Filter Topology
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

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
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
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly
variable [HasFullValueGroup] {pool : Fountain p} {D₀ : ℕ}

open Scales RowExtension

variable {w P d v R} {e : Envelope} {M : ℝ}

variable {N h : ℕ} (a : Cloud w P d v R N) (T : Series w P d v R pool D₀)

/-- All conditions used at an actual observation. This is
pointwise, so it can be applied on the selected rotation. -/
def Success (j : ℕ) (z : v.Point p P.Label (Request (2 * f.π.a) d) n) : Prop :=
  v.Good R n (P.Valid w d) z ∧ z ∉ a.exception n j ∧
    ∀ i, ((augmented a T).rows n j i).cost z < 1

/-- It suffices to specify an observation on successful draws.
The same finite programs must realize it on those draws. -/
structure Reading (n j h : ℕ) where
  test : LogBound.Test
  strike : ℝ
  Rp : ℝ
  Rc : ℝ
  weight : ℝ
  allowance : ℝ
  see : ∀ z, Success a T j (n := n) z → Signed.Block h
  checked : ∀ z (hz : Success a T j (n := n) z),
    Reads (T n j) z test Rp Rc weight allowance (see z hz)

variable {a T}

namespace Reading

variable (u : Reading a T n j h)

open scoped Classical

/-- A total function for the catalogue, defined to be zero
where the underlying arithmetic experiment has failed. -/
def block (z : v.Point p P.Label (Request (2 * f.π.a) d) n) : Signed.Block h :=
  if hz : Success a T j z then u.see z hz else ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0⟩

/-- Each observation is covered by the price list on the augmented cloud. -/
def observation : SignedSamples.Observation (augmented a T) pool n j h where
  a := u.test
  strike := u.strike
  Rp := u.Rp
  Rc := u.Rc
  weight := u.weight
  allowance := u.allowance
  read := u.block
  listed := by
    intro z hg hx hp
    have hz : Success a T j z := ⟨hg, hx, hp⟩
    rw [block, dite_eq_left hz]
    exact listed a T (u.checked z hz)

/-- The probe of the arithmetic report gives the original
observation at every successful point. -/
theorem report_eq {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
    (hz : Success a T j z) :
    u.observation.report.probe.read z = u.see z hz :=
  dite_eq_left hz

end Reading

/-- A family of readings at each replica and mesh. Its
cardinality need not equal the number of paid comparisons. -/
structure Table (a : Cloud w P d v R N) (T : Series w P d v R pool D₀) where
  I : ℕ → ℕ → Type
  [finite : ∀ j n, Finite (I j n)]
  len : ∀ j n, I j n → ℕ
  data : ∀ j n, ∀ k : I j n, Reading a T n j (len j n k)

attribute [local instance] Table.finite

/-- All the readings become one catalogue on the same cloud. -/
def Table.reports (V : Table a T) : (augmented a T).Catalogue :=
  SignedSamples.catalogue _ pool V.I V.len fun j n k => (V.data j n k).observation

end
end SectionConjecture.LogBound.MarkedCatalogue
