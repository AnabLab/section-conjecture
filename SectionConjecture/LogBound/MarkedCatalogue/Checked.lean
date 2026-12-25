import SectionConjecture.LogBound.MarkedCatalogue.Display
import SectionConjecture.LogBound.SignedSamples.See

/-!
# Table readings from the programs of the series

Section 23.8 and Lemma 22.4; blueprint `Proof-PrescribedRows.md` §7. A reading of the table
(`Reading`) records a block at every successful sample with the proof that the series reads it.
`Reading.ofCommon` and `Reading.ofArc` take the block read off one program of the series
(`SignedSamples.Four.see`, `SignedSamples.Five.see`), so that `checked` holds by construction. What
remains are the lengths of the suites, the nonzero scales, the weight conditions `5 W₀ ≤ A₀ Z` at
every label, and, for `H`, the two conditions of the trace loss at success.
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

namespace Reading

variable {a T}

/-- **The reading of a common entry** (§23.8): at every successful sample, the block read off a
four-term program of the series (`SignedSamples.Four.see`), for a test other than `H`. -/
def ofCommon (x : (T n j).I) (k : LogBound.Test) (hk : k ≠ .H) (q Rp Rc W₀ A₀ : ℝ)
    (hRp : Rp ≠ 0) (hRc : Rc ≠ 0) (hp : ∀ ℓ, (((T n j).common x).plus.forms ℓ).n = h)
    (hm : ∀ ℓ, (((T n j).common x).minus.forms ℓ).n = h)
    (hw₁ : ∀ ℓ, 5 * W₀ ≤ A₀ * (((T n j).common x).plus.forms ℓ).Z)
    (hw₂ : ∀ ℓ, 5 * W₀ ≤ A₀ * (((T n j).common x).minus.forms ℓ).Z) :
    Reading a T n j h where
  test := k
  strike := q
  Rp := Rp
  Rc := Rc
  weight := W₀
  allowance := A₀
  see z _ := ((T n j).common x).see R z hp hm Rp Rc
  checked z _ := by
    simp only [Reads, ite_eq_right hk]
    exact ⟨x, Four.reads_see R z _ hp hm hRp hRc (hw₁ _) (hw₂ _)⟩

/-- **The reading of an arc entry** (§23.8, Lemma 22.4): at every successful sample, the block
read off a five-term program of the series (`SignedSamples.Five.see`), for the test `H`. At
success the sample must be active for the trace loss, and the common readings of the loss must be
the complex list of the internal test. -/
def ofArc (y : (T n j).J) (q Rp Rc W₀ A₀ : ℝ) (hRp : Rp ≠ 0) (hRc : Rc ≠ 0)
    (hp : ∀ ℓ, (((T n j).arc y).lead.forms ℓ).n = h)
    (hm : ∀ ℓ, (((T n j).arc y).internal.forms ℓ).n = h) (hl : ((T n j).arc y).loss.len = h)
    (ha : ∀ z, Success a T j z → P.atArch w d v z ∈ ((T n j).arc y).loss.readings.active)
    (hc : ∀ z, Success a T j z → SignedSamples.Same (units (P.two w) n j).R
      ((T n j).arc y).loss.radius
      ((((T n j).arc y).internal.source z.1.1.2.1).values (P.atArch w d v z))
      (((T n j).arc y).loss.readings.common (P.atArch w d v z)))
    (hW : 0 < W₀) (hw₁ : 5 * W₀ ≤ A₀ * ((T n j).arc y).lead.Z)
    (hw₂ : ∀ ℓ, 5 * W₀ ≤ A₀ * (((T n j).arc y).lead.forms ℓ).Z)
    (hw₃ : 5 * W₀ ≤ A₀ * ((T n j).arc y).loss.Z)
    (hw₄ : ∀ ℓ, 5 * W₀ ≤ A₀ * (((T n j).arc y).internal.forms ℓ).Z) :
    Reading a T n j h where
  test := .H
  strike := q
  Rp := Rp
  Rc := Rc
  weight := W₀
  allowance := A₀
  see z _ := ((T n j).arc y).see z hp hm hl Rp Rc
  checked z hz := by
    simp only [Reads, ite_true]
    exact ⟨y, Five.reads_see z _ hp hm hl hRp hRc (ha z hz) (hc z hz) hW hw₁ (hw₂ _) hw₃
      (hw₄ _)⟩

end Reading

end
end SectionConjecture.LogBound.MarkedCatalogue
