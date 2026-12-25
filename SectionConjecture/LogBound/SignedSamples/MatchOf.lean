import SectionConjecture.LogBound.SignedSamples.Pair
import SectionConjecture.LogBound.PriceRows.ArchScores
import SectionConjecture.LogBound.PriceRows.Frost

/-!
# The matched test of the blocks of full rows

Sections 23.5 and 23.8, #1312. One `Match` consists of a block of marks for each label
(`FullRows.suite`), the complex test of each block with exact column scalars
(`PriceRows.archTestOf`, #1648) and the receiver test with scalars on the value group of `ℂ_[p]`
(`PriceRows.FrostTest.ofScores`, #1651). The two tests use the same slots and winds on the
variables of each block: `archTestOf` reads `slot : J ↪ Fin (o + d)` in the order of
`ArchTest.values`, and the receiver test uses `slot` composed with `Fin.valEmbedding`.

* `Match.ofRows`: the matched test from the blocks, with aligned slots and winds.
-/

namespace SectionConjecture.LogBound.SignedSamples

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
  (d : ℕ) (v : RowLaws.Parameters)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags

variable [HasFullValueGroup] (pool : Fountain p)

/-- **The matched test of the blocks of full rows**, with the same slots and winds at both
places. -/
def Match.ofRows (forms : P.Label → Suite (P.two w) n j) (u : v.Λ) (ν : Request (2 * f.π.a) d)
    (hb : 3 ≤ n) (one : 1 ≤ v.weight u)
    (slot : ∀ a, (forms a).J ↪ Fin (v.ordinary + v.privateDim))
    (wind : ∀ a, (forms a).J → ℕ+) (shift : ∀ a, (forms a).J → Circle) :
    Match w P d v pool n j where
  forms := forms
  u := u
  ν := ν
  source a := archTestOf v (forms a) (slot a) (wind a) (shift a)
  receiver a := FrostTest.ofScores p hb one ((slot a).trans Fin.valEmbedding) (wind a)

omit [NumberField f.π.F] in
/-- The receiver test of `Match.ofRows` reads the slots of the complex test. -/
theorem Match.ofRows_slot (forms : P.Label → Suite (P.two w) n j) (u : v.Λ)
    (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) (one : 1 ≤ v.weight u)
    (slot : ∀ a, (forms a).J ↪ Fin (v.ordinary + v.privateDim))
    (wind : ∀ a, (forms a).J → ℕ+) (shift : ∀ a, (forms a).J → Circle) (a : P.Label)
    (x : (forms a).J) :
    ((Match.ofRows w P d v pool forms u ν hb one slot wind shift).receiver a).slot x =
      (slot a x : ℕ) ∧
    ((Match.ofRows w P d v pool forms u ν hb one slot wind shift).receiver a).wind x =
      wind a x :=
  ⟨rfl, rfl⟩

end
end SectionConjecture.LogBound.SignedSamples
