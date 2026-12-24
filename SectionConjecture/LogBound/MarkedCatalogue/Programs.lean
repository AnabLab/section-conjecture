import SectionConjecture.LogBound.MarkedCatalogue.Portion
import SectionConjecture.LogBound.MarkedCatalogue.Padding
import SectionConjecture.LogBound.SignedSamples.Report

/-!
# The actual rows of the finite list

Section 23.8. Count four and five comparisons before sampling.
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
variable [HasFullValueGroup] (pool : Fountain p) {D₀ : ℕ}

/-- A finite family at one mesh and replica. Only the
arithmetic programs count against the fixed capacity D₀.
There may be more geometric readings and more sheets. -/
structure Programs (D₀ n j : ℕ) where
  I : Type
  J : Type
  [fi : Finite I]
  [fj : Finite J]
  common : I → Four w P d v pool n j
  α : J → ℝ
  σ : J → ℝ
  arc : ∀ y, Five w P d v R pool n j (α y) (σ y)
  count : Nat.card I * 4 + Nat.card J * 5 ≤ D₀

namespace Programs

attribute [local instance] fi fj
variable {w P d v R pool} (T : Programs w P d v R pool D₀ n j)

/-- Enumerate the required entries, keeping the original
numerical observations on all alternatives. -/
def test : T.I × Fin 4 ⊕ T.J × Fin 5 → Entry (P.draw w d v R n)
  | .inl (x, q) => (T.common x).tests R q
  | .inr (y, q) => (T.arc y).tests q

/-- All required prices fit before any rotation or later
choice of receiver tuple. -/
def portion : Portion (Entry (P.draw w d v R n)) D₀ :=
  .ofFamily T.test (by
    let := Fintype.ofFinite T.I
    let := Fintype.ofFinite T.J
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin] using T.count)

/-- Allocate the actual entries, including all unused slots. -/
def rows := T.portion.fill (pad w P d v R n)

/-- A four-term program is fully represented in this list. -/
theorem has_common (x : T.I) (q : Fin 4) :
    ∃ i, T.rows i = (T.common x).tests R q :=
  T.portion.present _ ⟨.inl (x, q), rfl⟩

/-- The sign and all five terms of the arc program are retained. -/
theorem has_arc (y : T.J) (q : Fin 5) :
    ∃ i, T.rows i = (T.arc y).tests q :=
  T.portion.present _ ⟨.inr (y, q), rfl⟩

end Programs

end
end SectionConjecture.LogBound.MarkedCatalogue
