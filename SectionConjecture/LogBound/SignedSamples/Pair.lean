import SectionConjecture.LogBound.SignedSamples.Numbering
import SectionConjecture.LogBound.CostedLists.Rows
import SectionConjecture.LogBound.MarkedDraws.Payments

/-!
# The two charges for an actual matched test

Sections 23.5 and 23.8. The finite and complex evaluations of the internal row
use the same data and the same target.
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
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags
variable {N h : ℕ} (rows : Fin N → Entry (P.draw w d v R n))
  (z : v.Point p P.Label (Request (2 * f.π.a) d) n) {W₀ A : ℝ}

variable [HasFullValueGroup] (pool : Fountain p)

/-- One test at both places, with its request and temperature.
The common target uses the same arithmetic data for every
occurrence of the label at the chosen point. -/
structure Match (n j : ℕ) where
  forms : P.Label → Suite (P.two w) n j
  u : v.Λ
  ν : Request (2 * f.π.a) d
  source : ∀ a, ArchTest v (forms a)
  receiver : ∀ a, FrostTest v (forms a) pool u

namespace Match

variable {w P d v pool} (T : Match w P d v pool n j)

/-- The complex entry, with all of its discarded set. -/
def complex : Entry (P.draw w d v R n) := (P.archRow w d v R T.forms T.source).row

/-- The finite entry at exactly the request used in the test. -/
def localRow : Entry (P.draw w d v R n) :=
  (P.localRow w d v R T.forms pool T.u T.ν T.receiver).row

/-- One bound on the matched presentation gives the two
prices. Only the receiver requires the temperature bound. -/
theorem priced {e : Envelope} {M α σ : ℝ}
    (hc : Common w P e M σ T.forms) (hu : v.weight T.u ≤ (r.round.k i : ℝ) ^ α) :
    CostedLists.Priced w P d v R pool e M α σ n j (T.complex R) ∧
    CostedLists.Priced w P d v R pool e M α σ n j (T.localRow R) :=
  ⟨.common T.forms T.source hc, .receiver T.forms T.u T.ν T.receiver hu hc⟩

/-- Pointwise correspondence of the two actual lists to a
matched test, prior to averaging. Both read the same label. -/
def Reads (Rp Rc : ℝ) (x y : Fin h → ℝ) (B : ℝ) : Prop :=
  let a := z.1.1.2.1
  B = (T.forms a).target R ∧
  Same Rp (units (P.two w) n j).R x
    ((T.receiver a).values (P.atReceiver w d v z T.ν)) ∧
  Same Rc (units (P.two w) n j).R y ((T.source a).values (P.atArch w d v z))

/-- Pay both matched errors, transporting all signs and both
normalizations before using the numerical test. -/
theorem paid {Rp Rc B : ℝ} {x y : Fin h → ℝ} (hh : T.Reads R z Rp Rc x y B)
    (i₁ i₂ : Fin N) (hp : rows i₁ = T.localRow R) (hq : rows i₂ = T.complex R)
    (hw : 5 * W₀ ≤ A * (T.forms z.1.1.2.1).Z) :
    Paid rows z W₀ A |score Rp x - B| ∧ Paid rows z W₀ A |score Rc y - B| := by
  obtain ⟨rfl, hx, hy⟩ := hh
  rw [hx.mean, hy.mean]
  exact ⟨P.pay_local w d v R rows z T.forms pool T.u T.ν T.receiver i₁ hp hw,
    P.pay_arch w d v R rows z T.forms T.source i₂ hq hw⟩

end Match

end
end SectionConjecture.LogBound.SignedSamples
