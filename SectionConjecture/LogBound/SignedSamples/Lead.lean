import SectionConjecture.LogBound.SignedSamples.Pair
import SectionConjecture.LogBound.SignedSamples.Cap

/-!
# The positive arc term on an actual point

Equation (23.3) and §23.8. One constant charge suffices for every specialization.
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

open PriceBounds

/-- The two tests of the positive arc term. The complex test
has all the marked forms. A constant charge, uniform across
the labels, pays for the later finite specialization. -/
structure Lead (n j : ℕ) (α σ : ℝ) where
  forms : P.Label → Suite (P.two w) n j
  source : ∀ a, ArchTest v (forms a)
  Z : ℝ
  nonneg : 0 ≤ Z
  count : ℝ
  one : 1 ≤ count
  rate : ℝ

namespace Lead

variable {w P v} {α σ : ℝ} (T : Lead w P v n j α σ)

/-- The error allowed on each positive entry at p, in signal units. -/
def limit := RowMean.factor T.count *
  tolerance r.window.toBand (r.round.k i) α σ T.rate

omit [NumberField f.π.F] in
/-- The allowance is nonnegative before any event is imposed. -/
theorem limit_nonneg : 0 ≤ T.limit :=
  specialized_nonneg r.window.toBand (Nat.cast_nonneg (r.round.k i)) T.one α σ T.rate

/-- Pointwise upper estimate, recorded as a constant channel. -/
def upper : Entry (P.draw w d v R n) :=
  pointwise (P.draw w d v R n) T.nonneg T.limit_nonneg

/-- The matching complex observation on the full sample. -/
def complex : Entry (P.draw w d v R n) := (P.archRow w d v R T.forms T.source).row

/-- The two different bounds are applied at their own places. -/
theorem priced [HasFullValueGroup] (pool : Fountain p) {e : Envelope} {M : ℝ}
    (hc : ComplexArc w P e M α σ T.forms)
    (hu : Size (r.round.k i) σ e.F e.C e.degree T.count T.Z T.rate) :
    CostedLists.Priced w P d v R pool e M α σ n j (T.upper d R) ∧
    CostedLists.Priced w P d v R pool e M α σ n j (T.complex d R) :=
  ⟨.upper hu T.one, .arc T.forms T.source hc⟩

/-- The positive receiver list is the predetermined bound. It
is compared with the actual values only after unit selection. -/
def Reads (Rp Rc : ℝ) (x y : Fin h → ℝ) (B : ℝ) : Prop :=
  let a := z.1.1.2.1
  B = (T.forms a).target R ∧
  Same Rp (units (P.two w) n j).R x (cap (T.forms a) R T.limit) ∧
  Same Rc (units (P.two w) n j).R y ((T.source a).values (P.atArch w d v z))

/-- The first two terms of the H comparison on this draw.
In particular the p-adic term is one-sided. -/
theorem paid {Rp Rc B : ℝ} {x y : Fin h → ℝ} (hh : T.Reads d R z Rp Rc x y B)
    (i₁ i₂ : Fin N) (hp : rows i₁ = T.upper d R) (hq : rows i₂ = T.complex d R)
    (hW : 0 < W₀) (hw : 5 * W₀ ≤ A * T.Z)
    (hw' : 5 * W₀ ≤ A * (T.forms z.1.1.2.1).Z) :
    Paid rows z W₀ A (max (score Rp x - B) 0) ∧ Paid rows z W₀ A |score Rc y - B| := by
  obtain ⟨rfl, hx, hy⟩ := hh
  rw [hx.mean, hy.mean]
  exact ⟨P.pay_upper w d v R rows z T.nonneg T.limit_nonneg i₁ hp hw hW
    ((le_max_left _ _).trans (cap_le (T.forms z.1.1.2.1) R T.limit_nonneg)),
    P.pay_arch w d v R rows z T.forms T.source i₂ hq hw'⟩

end Lead

end
end SectionConjecture.LogBound.SignedSamples
