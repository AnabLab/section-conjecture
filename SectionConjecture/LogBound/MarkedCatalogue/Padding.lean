import SectionConjecture.LogBound.CostedLists.Rows

/-!
# Empty numerical slots in a fixed list

Section 23.8. Use a zero pointwise charge for each unused position.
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

open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume

open PriceBounds Scales

/-- Numerical padding on the original joint experiment. -/
def pad (n : ℕ) : Entry (P.draw w d v R n) :=
  pointwise (P.draw w d v R n) (le_refl (0 : ℝ)) (le_refl (0 : ℝ))

/-- Unused slots have zero cost even away from success. -/
theorem pad_cost (z : v.Point p P.Label (Request (2 * f.π.a) d) n) :
    (pad w P d v R n).cost z = 0 := zero_mul _

variable [HasFullValueGroup] (pool : Fountain p) (e : Envelope) (H : ℝ)

/-- Zero is a permitted specialized payment, even with no
growth in the chosen envelope. Any exponents work here. -/
theorem pad_priced (α σ : ℝ) (n j : ℕ) :
    CostedLists.Priced w P d v R pool e H α σ n j (pad w P d v R n) := by
  have he := e.nonneg
  have ht := zero_le_one.trans e.one
  have hg := Real.log_nonneg P.size.le
  have hx : Size (r.round.k i) σ e.F e.C e.degree 1 0 0 :=
    ⟨zero_le_one, e.one, le_rfl, by positivity, le_rfl, by positivity⟩
  have hz : RowMean.factor 1 * tolerance r.window.toBand (r.round.k i) α σ 0 = 0 := by
    simp [tolerance, charge]
  have hf := CostedLists.Priced.upper (w := w) (P := P) (d := d) (v := v) (R := R)
    (pool := pool) (env := e) (M := H) (α := α) (n := n) (j := j) hx le_rfl
  have hp (q : ℝ) (hq : 0 ≤ q) (h : q = 0) :
      pointwise (P.draw w d v R n) hx.threshold hq = pad w P d v R n := by
    subst q
    rfl
  rw [hp _ _ hz] at hf
  exact hf

end
end SectionConjecture.LogBound.MarkedCatalogue
