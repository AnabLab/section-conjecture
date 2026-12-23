import SectionConjecture.LogBound.PriceBounds.Size
import SectionConjecture.LogBound.RowAssembly.Tests

/-!
# The numerical bounds on the actual marked packet

§23.5–8, (23.1)–(23.3), and Supplement 5, Proposition 44.
Install the requirements on each comparison at the selected
marked point. The target for each row is its original entry.
-/

namespace SectionConjecture.LogBound.PriceBounds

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
open RowLaws

open PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

variable {δ α σ : ℝ} (h : Adequate r E t i δ)
  (ha : r.window.admits α σ)

open RowAssembly

variable [HasFullValueGroup] (pool : Fountain p)
  {F C M : ℝ} {e : ℕ}
  (hL : Large r.window.toBand (r.round.k i) δ F C e)
  (hf : tick n * M ≤ (r.round.k i : ℝ)⁻¹ * signal (r.round.k i) j)

include hL hf in
/-- The complex channel of a common row in (23.1). -/
theorem commonArch (hF : Module.finrank ℚ f.π.F ≤ F)
    (A : P.Label → Suite (P.two w) n j) (g : ∀ z, ArchTest v (A z))
    (hg : ∀ z, Bounded (A z) σ F C e M (height (P.input h ha)) (RowTests.base (P.input h ha))) :
    Bill w P d v R pool h ha (constant F) n j (P.archRow w d v R A g).row := by
  refine .common A g fun z => ?_
  have hk : 1 ≤ (r.round.k i : ℝ) := le_trans (by norm_num) (P.two w)
  exact (hg z).limit hL ha (common (P.input h ha) hk) hf hF

include hL hf in
/-- The common test at p with the actual dilation and shift.
The sheet conditioning is separate from the fixed scale loss. -/
theorem commonReceiver (A : P.Label → Suite (P.two w) n j)
    (u : v.Λ) (ν : Request (2 * f.π.a) d) (g : ∀ z, FrostTest v (A z) pool u)
    (hu : v.weight u ≤ (r.round.k i : ℝ) ^ α) (hF : 1 ≤ F)
    (hg : ∀ z, Bounded (A z) σ F C e M (height (P.input h ha)) (RowTests.base (P.input h ha))) :
    Bill w P d v R pool h ha (constant F) n j (P.localRow w d v R A pool u ν g).row := by
  refine .receiver A u ν g hu fun z => ?_
  have hk : 1 ≤ (r.round.k i : ℝ) := le_trans (by norm_num) (P.two w)
  exact (hg z).limit hL ha (common (P.input h ha) hk) hf hF

include hL hf in
/-- The complex calculation of (23.2). The depth of the arc
parameter is allowed to be smaller than the ramp depth. -/
theorem arcArch (hF : Module.finrank ℚ f.π.F ≤ F)
    (A : P.Label → Suite (P.two w) n j) (g : ∀ z, ArchTest v (A z))
    (hg : ∀ z, Bounded (A z) σ F C e M (ordinary r.window.toBand (r.round.k i))
      (RowCost.arch r.window.toBand (r.round.k i) α σ)) :
    Bill w P d v R pool h ha (constant F) n j (P.archRow w d v R A g).row := by
  refine .arc A g fun z => ?_
  have hk : 1 ≤ (r.round.k i : ℝ) := le_trans (by norm_num) (P.two w)
  exact (hg z).limit hL ha (complex (P.input h ha) hk) hf hF

omit [HasFullValueGroup] in
/-- Nonnegativity of the bound recorded on the specialized channel. -/
theorem specialized_nonneg {N k : ℝ} (B : Scales.Band) (hk : 0 ≤ k)
    (hn : 1 ≤ N) (a s G : ℝ) : 0 ≤ RowMean.factor N * tolerance B k a s G := by
  have := invoice_pos N
  unfold RowMean.factor tolerance charge RowCost.localBound
  positivity

include hL in
/-- The constant charge for (23.3), with the same tolerance as
in the pointwise specialization. -/
theorem arcReceiver {Z N G : ℝ}
    (hs : Size (r.round.k i) σ F C e N Z G) (hn : 1 ≤ N) :
    Bill w P d v R pool h ha (constant F) n j
      (pointwise (P.draw w d v R n) hs.threshold
        (specialized_nonneg r.window.toBand (Nat.cast_nonneg (r.round.k i)) hn α σ G)) :=
  .upper hs.threshold hn _ le_rfl (hs.pointwise (P.two w) hL ha).2

end
end SectionConjecture.LogBound.PriceBounds
