import SectionConjecture.LogBound.CatalogueLevels.Budget
import SectionConjecture.LogBound.MarkedCatalogue.Fees

/-!
# A shared coefficient budget at each marked level

Theorem 19.1, §23. The two sorts of charges admit the same enlargement.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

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

variable [Algebra f.π.F ℂ]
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
open Flags SignedSamples RowExtension RowAssembly
open MarkedCatalogue
variable [HasFullValueGroup] {pool : Fountain p}
  {w P d v R} {M M' α σ f₀ L : ℝ} {e : Envelope} {N : ℕ}

/-- A common comparison is unchanged by allowing a larger
additive offset and including the ordinary charge. -/
theorem four {T : Four w P d v pool n j}
    (h : T.Fits e M α σ) (hm : M ≤ M') (f₀ L : ℝ) :
    T.Fits (allowance e f₀ L) M' α σ :=
  ⟨fun x => bounded (h.1 x) hm f₀ L, h.2.1, fun x => bounded (h.2.2.1 x) hm f₀ L, h.2.2.2⟩

omit [HasFullValueGroup] in
/-- A trace comparison keeps its region, window scale and
cutoff, with the larger fixed constants. -/
theorem loss {T : Loss w P v R n}
    (h : T.Fits e σ) (f₀ L : ℝ) :
    T.Fits (allowance e f₀ L) σ := by
  obtain ⟨c₀, C, A, h₁, h₂, h₃, h₄, h₅, h₆, hw, hc⟩ := h
  exact ⟨c₀, C, A, h₁, h₂, h₃, h₄, h₅, h₆,
    hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
    hc.trans (pow_le_pow_left₀ e.nonneg (le_max_left _ _) _)⟩

/-- The specialized estimate, the complex estimate, the trace
estimate and the two matched terms keep their own exponents. -/
theorem five {T : Five w P d v R pool n j α σ}
    (h : T.Fits e M) (hm : M ≤ M') (f₀ L : ℝ) :
    T.Fits (allowance e f₀ L) M' :=
  ⟨fun x => bounded (h.1 x) hm f₀ L, size (P.two w) h.2.1 f₀ L,
    loss h.2.2.1 f₀ L, fun x => bounded (h.2.2.2.1 x) hm f₀ L, h.2.2.2.2⟩

/-- The offset can be chosen once per replica after taking the
maximum over a fixed list, without changing any of its tests. -/
theorem charge {T : Programs w P d v R pool N n j}
    (h : T.Fits e M) (hm : M ≤ M') (f₀ L : ℝ) :
    T.Fits (allowance e f₀ L) M' := by
  refine ⟨?_, fun y => ⟨(h.2 y).1, five (h.2 y).2 hm f₀ L⟩⟩
  intro x
  obtain ⟨a, s, ha, hb⟩ := h.1 x
  exact ⟨a, s, ha, four hb hm f₀ L⟩

end
end SectionConjecture.LogBound.CatalogueLevels
