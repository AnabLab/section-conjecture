import SectionConjecture.LogBound.MarkedDraws.Rows
import SectionConjecture.LogBound.PriceRows.Limits

/-!
# Comparison rates on the marked packet

Equations (12.3), (23.1)–(23.3) and §23.8. Use the actual
sample in each direction before the working condition.
-/

namespace SectionConjecture.LogBound.MarkedDraws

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

variable {δ α σ C : ℝ} (h : Adequate r E t i δ) (ha : r.window.admits α σ)
  (A : P.Label → Suite (P.two w) n j)

omit [NumberField f.π.F] in
/-- The common density multiplier dominates one, including
at infinity where only the fixed base field is charged. -/
theorem Packet.one_le_density (hδ : 0 ≤ δ) :
    1 ≤ RowTests.density (P.input h ha) .common := by
  have he : 0 ≤ r.expense + δ :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg r.window.positive.le r.window.positive.le)) hδ
  exact (one_le_div P.point.available.1).mpr
    (P.point.available.2.1.trans (Real.one_le_rpow P.size.le he))

omit [NumberField f.π.F] in
include P in
/-- The common receiver power also bounds the charge at infinity. -/
theorem Packet.one_le_power (ha : r.window.admits α σ) :
    1 ≤ (r.round.k i : ℝ) ^ α :=
  Real.one_le_rpow P.size.le <| le_trans
    (div_nonneg (div_nonneg r.window.gamma.1.le (by norm_num)) (by norm_num)) ha.1.1

/-- Apply the common budget before multiplying by the cost of
the complex box. The only fixed scalar is the ground degree. -/
theorem Packet.arch_common (g : ∀ z, ArchTest v (A z)) (hδ : 0 ≤ δ)
    (hg : ∀ z, (A z).Limit (Module.finrank ℚ f.π.F)
      (RowTests.base (P.input h ha)) (RowTests.factor r.window.toBand (r.round.k i) δ C)) :
    (P.archRow w d v R A g).row.Rate r.window.toBand (r.round.k i) δ C := by
  apply Priced.rate
  intro z
  refine ⟨P.input h ha, (A z).common (hg z) zero_le_one (P.one_le_power w ha)
    (Nat.cast_nonneg _) ?_⟩
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (P.one_le_density w h ha hδ)

include h ha in
/-- Use the complex-only budget on the arc. -/
theorem Packet.arch_arc (g : ∀ z, ArchTest v (A z))
    (hg : ∀ z, (A z).Limit (Module.finrank ℚ f.π.F)
      (RowCost.arch r.window.toBand (r.round.k i) α σ)
      (RowTests.factor r.window.toBand (r.round.k i) δ C)) :
    (P.archRow w d v R A g).row.Rate r.window.toBand (r.round.k i) δ C := by
  apply Priced.rate
  exact fun z => ⟨P.input h ha, (A z).arc (hg z) (Nat.cast_nonneg _) le_rfl⟩

variable [HasFullValueGroup] (pool : Fountain p) (u : v.Λ)
  (ν : Request (2 * f.π.a) d)

/-- At p use the actual request's probability loss. All
estimates use the same closed point and reduced order. -/
theorem Packet.local_common (g : ∀ z, FrostTest v (A z) pool u)
    (hu : v.weight u ≤ (r.round.k i : ℝ) ^ α)
    (hg : ∀ z, (A z).Limit 1 (RowTests.base (P.input h ha))
      (RowTests.factor r.window.toBand (r.round.k i) δ C)) :
    (P.localRow w d v R A pool u ν g).row.Rate r.window.toBand (r.round.k i) δ C := by
  apply Priced.rate
  intro z
  refine ⟨P.input h ha, (A z).common (hg z) (v.positive _).le hu zero_le_one ?_⟩
  rw [one_mul]
  exact P.receiver_cost w d v R (fun _ _ => ∅) (fun _ _ => MeasurableSet.empty) n ν h ha

end
end SectionConjecture.LogBound.MarkedDraws
