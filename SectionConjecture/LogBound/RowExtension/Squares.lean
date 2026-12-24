import SectionConjecture.LogBound.RowExtension.Start

/-!
# The initial list on the square cloud indices

Section 23.8, with the cloud indices restricted to one class. The
window scores are `exp (shift / t)` at the temperature
`t = weight · tick n` with `tick n = 1 / √(n + 1)`, while the receiver's
column scalars at `p` have valuations in `p ^ ℚ`. Exact agreement of the
two scores at finite cloud index needs `√(n + 1)` rational, so the
cloud is taken along the indices with `n + 1` a perfect square. All
estimates of the original list hold along this smaller filter.
-/

namespace SectionConjecture.LogBound.RowExtension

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
  {w : Box f.π.A (2 * f.π.a) U₀}
  {P : Packet r E D B W t i w.q}
  {d : ℕ} {v : RowLaws.Parameters} {R : Roof qbar Set.univ}

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws

open PriceRows PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite

open RowAssembly PriceBounds
open CostedLists

/-- The cloud indices `n` with `n + 1` a perfect square, along `atTop`. -/
def squareIndices : Filter ℕ := atTop ⊓ 𝓟 {n | IsSquare (n + 1)}

theorem squareIndices_le_atTop : squareIndices ≤ atTop := inf_le_left

theorem eventually_isSquare : ∀ᶠ n in squareIndices, IsSquare (n + 1) :=
  mem_inf_of_right (mem_principal_self _)

instance squareIndices_neBot : squareIndices.NeBot := by
  rw [squareIndices, inf_principal_neBot_iff]
  intro S hS
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hS
  have hle : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_self _
  refine ⟨(N + 1) * (N + 1) - 1, hN _ (by omega), N + 1, ?_⟩
  omega

variable {M : ℕ} (extra : ∀ n, ℕ → Fin M → Entry (P.draw w d v R n))

/-- The first finite list on a packet, restricted to the square cloud
indices. The rows are those of `start`. -/
def startSquares : Cloud w P d v R M :=
  { start extra with keep := fun _ n => IsSquare (n + 1) }

@[simp] theorem startSquares_keep (j n : ℕ) :
    (startSquares extra).keep j n ↔ IsSquare (n + 1) := Iff.rfl

@[simp] theorem startSquares_rows : (startSquares extra).rows = extra := rfl

/-- The checks of the initial list hold along the square cloud indices,
from the same additional estimates as `start_checks`. -/
theorem startSquares_checks [HasFullValueGroup] {pool : Fountain p} {env : Envelope}
    (h : Additional extra pool env) : Checks (startSquares extra) pool env := by
  refine ⟨squareIndices, inferInstance, squareIndices_le_atTop, ?_,
    fun _ => eventually_isSquare, fun j => ⟨?_, fun z => ?_⟩⟩
  · intro j b
    simpa only [startSquares, start, measureReal_empty] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := squareIndices))
  · simpa only [startSquares, start, measureReal_empty] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := squareIndices))
  · obtain ⟨H, hH⟩ := h j z
    exact ⟨H, hH.filter_mono squareIndices_le_atTop⟩

end
end SectionConjecture.LogBound.RowExtension
