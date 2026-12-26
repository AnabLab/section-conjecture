import SectionConjecture.LogBound.FullRows.PositiveAt
import SectionConjecture.LogBound.SignedSamples.LeadGates

/-!
# A positive cap with corrections in the closed disk

Equation (23.3), Proof-InternalSpecialization §§7–8. Passing from the
gate budget to the block budget adds no new pole. Norm equality is
needed at positive poles only. This includes a zero correction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows.LeadPrice

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison VolumeComparison.Puiseux
open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic Classical
open PriceRows RowMean Scales Volume PriceBounds FullRows

attribute [local instance] primes_fact MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {k a s G count Z : ℝ} {hk : 2 ≤ k} {b j h o N : ℕ} {q : ℝ}
  {v : MarkedRows hk b j h q o} {B : Band} {p : Nat.Primes}
  {τ : qbar →+* ℂ_[p.val]} (A : v.LeadPrice B a s G count Z τ)

attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited

variable {x : v.L → ℂ_[p.val]} (hx : Inside v.e v.s.m A.depthsAt x)
  (wind : v.L → ℕ) (slot : v.L → Fin N) (u : UnitGrid.Torus p.val N)

include hx

/-- The whole marked block has exactly the same positive pole locations
as the gates. Twisting preserves both the bounds and the equalities. -/
theorem inside_block [HasFullValueGroup] (L : LocalPriceExtension p.val) :
    Inside v.e (v.suite true).s.m A.depthsAt
      (fun l => glaze L (x l * ReceiverRows.restrict slot u l ^ wind l)) := by
  constructor
  · intro l
    rw [norm_glaze, norm_swirl]
    exact hx.le_rad l
  · intro l hl
    rw [norm_glaze, norm_swirl]
    apply hx.eq_rad
    rw [suite_s, A.scalar] at hl
    simp only [blockBudget, GrowthBudget.puff_m, GrowthBudget.merge_m, Pi.add_apply,
      GrowthBudget.dilate_m, rowsScalarBudget_m, Pi.zero_apply, mul_zero, zero_add] at hl
    omega

/-- Absolute convergence of a carried gate and its inverse when the
evaluation uses the actual correction roots. -/
theorem absolute_inside {I : Type} [Fintype I] [DecidableEq I]
    {g : (Matrix I I (Puiseux v.L v.K))ˣ} (hg : v.s.Carries g) :
    let z := fun l => x l * ReceiverRows.restrict slot u l ^ wind l
    AbsoluteM (τ.comp v.ι) z g.val ∧ AbsoluteM (τ.comp v.ι) z g.inv := by
  apply absoluteM_of_carries _ _ hg (τ.comp v.ι) (fun _ => rfl) _ A.safe
  exact ⟨fun l => (norm_swirl x wind slot u l).trans_le (hx.le_rad l),
    fun l hl => (norm_swirl x wind slot u l).trans (hx.eq_rad l hl)⟩

/-- A compiled window at these roots has the cap of the positive mark.
Use the actual scalar vector of this window and the given receiver
units. -/
theorem positive_inside [HasFullValueGroup] [CompleteSpace SpreadDescent]
    {r : Roof qbar Set.univ} {box : DenseValueField} {L : LocalPriceExtension p.val}
    {π : NonarchimedeanPrice ℂ_[p.val] (k ^ a * tick b)}
    (hπ : ExactCosts.PriceBounds r.bench p τ π) (i : Fin (v.suite true).n) {value : ℝ}
    (hy : (v.rows i).PositiveAt q box L (τ.comp v.ι) x wind slot π u value) :
    value ≤ cap (v.suite true) r (RowMean.factor count * tolerance B k a s G) i := by
  let _ : Nonempty ((v.suite true).Q i) := ⟨Sum.inl none⟩
  obtain ⟨y, w, hn, hs, rfl⟩ := hy
  change (ReceiverRows.row ((v.suite true).T i) y (τ.comp v.ι) w x wind slot hn π).limit u ≤ _
  refine (ReceiverRows.vol_actual ((v.suite true).T i) y (τ.comp v.ι) w x wind slot hn π
    box L u).symm.le.trans ?_
  have hk₀ : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hR : 0 < signal k j := (units hk b j).R_pos
  exact specialized_le (v := v.suite true) (t := A.time) (W := A.depthsAt)
    r box L A.admits A.orders A.cheap A.tolerance_lt ⟨τ, π⟩ hπ A.arcDepth A.excess_le
    A.time_order A.time_zero A.axis A.offset A.allowance_le i
    (A.inside_block hx wind slot u L)
    ⟨hs.nonzero, fun c => (hs.bound c).trans (by positivity)⟩

end
end SectionConjecture.LogBound.SignedSamples.MarkedRows.LeadPrice
