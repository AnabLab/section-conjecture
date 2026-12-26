import SectionConjecture.LogBound.MarkedCatalogue.CommonBudget
import SectionConjecture.LogBound.SignedSamples.ReceiverCap

/-!
# Local prices of the marked lead block

Equation (23.3), Addendum Proposition 44, and the block estimate of §22.3.
The scalar minors cost only a fixed offset. At the finite place there is
no charge for the size of the stack. Five copies of the gate budget pay
the pole at the time variable, whose local slope is zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison VolumeComparison.Puiseux
open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open PriceRows RowMean Scales Volume PriceBounds FullRows

attribute [local instance] primes_fact Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {k a s G count Z : ℝ} {hk : 2 ≤ k} {b j h o : ℕ} {q : ℝ}
  {v : MarkedRows hk b j h q o} {B : Band} {p : Nat.Primes}

/-- Local data at the request embedding, before twisting by any units.
Use the scalar budget of `ofRows`. The size bound and the large scale
condition are those used in the pricing of the lead. -/
structure LeadPrice (v : MarkedRows hk b j h q o) (B : Band) (a s G count Z : ℝ)
    (τ : qbar →+* ℂ_[p.val]) where
  D : ℝ
  T : ℝ
  orders : Orders k b j D T G
  admits : B.admits a s
  size : ∃ (F C u : ℝ) (m : ℕ), Size k s F C m count Z G ∧ Large B k u F C m
  format : v.N ≤ count
  scalar : v.t = rowsScalarBudget v.e v.rows
  time : v.L
  pole : ℝ
  pole_le : 5 * pole ≤ k
  order : (v.s.m time : ℝ) ≤ v.e time * (pole * T)
  zero : v.s.h p (τ.comp v.ι) time = 0
  slopes : ∀ l, l ≠ time → v.s.h p (τ.comp v.ι) l + 1 ≤ G * ordinary B k
  depths : ∀ l, l ≠ time → k ^ s ≤ G * v.S l
  fixed : ℝ
  gate : v.s.b p (τ.comp v.ι) ≤ fixed + G / 5 * (D * ordinary B k + Real.log (2 * D))
  cheap : tick b * (2 * v.t.b p (τ.comp v.ι) + 5 * fixed) ≤ k⁻¹ * signal k j
  W : v.L → ℝ
  rounded : Rounded v.S (k ^ a) k W
  excess : ℝ
  extra : excess ∈ Set.Icc 0 G

namespace LeadPrice

variable {τ : qbar →+* ℂ_[p.val]} (A : v.LeadPrice B a s G count Z τ)

open scoped Classical in
/-- Use the actual depth at the arc, keeping the rounded depths elsewhere. -/
def depthsAt (l : v.L) : ℝ :=
  if l = A.time then v.S A.time / k ^ a + A.excess else A.W l

theorem arcDepth : ArcDepth (units hk b j) v.S A.depthsAt A.time (k ^ a) := by
  constructor
  · simpa only [depthsAt, ite_true] using
      le_add_of_nonneg_right (a := v.S A.time / k ^ a) A.extra.1
  · intro l hl
    rw [depthsAt, ite_eq_right hl]
    exact A.rounded l

theorem excess_le : A.depthsAt A.time - v.S A.time / k ^ a ≤ G := by
  rw [depthsAt, ite_eq_left rfl, add_sub_cancel_left]
  exact A.extra.2

theorem time_order :
    ((v.suite true).s.m A.time : ℝ) / (v.e A.time : ℕ) ≤ k * A.T := by
  change ((blockBudget v.s v.t v.R).m A.time : ℝ) / _ ≤ _
  rw [A.scalar]
  simp only [blockBudget, GrowthBudget.puff_m, GrowthBudget.merge_m, Pi.add_apply,
    GrowthBudget.dilate_m, rowsScalarBudget, scalarBudget, Pi.zero_apply, mul_zero, zero_add,
    Int.cast_mul]
  rw [div_le_iff₀ (by positivity)]
  have hT := A.orders.degree
  calc
    _ ≤ 5 * ((v.e A.time : ℕ) * (A.pole * A.T)) :=
      mul_le_mul_of_nonneg_left A.order (by norm_num)
    _ = 5 * A.pole * A.T * (v.e A.time : ℕ) := by ring
    _ ≤ _ := by gcongr; exact A.pole_le

/-- At a finite place the puff in the block budget vanishes. -/
theorem offset :
    (v.suite true).s.b p (τ.comp v.ι) ≤ 2 * v.t.b p (τ.comp v.ι) + 5 * A.fixed +
      G * (A.D * ordinary B k + Real.log (2 * A.D)) := by
  change (blockBudget v.s v.t v.R).b p (τ.comp v.ι) ≤ _
  simp only [blockBudget, GrowthBudget.puff_b, reduceCtorEq, ite_false, add_zero,
    GrowthBudget.merge_b, Pi.add_apply, GrowthBudget.dilate_b, Nat.cast_ofNat]
  linarith only [A.gate]

theorem time_zero : (v.suite true).s.h p (τ.comp v.ι) A.time = 0 := by
  change (blockBudget v.s v.t v.R).h p (τ.comp v.ι) A.time = 0
  simp [blockBudget, A.scalar, rowsScalarBudget, scalarBudget, A.zero]

theorem axis (l : v.L) (hl : l ≠ A.time) :
    Axis G (ordinary B k) (k ^ s) ((v.suite true).s.h p (τ.comp v.ι) l) (v.S l) := by
  have hk' : 0 < k := by linarith
  refine ⟨by positivity, ?_, A.depths l hl⟩
  change (blockBudget v.s v.t v.R).h p (τ.comp v.ι) l + 1 ≤ _
  simp only [blockBudget, A.scalar, rowsScalarBudget, scalarBudget, GrowthBudget.puff_h,
    GrowthBudget.merge_h, GrowthBudget.dilate_h, Pi.sup_apply, Pi.zero_apply]
  exact (add_le_add (max_le (v.s.h_nonneg p (τ.comp v.ι) l) le_rfl) le_rfl).trans (A.slopes l hl)

include A in
theorem tolerance_lt : 2 * tolerance B k a s G < 1 := by
  obtain ⟨_, _, _, _, hsize, hl⟩ := A.size
  exact (hsize.pointwise hk hl A.admits).1

include A in
theorem allowance_le : RowMean.factor v.N * tolerance B k a s G ≤
    RowMean.factor count * tolerance B k a s G := by
  have hk' : 0 < k := by linarith
  apply mul_le_mul_of_nonneg_right _ (le_trans (by positivity) (step hk A.orders.factor A.admits))
  unfold RowMean.factor
  have hi := invoice_monotone A.format
  linarith only [hi, A.format]

variable [HasFullValueGroup] {r : Roof qbar Set.univ} {box : DenseValueField}
  {L : LocalPriceExtension p.val} {N : ℕ}

/-- One ordinary tuple of the marked variables and the actual scores used
by each compiled window. The slots are in the common receiver list. -/
structure Tuple (A : v.LeadPrice B a s G count Z τ) (box : DenseValueField)
    (L : LocalPriceExtension p.val) (N : ℕ) where
  x : v.L → ℂ_[p.val]
  rad_eq : ∀ l, ‖x l‖ = rad v.e A.depthsAt l
  wind : v.L → ℕ
  slot : v.L → Fin N
  y : ∀ i, (v.suite true).Y i
  w : ∀ i, (v.suite true).C i → ℂ_[p.val]
  nonzero : ∀ i c, w i c ≠ 0
  exactScore : ∀ i, ((v.suite true).T i).Scored (.frost box) (k ^ a * tick b) 0 (L.ι ∘ w i)

namespace Tuple

variable {A} (P : A.Tuple box L N)
  (π : NonarchimedeanPrice ℂ_[p.val] (k ^ a * tick b))

/-- The hub limit on the common torus, in the original order of the marks. -/
def actual (u : UnitGrid.Torus p.val N) (i : Fin (v.suite true).n) : ℝ :=
  letI : Nonempty ((v.suite true).Q i) := ⟨Sum.inl none⟩
  (ReceiverRows.row ((v.suite true).T i) (P.y i) (τ.comp v.ι) (P.w i) P.x P.wind P.slot
    (P.nonzero i) π).limit u

/-- The same cap works on every tuple, even after fixing the embedding and
charge from a successful sample. -/
theorem actual_le [CompleteSpace SpreadDescent]
    (hπ : PeriodBounds.ExactCosts.PriceBounds r.bench p τ π)
    (u : UnitGrid.Torus p.val N) (i : Fin (v.suite true).n) :
    P.actual π u i ≤ cap (v.suite true) r (RowMean.factor count * tolerance B k a s G) i :=
  letI : Nonempty ((v.suite true).Q i) := ⟨Sum.inl none⟩
  receiver_le_cap (v := v.suite true) (t := A.time) (W := A.depthsAt)
    r box L A.admits A.orders A.cheap A.tolerance_lt ⟨τ, π⟩ hπ A.arcDepth A.excess_le
    A.time_order A.time_zero A.axis A.offset A.allowance_le i (P.y i) P.x P.rad_eq
    P.wind P.slot u (P.w i) (P.nonzero i) (P.exactScore i)

end Tuple
end LeadPrice
end
end SectionConjecture.LogBound.SignedSamples.MarkedRows
