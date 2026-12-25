import SectionConjecture.LogBound.MarkedCatalogue.Prescribed
import SectionConjecture.LogBound.PriceBounds.Slopes

/-!
# Price bounds for a prescribed block

For the common comparisons of §23.4–5 (trchoice.tex 38–69, 165–206 and addendum
Proposition 44), the sign changes the mark but neither the coefficient budget
nor the depths. Charge the scalar entries twice, the gates five times, and the
stack of at most `R` rows by the archimedean offset `2 log R`.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open scoped Classical

variable {L K A : Type} [Field K] [NumberField K] [Fintype A]

/-- The rational coefficients of the scalar minors of the rows (22.3), viewed in
their common number field. Repeated entries contribute only once. -/
def rowsScalarEntries (rows : A → RowData L K) : Finset K :=
  Finset.univ.biUnion fun i ↦
    (ratEntries_finite (rows i).u (rows i).v).toFinset.map
      ⟨algebraMap ℚ K, (algebraMap ℚ K).injective⟩

/-- A common scalar budget for a finite catalogue of full rows (22.3). The
finite coefficients contribute offsets, with zero poles and ramp slopes. -/
def rowsScalarBudget (e : L → ℕ+) (rows : A → RowData L K) : GrowthBudget K e :=
  scalarBudget e (rowsScalarEntries rows)

/-- The offset of the common scalar budget is the sum of the coefficient costs
at the chosen embedding. -/
theorem rowsScalarBudget_b (e : L → ℕ+) (rows : A → RowData L K) (w : Option Nat.Primes)
    (σ : K →+* Arith.completedAt w) :
    (rowsScalarBudget e rows).b w σ = ∑ x ∈ rowsScalarEntries rows, |Real.log ‖σ x‖| := rfl

/-- The common scalar budget has zero pole orders. -/
@[simp] theorem rowsScalarBudget_m (e : L → ℕ+) (rows : A → RowData L K) :
    (rowsScalarBudget e rows).m = 0 := rfl

/-- The common scalar budget has zero slopes at every place. -/
@[simp] theorem rowsScalarBudget_h (e : L → ℕ+) (rows : A → RowData L K) (w : Option Nat.Primes)
    (σ : K →+* Arith.completedAt w) :
    (rowsScalarBudget e rows).h w σ = 0 := rfl

/-- At every embedding, the common scalar budget bounds the rational entries
of each row. -/
theorem rat_rowsScalarBudget (e : L → ℕ+) (rows : A → RowData L K) (i : A) :
    ∀ x ∈ ratEntries (rows i).u (rows i).v, ∀ w (σ : K →+* Arith.completedAt w),
      ‖σ (algebraMap ℚ K x)‖ ≤ Real.exp ((rowsScalarBudget e rows).b w σ) := by
  intro x hx w σ
  apply norm_le_exp_scalarBudget e (S := rowsScalarEntries rows) ?_ w σ
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_map_of_mem _
    ((ratEntries_finite (rows i).u (rows i).v).mem_toFinset.mpr hx)⟩

variable [Fintype L]

/-- The common scalar budget contributes no pole loss to a row test. -/
@[simp] theorem rowsScalarBudget_pit (e : L → ℕ+) (rows : A → RowData L K) (S : L → ℝ) :
    (rowsScalarBudget e rows).pit S = 0 :=
  pit_scalarBudget (rowsScalarEntries rows) S

/-- The individual bounds from `marked_bounded` give both signed bounds required
by `SignedSamples.MarkedRows.bounded`. The two signs have identical requirements,
and the common scalar budget leaves the pole bound unchanged. -/
theorem rows_mark_bounded {e : L → ℕ+} {d : Level} {N : ℝ} {S : L → ℝ}
    {s : GrowthBudget K e} {q : ℝ} {R : ℕ} (rows : A → RowData L K)
    (hrows : ∀ i, ((rows i).mark false q).Bounded d N S s
      (rowScalarBudget K e (rows i).u (rows i).v) R) :
    ∀ (ε : Bool) (i : A), ((rows i).mark ε q).Bounded d N S s (rowsScalarBudget e rows) R := by
  intro ε i
  have hi := hrows i
  refine { hi with rat := rat_rowsScalarBudget e rows i, pit := ?_ }
  rw [rowsScalarBudget_pit, mul_zero, zero_add]
  simpa only [rowScalarBudget, pit_scalarBudget, mul_zero, zero_add] using hi.pit

end

end SectionConjecture.LogBound.FullRows

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open scoped BigOperators

namespace FullRows

variable {L K : Type} [Field K] [NumberField K] {e : L → ℕ+}

/-- The block of §22.3 uses the pointwise maximum of the two slopes. Integrating gives
an upper bound by the sum of their separate means. -/
theorem slope_blockBudget_le (s t : GrowthBudget K e) (R : ℕ) (i : L) :
    (blockBudget s t R).slope i ≤ s.slope i + t.slope i := by
  rw [GrowthBudget.slope, GrowthBudget.slope, GrowthBudget.slope,
    ← (s.h_summable i).tsum_add (t.h_summable i)]
  refine (blockBudget s t R).h_summable i |>.tsum_le_tsum (fun v => ?_)
    ((s.h_summable i).add (t.h_summable i))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  simp only [blockBudget, GrowthBudget.puff_h, GrowthBudget.merge_h, GrowthBudget.dilate_h,
    Pi.sup_apply]
  exact max_le (le_add_of_nonneg_left (s.h_nonneg v σ i))
    (le_add_of_nonneg_right (t.h_nonneg v σ i))

/-- The rational scalars in the marked row contribute only to the offset (§23.2). -/
@[simp] theorem slope_scalarBudget (A : Finset K) (i : L) :
    (scalarBudget e A).slope i = 0 := by
  simp [GrowthBudget.slope, scalarBudget]

/-- The common axis rate of (23.1). The source slopes are given at the original scale
of each axis. A depth multiplier `d i` pays for the same multiplier in the slopes,
including the reindexing allowed by Supplement 1, Proposition 4. -/
theorem block_axes_of_reindex (s t : GrowthBudget K e) (R : ℕ)
    {k H G σ : ℝ} (hk : 0 < k) {S d X Y : L → ℝ}
    (hd : ∀ i, 1 ≤ d i)
    (hs : ∀ i, s.slope i ≤ d i * X i)
    (ht : ∀ i, t.slope i ≤ d i * Y i)
    (hH : ∀ i, X i + Y i + 1 ≤ G * H)
    (hS : ∀ i, d i * k ^ σ ≤ G * S i) :
    ∀ i, PriceBounds.Accepts G (k⁻¹ + H / k ^ σ) ((blockBudget s t R).slope i) (S i) := by
  intro i
  have hp := zero_lt_one.trans_le (hd i)
  have ha : PriceBounds.Accepts G (k⁻¹ + H / k ^ σ) (X i + Y i) (S i / d i) := by
    refine ⟨H, k ^ σ, ⟨Real.rpow_pos_of_pos hk _, hH i, ?_⟩, ?_⟩
    · rw [← mul_div_assoc, le_div_iff₀ hp]
      exact (mul_comm _ _).le.trans (hS i)
    · exact le_add_of_nonneg_left (inv_nonneg.mpr hk.le)
  have hv : (blockBudget s t R).slope i ≤ d i * (X i + Y i) :=
    (slope_blockBudget_le s t R i).trans ((add_le_add (hs i) (ht i)).trans_eq (mul_add ..).symm)
  simpa only [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne'] using ha.reindex (hd i) hv

/-- At the common rate of (23.1), the common height pays the moving slope, the
scalar slope, and the convolution allowance. The moving estimate uses the smaller
height power from §23.2. -/
theorem block_common_axes_of_reindex (s t : GrowthBudget K e) (R : ℕ)
    {k H₀ G σ τ a C₁ C₂ : ℝ} (hk : 1 ≤ k) (h₀ : 0 ≤ H₀)
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hC₁ : 0 ≤ C₁) (hG : C₁ + C₂ + 1 ≤ G)
    {S d : L → ℝ} (hd : ∀ i, 1 ≤ d i)
    (hs : ∀ i, s.slope i ≤ d i * (C₁ * (k ^ τ * H₀)))
    (ht : ∀ i, t.slope i ≤ d i * (C₂ * (k ^ (2 * τ) * H₀ + k ^ (6 * a))))
    (hS : ∀ i, d i * k ^ σ ≤ G * S i) :
    ∀ i, PriceBounds.Accepts G
        (k⁻¹ + (k ^ (2 * τ) * H₀ + k ^ (6 * a)) / k ^ σ)
        ((blockBudget s t R).slope i) (S i) := by
  let H := k ^ (2 * τ) * H₀ + k ^ (6 * a)
  have hH : 1 ≤ H :=
    (Real.one_le_rpow hk (by positivity : 0 ≤ 6 * a)).trans
      (le_add_of_nonneg_left (by positivity))
  have hm : k ^ τ * H₀ ≤ H :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk (by linarith)) h₀).trans
      (le_add_of_nonneg_right (by positivity))
  refine block_axes_of_reindex s t R (zero_lt_one.trans_le hk) hd hs ht (fun _ => ?_) hS
  calc
    C₁ * (k ^ τ * H₀) + C₂ * H + 1 ≤ C₁ * H + C₂ * H + H := by gcongr
    _ = (C₁ + C₂ + 1) * H := by ring
    _ ≤ G * H := mul_le_mul_of_nonneg_right hG (zero_le_one.trans hH)

end FullRows

end

end SectionConjecture.LogBound

namespace SectionConjecture.LogBound.FullRows

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open scoped BigOperators

variable {L K : Type} [Field K] [NumberField K] {e : L → ℕ+}

/-- The exact constant charged by the two dilations, merge and final stacking of
the block (§23.4). Only the archimedean summand pays the stacking cost. -/
theorem offset_blockBudget (s t : GrowthBudget K e) (R : ℕ) :
    (blockBudget s t R).offset =
      2 * t.offset + 5 * s.offset + max (2 * Real.log R) 0 := by
  let c := 2 * Real.log R
  let h := (t.dilate 2).merge (s.dilate 5)
  have he : (h.puff c).offset = h.offset + max c 0 := by
    simp only [GrowthBudget.offset, GrowthBudget.puff_b, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty]
    exact (h.b_summable.hasSum.add (hasSum_ite_eq _ _)).tsum_eq
  refine he.trans (congrArg (· + max c 0) ?_)
  simp only [h, GrowthBudget.offset, GrowthBudget.merge_b, Pi.add_apply,
    GrowthBudget.dilate_b, Finset.expect_add_distrib, ← Finset.mul_expect,
    Nat.cast_ofNat]
  exact ((t.b_summable.hasSum.mul_left 2).add (s.b_summable.hasSum.mul_left 5)).tsum_eq

end SectionConjecture.LogBound.FullRows

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PriceRows FullRows CostedLists PriceBounds

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h : ℕ} {q : ℝ} {o : ℕ} (B : MarkedRows hk b j h q o)

/-- Common pricing data before forming either of the two suites of §23.8. The
offset `M` can depend on the chosen field and the replica. The growth controlled by
the moving and Taylor orders must be paid for separately (addendum Proposition 44). -/
def CommonBudget (env : Envelope) (M H rate σ : ℝ) : Prop :=
  (Fintype.card B.L : ℝ) ≤ B.N ∧
  ∃ G D T C : ℝ,
    Size κ σ env.F env.C env.degree B.N B.Z G ∧ Orders κ b j D T G ∧
    2 * B.t.offset + 5 * C + max (2 * Real.log B.R) 0 ≤ M ∧
    B.s.offset ≤ C + G / 5 * (D * H + Real.log (2 * D)) + G / 5 * ((1 + T) * κ) ∧
    ∀ i, Accepts G rate ((blockBudget B.s B.t B.R).slope i) (B.S i)

/-- Both signs of the same block fit the same price envelope. The offset
calculation uses the coefficients of the full row (22.3). -/
theorem bounded_suite {env : Envelope} {M H rate σ : ℝ}
    (hc : B.CommonBudget env M H rate σ) (ε : Bool) :
    Bounded (B.suite ε) σ env.F env.C env.degree M H rate := by
  obtain ⟨hn, G, D, T, C, hz, ho, hc, hs, ha⟩ := hc
  refine ⟨G, hz, hn, ⟨D, T, ho, ?_⟩, ha⟩
  change (blockBudget B.s B.t B.R).offset ≤ _
  rw [offset_blockBudget]
  linarith only [hc, hs]

end SectionConjecture.LogBound.SignedSamples.MarkedRows

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation PriceRows FullRows CostedLists PriceBounds

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h : ℕ} {q : ℝ} {o : ℕ}

/-- Make the block from one application of `FullRows.marked_bounded` per row at
one sign. The rational entries of (22.3) share a single offset at both signs. -/
def ofRows {L K : Type} [Fintype L] [Field K] [NumberField K]
    (e : L → ℕ+) (ι : K →+* qbar) (S : L → ℝ) (N Z : ℝ) (one : 1 ≤ Z)
    (s : GrowthBudget K e) (R : ℕ) (pos : 0 < h) (rows : Fin h → RowData L K)
    (hrows : ∀ i, ((rows i).mark false q).Bounded (units hk b j) N S s
      (rowScalarBudget K e (rows i).u (rows i).v) R)
    (slot : L ↪ Fin o) (wind : L → ℕ+) (shift : L → Circle) : MarkedRows hk b j h q o where
  L := L
  K := K
  e := e
  ι := ι
  S := S
  N := N
  Z := Z
  one := one
  s := s
  t := rowsScalarBudget e rows
  R := R
  pos := pos
  rows := rows
  bounded := rows_mark_bounded rows hrows
  slot := slot
  wind := wind
  shift := shift

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

/-- Sufficient estimates at the original radii for the common price of a block
(§23.4–5, addendum Proposition 44). The offset includes the scalar entries,
and the depth multiplier is the one in trchoice.tex 165–206. -/
theorem commonBudget_of_gates (B : MarkedRows hk b j h q o)
    {env : Envelope} {M H σ g C D T ε : ℝ} (hH : 1 ≤ H) (hg : 1 ≤ g)
    (hN : (Fintype.card B.L : ℝ) ≤ B.N) (hf : B.N ≤ env.F)
    (hz : B.Z ≤ env.F * (κ / κ ^ σ) ^ 2)
    (hlog : 5 * g ≤ env.C * (1 + Real.log κ) ^ env.degree)
    (hD : 0 ≤ D) (hT : 1 ≤ T) (he : ε ≤ 1)
    (hmov : temperature b j * D ≤ 2 * ε * Real.sqrt (Real.log κ))
    (htay : temperature b j * T ≤ 5 * g * (κ * Real.sqrt (Real.log κ)) / κ ^ 9)
    (hfixed : 2 * B.t.offset + 5 * C + max (2 * Real.log B.R) 0 ≤ M)
    (hoff : B.s.offset ≤ C + g * (D * H + Real.log (2 * D)) + g * ((1 + T) * κ))
    (ht : B.t = rowsScalarBudget B.e B.rows)
    {d : B.L → ℝ} (hd : ∀ i, 1 ≤ d i)
    (hs : ∀ i, B.s.slope i ≤ d i * (g * H))
    (hdepth : ∀ i, d i * κ ^ σ ≤ 5 * g * B.S i) :
    B.CommonBudget env M H (κ⁻¹ + H / κ ^ σ) σ := by
  have hG : 1 ≤ 5 * g := by linarith
  refine ⟨hN, 5 * g, D, T, C, ⟨(Nat.cast_nonneg _).trans hN, hf,
    zero_le_one.trans B.one, hz, zero_le_one.trans hG, hlog⟩,
    Orders.of_raw hk hG hD hT he hmov htay, hfixed, ?_, ?_⟩
  · rwa [mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
  have ht' (i : B.L) : B.t.slope i ≤ d i * 0 := by
    rw [ht]
    simp [rowsScalarBudget]
  refine block_axes_of_reindex B.s B.t B.R (by linarith : 0 < κ)
    hd hs ht' (fun i ↦ ?_) hdepth
  nlinarith only [hH, hg, mul_le_mul_of_nonneg_right hg (zero_le_one.trans hH)]

end

end SectionConjecture.LogBound.SignedSamples.MarkedRows
