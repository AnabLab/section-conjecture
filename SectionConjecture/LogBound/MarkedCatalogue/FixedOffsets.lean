import SectionConjecture.LogBound.MarkedCatalogue.CommonBudget
import SectionConjecture.LogBound.PriceBounds.Cutoffs

/-!
# Fixed offsets for the rational minors and the moving gates

§23.4, trchoice 34–72 and addendum Proposition 44. The coefficient field,
the rows and their variables may all change with the cloud index. A fixed
finite set of rationals covering the scalar minors bounds their total offset
in every such field, without a multiplicity for repeated occurrences.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Arith
open Schanuel.Presentation Schanuel.Pairing Pivot
open scoped Classical BigOperators

variable {L K A : Type} [Field K] [NumberField K] [Fintype A]

/-- Charge each rational coefficient just once over the ground field. -/
def rationalOffset (Q : Finset ℚ) : ℝ :=
  (scalarBudget (fun _ : Unit => (1 : ℕ+)) Q).offset

/-- An upper bound for the row budget uniform in the coefficient field. -/
theorem rowsScalarBudget_offset_le (e : L → ℕ+) (rows : A → RowData L K) (Q : Finset ℚ)
    (h : ∀ i, ratEntries (rows i).u (rows i).v ⊆ Q) :
    (rowsScalarBudget e rows).offset ≤ rationalOffset Q := by
  let f : ℚ ↪ K := ⟨algebraMap ℚ K, (algebraMap ℚ K).injective⟩
  have hs : rowsScalarEntries rows ⊆ Q.map f := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨q, h i ((ratEntries_finite _ _).mem_toFinset.mp hq), rfl⟩
  let t := scalarBudget (fun _ : Unit => (1 : ℕ+)) Q
  refine (rowsScalarBudget e rows).b_summable.tsum_le_tsum (fun v => ?_) t.b_summable
  let c := ∑ q ∈ Q, |Real.log ‖(q : completedAt v)‖|
  have hc (σ : ℚ →+* completedAt v) : t.b v σ = c := by
    simp [t, scalarBudget, c]
  change (𝔼 σ, (rowsScalarBudget e rows).b v σ) ≤ 𝔼 σ, t.b v σ
  simp only [hc, Finset.expect_const Finset.univ_nonempty]
  refine Finset.expect_le Finset.univ_nonempty ?_
  intro σ _
  rw [rowsScalarBudget_b]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans_eq ?_
  rw [Finset.sum_map]
  simp [c, f]

variable {e : L → ℕ+}

theorem offset_merge (s t : GrowthBudget K e) :
    (s.merge t).offset = s.offset + t.offset := by
  simp only [GrowthBudget.offset, GrowthBudget.merge_b, Pi.add_apply, Finset.expect_add_distrib]
  exact (s.b_summable.hasSum.add t.b_summable.hasSum).tsum_eq

theorem slope_merge_le (s t : GrowthBudget K e) (j : L) :
    (s.merge t).slope j ≤ s.slope j + t.slope j := by
  rw [GrowthBudget.slope, GrowthBudget.slope, GrowthBudget.slope,
    ← (s.h_summable j).tsum_add (t.h_summable j)]
  refine ((s.merge t).h_summable j).tsum_le_tsum (fun v => ?_)
    ((s.h_summable j).add (t.h_summable j))
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro σ _
  exact max_le (le_add_of_nonneg_right (t.h_nonneg v σ j))
    (le_add_of_nonneg_left (s.h_nonneg v σ j))

end
end SectionConjecture.LogBound.FullRows

namespace SectionConjecture.LogBound.SignedSamples.MarkedRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot PriceRows FullRows CostedLists PriceBounds

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {k : ℝ} {hk : 2 ≤ k} {b j h o : ℕ} {q : ℝ}
  (B : MarkedRows hk b j h q o)

/-- The cloud-independent data fixing the offset for a prescribed entry.
The two constants bound the fixed moving-gate contribution and the fixed
part of the other gates, respectively. -/
structure Fixed where
  rational : Finset ℚ
  stack : ℕ
  move : ℝ
  other : ℝ

/-- The total offset of this prescription, common to both signs at every label. -/
def Fixed.offset (f : Fixed) : ℝ :=
  2 * rationalOffset f.rational + 5 * (f.move + f.other) + max (2 * Real.log f.stack) 0

/-- The remaining estimates on the physical gates. Separate the moving
contribution (`MovingGates.stored_gate_subst_fixed`) from the scalar transports.
The same pair of orders controls the moving and Taylor contributions. -/
def Parts (f : Fixed) (env : Envelope) (H σ : ℝ) : Prop :=
  (Fintype.card B.L : ℝ) ≤ B.N ∧ B.N ≤ env.F ∧
  B.Z ≤ env.F * (k / k ^ σ) ^ 2 ∧
  B.t = rowsScalarBudget B.e B.rows ∧
  (∀ a, ratEntries (B.rows a).u (B.rows a).v ⊆ f.rational) ∧
  B.R ≤ f.stack ∧
  ∃ (r : ℕ) (_ : 2 ≤ r) (t : Cutoffs k (Flags.Amplitude.dyadic r) b j)
    (s u : GrowthBudget B.K B.e) (g : ℝ) (d : B.L → ℝ),
    B.s = s.merge u ∧
    1 ≤ g ∧ 5 * g ≤ env.C * (1 + Real.log k) ^ env.degree ∧
    s.offset ≤ f.move ∧
    u.offset ≤ f.other + g * (2 ^ t.moving * H + Real.log (2 * 2 ^ t.moving)) +
      g * ((1 + 2 ^ t.taylor) * k) ∧
    (∀ i, 1 ≤ d i) ∧ (∀ i, s.slope i + u.slope i ≤ d i * (g * H)) ∧
    ∀ i, d i * k ^ σ ≤ 5 * g * B.S i

variable {B} {f : Fixed} {env : Envelope} {H σ : ℝ}

theorem Parts.budget (h : B.Parts f env H σ) (hH : 1 ≤ H) :
    B.CommonBudget env f.offset H (k⁻¹ + H / k ^ σ) σ := by
  obtain ⟨hn, hf, hz, ht, hQ, hr, r, hr', t, s, u, g, d, hs, hg, hl, hm, hu,
    hd, hadd, hdepth⟩ := h
  refine commonBudget_of_gates B (C := f.move + f.other) hH hg hn hf hz hl
    (by positivity) (one_le_pow₀ (by norm_num)) (dyadic_paired_le hr')
    t.motion (t.degree hk hg) ?_ ?_ ht hd ?_ hdepth
  · rw [ht, Fixed.offset]
    have hcost := rowsScalarBudget_offset_le B.e B.rows f.rational hQ
    have hlog : Real.log B.R ≤ Real.log f.stack := by
      by_cases h : B.R = 0
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      exact Real.log_le_log (by positivity) (by exact_mod_cast hr)
    gcongr
  · rw [hs, offset_merge]
    linarith only [hm, hu]
  · intro i
    rw [hs]
    exact (slope_merge_le s u i).trans (hadd i)

end
end SectionConjecture.LogBound.SignedSamples.MarkedRows
