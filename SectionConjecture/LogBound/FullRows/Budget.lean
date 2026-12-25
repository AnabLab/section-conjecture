import SectionConjecture.LogBound.FullRows.Row
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ProductBudget

/-!
# A common coefficient budget for the blocks of the full row

Lemma 22.2 (`lem:pivot`), (22.3) (`eq:actionmatrix`), and
manuscript/trchoice.tex §23.1, item 4: the blocks of the reduced full row
are bounded sums and products of gates, their inverses, rational matrices
of fixed format, permutations and projections, so they have a common
coefficient estimate by the convolution rule.

The rules used, on top of the convolution rule `GrowthBudget.Full.mul`:

* a sum over a finite set costs the logarithm of its size at infinity
  (`full_sum`, from the sum bound `bulk_sum`);
* negation is free (`full_neg`);
* a scalar factor merges its own scalar budget (`full_C_smul`,
  `full_algebraMap_smul`);
* a product of block matrices merges the budgets of the two factors and
  pays the logarithm of the inner size (`full_mul_apply`), and nothing if
  the left factor is diagonal (`full_diagonal_mul_apply`).

For the full row (`row_full`) the leaf gates and the last gates carry a
budget `s`, the projection `qProj` and the two fills are `s.Full`, and the
rational entries of the two scalar minors (`ratEntries`) are bounded by a
scalar budget `t`. All blocks of both signs then satisfy
`((t.dilate 2).merge (s.dilate 5)).puff (2 * log n)`, where `n` is the
number of stacked row blocks.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot Matrix
open scoped Classical

section Rules

variable {J K X Y : Type} [Field K] [NumberField K] [Fintype J] [Fintype X] [Fintype Y]
  {e : J → ℕ+} {s t : GrowthBudget K e}

/-- Sum rule: a sum of `s.Full` matrices over a finite set `T` is full for
`s` with the extra offset `log |T|` at infinity. -/
theorem full_sum {ι : Type*} (T : Finset ι) {A : ι → Matrix X Y (Puiseux J K)}
    (hA : ∀ a ∈ T, s.Full (A a)) : (s.puff (Real.log T.card)).Full (∑ a ∈ T, A a) := by
  refine ⟨pole_sum fun a ha => (hA a ha).pole, fun w σ =>
    bulk_sum (fun a ha => (hA a ha).bulk w σ) (fun hw => ?_) (fun hw => ?_)⟩
  · subst hw
    rw [GrowthBudget.puff_b, ite_eq_left rfl, Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases Nat.eq_zero_or_pos T.card with h | h
    · rw [h, Nat.cast_zero]
      exact (Real.exp_pos _).le
    · calc (T.card : ℝ) = Real.exp (Real.log T.card) :=
            (Real.exp_log (by exact_mod_cast h)).symm
        _ ≤ _ := Real.exp_le_exp.mpr (le_max_left _ _)
  · rw [GrowthBudget.puff_b, ite_eq_right hw, add_zero]

/-- Negation keeps the budget. -/
theorem full_neg {N : Matrix X Y (Puiseux J K)} (hN : s.Full N) : s.Full (-N) := by
  have hc (i : J → ℤ) : coeffM (-N) i = -coeffM N i := rfl
  refine ⟨fun i hi => hN.pole i (by rwa [hc, neg_ne_zero] at hi), fun w σ =>
    (hN.bulk w σ).mono_cost le_rfl fun i => le_of_eq ?_⟩
  unfold fiberCost
  rw [hc, Matrix.map_neg _ (map_neg σ), opNorm_neg]

/-- A constant scalar factor `C r` merges a scalar budget `t` bounding `r` at
all embeddings. -/
theorem full_C_smul [DecidableEq X] {r : K}
    (hr : ∀ w (σ : K →+* Arith.completedAt w), ‖σ r‖ ≤ Real.exp (t.b w σ))
    {N : Matrix X Y (Puiseux J K)} (hN : s.Full N) :
    (t.merge s).Full ((HahnSeries.C r : Puiseux J K) • N) := by
  have hC : (HahnSeries.C r : Puiseux J K) • N =
      (diagonal fun _ : X => r).map HahnSeries.C * N := by
    rw [diagonal_map (map_zero _), smul_eq_diagonal_mul]
  rw [hC]
  refine (GrowthBudget.full_C fun w σ => ?_).mul hN
  rw [diagonal_map (map_zero σ), ← smul_one_eq_diagonal, opNorm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (opNorm_one_le w)).trans (hr w σ)

/-- A rational scalar factor merges a scalar budget `t` bounding it at all
embeddings. -/
theorem full_algebraMap_smul [DecidableEq X] {q : ℚ}
    (hq : ∀ w (σ : K →+* Arith.completedAt w), ‖σ (algebraMap ℚ K q)‖ ≤ Real.exp (t.b w σ))
    {N : Matrix X Y (Puiseux J K)} (hN : s.Full N) :
    (t.merge s).Full (algebraMap ℚ (Puiseux J K) q • N) := by
  rw [HahnSeries.algebraMap_apply]
  exact full_C_smul hq hN

/-- Product rule for block matrices: if all blocks of `P` are `s.Full` and all
blocks of `A` are `t.Full`, then every block of `P * A` is full for the merged
budget, with the extra offset `log` of the inner size at infinity. -/
theorem full_mul_apply {I I' J' : Type} [Fintype I']
    {P : Matrix I I' (Matrix X X (Puiseux J K))} {A : Matrix I' J' (Matrix X X (Puiseux J K))}
    (hP : ∀ i k, s.Full (P i k)) (hA : ∀ k j, t.Full (A k j)) (i : I) (j : J') :
    ((s.merge t).puff (Real.log (Fintype.card I'))).Full ((P * A) i j) := by
  have h := full_sum Finset.univ fun k (_ : k ∈ Finset.univ) => (hP i k).mul (hA k j)
  rw [Finset.card_univ] at h
  rw [Matrix.mul_apply]
  exact h

/-- Product rule for a diagonal block matrix on the left: no sum occurs, so
the budgets merge without extra offset. -/
theorem full_diagonal_mul_apply {I J' : Type} [Fintype I] [DecidableEq I]
    {d : I → Matrix X X (Puiseux J K)} {N : Matrix I J' (Matrix X X (Puiseux J K))}
    (hd : ∀ i, s.Full (d i)) (hN : ∀ i j, t.Full (N i j)) (i : I) (j : J') :
    (s.merge t).Full ((diagonal d * N) i j) := by
  rw [diagonal_mul]
  exact (hd i).mul (hN i j)

end Rules

section Row

variable {M : PortLayout} {L K α : Type} [Field K] [NumberField K] [Fintype L]
  {e : L → ℕ+} {u v : Term α}

variable (u v) in
/-- The rational entries of the two scalar minors chosen once over `ℚ`: the
entries of the stacked scalar matrix and of the inverse of its pivot minor
(Lemma 22.2, proof). This is a finite set. -/
def ratEntries : Set ℚ :=
  {x | (∃ i j, ((Branch.compile u).operands (Branch.compile v)).A i j = x) ∨
    ∃ i k, ((Branch.compile u).operands (Branch.compile v)).Q.inv i k = x}

/-- The blocks of the full row (22.3) have a common coefficient budget
(manuscript/trchoice.tex §23.1, item 4).

Assume that the leaf gates and the last gates carry the budget `s` (with
their inverses), that `qProj` and the two fills are `s.Full`, and that the
rational entries of the two scalar minors are bounded by the scalar budget
`t` at all embeddings. Then for both signs `ε` every block of the reduced
full row is full for
`((t.dilate 2).merge (s.dilate 5)).puff (2 * log n)`,
`n` the number of stacked row blocks: the original columns are
`Q⁻¹ (C ⊗ 1) V`, two rational factors and two gate factors with one sum, and
the fill columns are `Q⁻¹ H⁻¹ G⁻¹ H D`, one rational factor and at most five
factors carrying `s`, with two sums (`H` is diagonal). -/
theorem row_full (s t : GrowthBudget K e) (gate : α → (Block M L K)ˣ) (L₁ L₂ : (Block M L K)ˣ)
    (qProj fill₁ fill₂ : Block M L K) (ε : Bool) {Y : Finset ℝ} (hY : Y.Nonempty)
    (score : Cols u v ⊕ Fills → ℝ) (hgate : ∀ a, s.Carries (gate a)) (hL₁ : s.Carries L₁)
    (hL₂ : s.Carries L₂) (hq : s.Full qProj) (hf₁ : s.Full fill₁) (hf₂ : s.Full fill₂)
    (ht : ∀ x ∈ ratEntries u v, ∀ w (σ : K →+* Arith.completedAt w),
      ‖σ (algebraMap ℚ K x)‖ ≤ Real.exp (t.b w σ))
    (i : Rows u v) (c : Cols u v ⊕ Fills) :
    (((t.dilate 2).merge (s.dilate 5)).puff (2 * Real.log (Fintype.card (Rows u v)))).Full
      ((row u v gate L₁ L₂ qProj fill₁ fill₂ ε hY score).block i c) := by
  have hl : 0 ≤ Real.log (Fintype.card (Rows u v)) := Real.log_natCast_nonneg _
  have hV : ∀ c : Cols u v, s.Carries (leafGates gate c) := by
    rintro (l | l) <;> exact hgate _
  have hH : ∀ r : Rows u v, s.Carries
      (Sum.elim (Option.elim · L₁ fun _ => 1) (Option.elim · L₂ fun _ => 1) r :
        (Block M L K)ˣ) := by
    rintro ((_ | _) | (_ | _))
    exacts [hL₁, s.carries_one, hL₂, s.carries_one]
  have hD : ∀ r b, s.Full (fills u v fill₁ fill₂ r b) := by
    rintro ((_ | _) | (_ | _)) (_ | _)
    all_goals first | exact hf₁ | exact hf₂ | exact s.full_zero
  have hG : ∀ r r', s.Full ((shearOf u v ε qProj).inv r r') := by
    intro r r'
    cases ε
    · change s.Full ((1 : Matrix (Rows u v) (Rows u v) (Block M L K)) r r')
      rw [Matrix.one_apply]
      split_ifs
      exacts [s.full_one, s.full_zero]
    · change s.Full
        ((1 + single out₁ out₂ (-qProj) : Matrix (Rows u v) (Rows u v) (Block M L K)) r r')
      by_cases h : out₁ = r ∧ out₂ = r'
      · obtain ⟨rfl, rfl⟩ := h
        rw [Matrix.add_apply, single_apply_same, Matrix.one_apply_ne out₁_ne_out₂, zero_add]
        exact full_neg hq
      · rw [Matrix.add_apply, single_apply_of_ne (h := h), add_zero, Matrix.one_apply]
        split_ifs
        exacts [s.full_one, s.full_zero]
  have hQ : ∀ i k, (t.merge s).Full ((frame u v gate).Q.inv i k) := fun i k => by
    have h := Frame.inverse (((Branch.compile u).operands (Branch.compile v)).map
      (algebraMap ℚ (Puiseux L K))) (leafGates gate) i k
    change (t.merge s).Full (((((Branch.compile u).operands (Branch.compile v)).map
      (algebraMap ℚ (Puiseux L K))).gated (leafGates gate)).Q.inv i k)
    rw [h]
    exact full_algebraMap_smul (q := ((Branch.compile u).operands (Branch.compile v)).Q.inv i k)
      (ht _ (Or.inr ⟨i, k, rfl⟩)) (hV _).2
  have hA : ∀ k j, (t.merge s).Full ((frame u v gate).A k j) := fun k j =>
    full_algebraMap_smul (q := ((Branch.compile u).operands (Branch.compile v)).A k j)
      (ht _ (Or.inl ⟨k, j, rfl⟩)) (hV j).1
  rw [row, test_block]
  rcases c with j | b
  on_goal 1 =>
    rw [Frame.reduced, fromCols_apply_inl]
    refine (full_mul_apply hQ hA i j).up ?_
  on_goal 2 =>
    rw [Frame.reduced, fromCols_apply_inr]
    have h1 := full_diagonal_mul_apply (fun r => (hH r).1) hD
    have h2 := full_mul_apply hG h1
    have h3 := full_diagonal_mul_apply (fun r => (hH r).2) h2
    refine (full_mul_apply hQ h3 i b).up ?_
  all_goals
    refine GrowthBudget.le_iff.mpr ⟨fun x => ?_, fun w σ => ?_, fun w σ x => ?_⟩
    · have hs : (0 : ℤ) ≤ s.m x := s.m_nonneg x
      have ht' : (0 : ℤ) ≤ t.m x := t.m_nonneg x
      simp only [GrowthBudget.puff_m, GrowthBudget.merge_m, GrowthBudget.dilate_m, Pi.add_apply]
      push_cast
      linarith
    · have hs := s.b_nonneg w σ
      have ht' := t.b_nonneg w σ
      simp only [GrowthBudget.puff_b, GrowthBudget.merge_b, GrowthBudget.dilate_b, Pi.add_apply,
        Nat.cast_ofNat]
      split_ifs
      · rw [max_eq_left hl, max_eq_left (by positivity)]
        linarith
      · linarith
    · simp only [GrowthBudget.puff_h, GrowthBudget.merge_h, GrowthBudget.dilate_h, Pi.sup_apply]
      simp

end Row

end
end SectionConjecture.LogBound.FullRows
