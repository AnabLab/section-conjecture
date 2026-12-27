module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.CompositeRecipe
public import OAI.NumberTheory.Transcendence.MatrixApprox.RankErr
public import OAI.NumberTheory.Transcendence.VolumeComparison.OperatorNorm
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariationProof

/-!
# Paired complex evaluations of a bounded matrix recipe

The finite matrix estimate for the phase comparison in Appendix A, trcal 62–63
and addendum Proposition 20 (erratum A-5).
Both coordinates follow the same recipe. Its rank loss depends only on the depth
and the leaf loss, including for tensor products with unequal index types.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace SectionConjecture.LogBound.MovingGates.ArchTransfer

open OAI.NumberTheory.Transcendence MatrixApprox PeriodBounds HodgeBounds CompositeHeights Real
open scoped Matrix.Norms.L2Operator Kronecker

/-- A single elementary matrix at two arguments. The residual E has small norm
and the difference minus E has small relative rank. -/
def pairedLeaves (H D s K : ℝ) : Leaves (ℂ × ℂ) :=
  fun {X} _ _ M =>
    let A := M.map (RingHom.fst ℂ ℂ)
    let B := M.map (RingHom.snd ℂ ℂ)
    ‖A‖ ≤ exp (H * D) ∧ ‖B‖ ≤ exp (H * D) ∧
      ∃ E : Matrix X X ℂ, RankErr s (B - A) E ∧ ‖E‖ ≤ exp (-K * D)

private lemma paired_norm {H D s K : ℝ} (hH : 0 ≤ H) (hD : 1 ≤ D)
    {l : ℕ} {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X (ℂ × ℂ)}
    (h : Knot (pairedLeaves H D s K) l M) :
    ‖M.map (RingHom.fst ℂ ℂ)‖ ≤ exp ((H + 1) * 2 ^ l * D) ∧
      ‖M.map (RingHom.snd ℂ ℂ)‖ ≤ exp ((H + 1) * 2 ^ l * D) := by
  let B (n : ℕ) : ℝ := (H + 1) * 2 ^ n * D
  have pow_ge_one (n : ℕ) : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have seed_le (n : ℕ) : H * D ≤ B n := by
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hD)
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (pow_ge_one n))
  have b_ge_one (n : ℕ) : 1 ≤ B n :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [hH]) (pow_ge_one n)) hD
  have exp_ge_one (n : ℕ) : 1 ≤ exp (B n) := one_le_exp (zero_le_one.trans (b_ge_one n))
  have exp_succ (n : ℕ) : exp (B (n + 1)) = exp (B n) * exp (B n) := by
    rw [← exp_add]
    congr 1
    simp only [B, pow_succ]
    ring
  have exp_mono_succ (n : ℕ) : exp (B n) ≤ exp (B (n + 1)) := by
    rw [exp_succ]
    exact le_mul_of_one_le_right (exp_pos _).le (exp_ge_one n)
  have exp_add_le (n : ℕ) : exp (B n) + exp (B n) ≤ exp (B (n + 1)) := by
    have ht : 2 ≤ exp (B n) :=
      (show 2 ≤ B n + 1 by linarith only [b_ge_one n]).trans (add_one_le_exp _)
    rw [← two_mul, exp_succ]
    exact mul_le_mul_of_nonneg_right ht (exp_pos _).le
  have projection (φ : ℂ × ℂ →+* ℂ)
      (hseed : ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {A : Matrix Y Y (ℂ × ℂ)},
        pairedLeaves H D s K A → ‖A.map φ‖ ≤ exp (H * D)) :
      ‖M.map φ‖ ≤ exp (B l) := by
    induction h with
    | seed ha => exact (hseed ha).trans (exp_le_exp.mpr (seed_le _))
    | perm g =>
      rw [Equiv.pmat_map]
      exact (Equiv.norm_pmat_le g).trans (exp_ge_one _)
    | single i j =>
      rw [Matrix.map_single, map_one, Matrix.l2_opNorm_single, norm_one]
      exact exp_ge_one _
    | zero =>
      rw [Matrix.map_zero _ (map_zero φ), norm_zero]
      exact (exp_pos _).le
    | neg _ ih =>
      rw [Matrix.map_neg _ (map_neg φ), norm_neg]
      exact ih.trans (exp_mono_succ _)
    | add _ _ ih ig =>
      rw [Matrix.map_add _ (map_add φ)]
      exact (norm_add_le ..).trans ((add_le_add ih ig).trans (exp_add_le _))
    | mul _ _ ih ig =>
      rw [Matrix.map_mul, exp_succ]
      exact (Matrix.l2_opNorm_mul ..).trans
        (mul_le_mul ih ig (norm_nonneg _) (exp_pos _).le)
    | kron _ _ ih ig =>
      rw [MatrixApprox.map_kronecker, exp_succ]
      exact (Matrix.l2_opNorm_kronecker_le ..).trans
        (mul_le_mul ih ig (norm_nonneg _) (exp_pos _).le)
    | @reindex _ _ _ _ _ _ _ A e _ ih =>
      change ‖(A.map φ).reindex e e‖ ≤ _
      rw [Matrix.l2_opNorm_reindex]
      exact ih.trans (exp_mono_succ _)
  exact ⟨projection _ (fun h => h.1), projection _ (fun h => h.2.1)⟩

open Jet.Clear in
private lemma projected_loss {H D s K : ℝ} (hH : 0 ≤ H) (hD : 1 ≤ D) (hs : 0 ≤ s)
    {l d : ℕ} {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X (ℂ × ℂ)}
    (h : Knot (pairedLeaves H D s K) d M) (hd : d ≤ l) :
    Loss (2 ^ d * s) (-K * D + d * ((H + 1) * 2 ^ l * D + 1))
      (M.map (RingHom.snd ℂ ℂ) - M.map (RingHom.fst ℂ ℂ)) := by
  let b := (H + 1) * 2 ^ l * D
  have hb : 0 ≤ b := by unfold b; positivity
  have r (i : ℕ) : 0 ≤ 2 ^ i * s := by positivity
  have twice (i : ℕ) : 2 ^ (i + 1) * s = 2 ^ i * s + 2 ^ i * s := by ring
  have step (i : ℕ) : -K * D + ((i + 1 : ℕ) : ℝ) * (b + 1) =
      -K * D + (i : ℝ) * (b + 1) + b + 1 := by push_cast; ring
  change Loss _ (-K * D + d * (b + 1)) _
  induction h with
  | @seed _ _ _ _ A ha =>
    have e : Loss s (-K * D) (A.map (RingHom.snd ℂ ℂ) - A.map (RingHom.fst ℂ ℂ)) :=
      ha.2.2
    exact e.mono (le_mul_of_one_le_left hs (one_le_pow₀ one_le_two))
      (le_add_of_nonneg_right (by positivity))
  | perm =>
    rw [Equiv.pmat_map, Equiv.pmat_map, sub_self]
    exact .zero (r _)
  | single =>
    rw [Matrix.map_single, Matrix.map_single, map_one, map_one, sub_self]
    exact .zero (r _)
  | zero =>
    rw [Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), sub_self]
    exact .zero (r _)
  | @neg i _ _ _ _ _ ih =>
    rw [Matrix.map_neg _ (map_neg _), Matrix.map_neg _ (map_neg _), ← neg_sub', twice, step]
    exact (ih (Nat.le_of_succ_le hd)).neg.mono
      (le_add_of_nonneg_right (r i)) (by linarith only [hb])
  | reindex p _ ih =>
    rw [twice, step]
    exact ((ih (Nat.le_of_succ_le hd)).reindex p).mono (le_add_of_nonneg_right (r _))
      (by linarith only [hb])
  | add _ _ i j =>
    have le := Nat.le_of_succ_le hd
    rw [twice, step, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _),
      add_sub_add_comm]
    exact ((i le).add (j le)).mono le_rfl (by linarith only [hb])
  | mul hA hB i j =>
    have le := Nat.le_of_succ_le hd
    have hu := (paired_norm hH hD (hA.mono le)).1
    have hv := (paired_norm hH hD (hB.mono le)).2
    rw [twice, step, Matrix.map_mul, Matrix.map_mul]
    convert ((i le).mul_right hv).add ((j le).mul_left hu) using 1
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  | kron hA hB i j =>
    have le := Nat.le_of_succ_le hd
    have hu := (paired_norm hH hD (hA.mono le)).1
    have hv := (paired_norm hH hD (hB.mono le)).2
    rw [twice, step, MatrixApprox.map_kronecker, MatrixApprox.map_kronecker]
    convert ((i le).kron_right hv).add ((j le).kron_left hu) using 1
    ext
    simp
    ring

/-- Uniform bounds for both projections of one depth-l recipe and their difference. -/
theorem paired_knot {H D s K : ℝ} (hH : 0 ≤ H) (hD : 1 ≤ D) (hs : 0 ≤ s)
    {l : ℕ} {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X (ℂ × ℂ)}
    (h : Knot (pairedLeaves H D s K) l M) :
    let A := M.map (RingHom.fst ℂ ℂ)
    let B := M.map (RingHom.snd ℂ ℂ)
    let C := (H + 1) * 2 ^ l
    ‖A‖ ≤ exp (C * D) ∧ ‖B‖ ≤ exp (C * D) ∧
      ∃ E : Matrix X X ℂ, RankErr (2 ^ l * s) (B - A) E ∧
        ‖E‖ ≤ exp (-K * D + l * (C * D + 1)) := by
  obtain ⟨ha, hb⟩ := paired_norm hH hD h
  exact ⟨ha, hb, projected_loss hH hD hs h le_rfl⟩

end SectionConjecture.LogBound.MovingGates.ArchTransfer
