import SectionConjecture.LogBound.InternalSheets.Sheets
import SectionConjecture.LogBound.Scored.Control
import SectionConjecture.LogBound.ScoredTrace.Family

/-!
# Uniform control of the negative rows

Lemma 22.4 (`lem:fixed5`), proof of (b). Every block of the negative row (22.3) is
`V_{J,i}⁻¹ (C_J⁻¹ C)_{il} V_l` or `(C_J⁻¹)_{i,o} V_{J,i}⁻¹ Π`, times its score and the wire
product. So its norm is bounded by the norms of the gates, their inverses and the
projections (from (20.2)), the score and the norm of the wire product, times one constant
`coef A C` of the fixed rational matrices. That constant depends on the two terms only, so
the bounds are uniform over the finite product of lifts, markings and windows. The least
pivot score is bounded by the same bound on the scores. The remaining hypotheses of
`Scored.Program.Control` concern only the temperature, the dimension, the sites and the
format (`Format`).

At the end, marked charts with these bounds at their centres give the single holomorphic
family `ScoredTrace.Family` of the internal readings, and the raw lists of negative volumes
are its readings (`Charts.reads`).
-/

open Matrix

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Scored Stack Pivot Trace
open scoped Classical

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}

section Op

variable {Y Z : Type} [Fintype Y] [Fintype Z] {M : Matrix Y Z ℂ} {a : ℝ}

theorem op_smul (h : Op M a) (c : ℂ) : Op (c • M) (‖c‖ * a) :=
  ⟨mul_nonneg (norm_nonneg c) h.1, fun u => by
    rw [Matrix.smul_mulVec, eu_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2 u) (norm_nonneg c)⟩

theorem op_zero (ha : 0 ≤ a) : Op (0 : Matrix Y Z ℂ) a :=
  ⟨ha, fun u => by
    rw [Matrix.zero_mulVec, eu_zero]
    exact mul_nonneg ha (eu_nonneg u)⟩

end Op

/-- The scalar frame of the two terms over `ℂ`, before any gate. -/
abbrev frame (A C : Branch α) : Frame ℂ (Window.Rows A C) (A.L ⊕ C.L) :=
  (A.operands C).map (Rat.castHom ℂ)

/-- One constant for the fixed rational matrices `C_J⁻¹` and `C`. It depends only on the
two terms. -/
def coef (A C : Branch α) : ℝ :=
  ∑ i, ∑ k, ‖(frame A C).Q.inv i k‖ * (1 + ∑ l, ‖(frame A C).A k l‖)

private theorem one_le_row (k : Window.Rows A C) : 1 ≤ 1 + ∑ l, ‖(frame A C).A k l‖ :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem coef_row (i : Window.Rows A C) :
    ∑ k, ‖(frame A C).Q.inv i k‖ * (1 + ∑ l, ‖(frame A C).A k l‖) ≤ coef A C :=
  Finset.single_le_sum
    (f := fun i => ∑ k, ‖(frame A C).Q.inv i k‖ * (1 + ∑ l, ‖(frame A C).A k l‖))
    (fun _ _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (norm_nonneg _) (zero_le_one.trans (one_le_row k)))
    (Finset.mem_univ i)

/-- The logarithm of the score of a column: the shift of a leaf, or a baseline floor,
divided by the temperature. -/
def shift (T : Window B t A C) (j : Window.Cols A C) : ℝ :=
  Sum.elim (fun l => (Window.labels A C l).2) T.floor j / t

theorem norm_scores (T : Window B t A C) (j : Window.Cols A C) :
    ‖T.scores j‖ = Real.exp (shift T j) := by
  rw [Window.scores, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rfl

section Point

variable (T : Window B t A C) {Γ : ℝ} (hΓ : 0 ≤ Γ) (hV : ∀ l, Op (T.gates l).val Γ)
  (hVi : ∀ l, Op (T.gates l).inv Γ) (hP : ∀ b, Op (T.P b) Γ)
include hΓ hV hVi hP

/-- Each block of the reduced negative matrix, before its score, has norm at most
`coef A C * Γ ^ 2`. -/
theorem reduced_op (i : Window.Rows A C) (j : Window.Cols A C) :
    Op (T.minor.internal (Stack.fills (index A C) T.P) i j) (coef A C * Γ ^ 2) := by
  have hq (k : Window.Rows A C) :
      Op (T.minor.Q.inv i k) (‖(frame A C).Q.inv i k‖ * Γ) := by
    rw [show T.minor.Q.inv i k = (frame A C).Q.inv i k •
      (T.gates ((frame A C).j i)).inv from Frame.inverse _ _ i k]
    exact op_smul (hVi _) _
  rcases j with l | b
  · rw [Frame.internal, Matrix.fromCols_apply_inl, Matrix.mul_apply]
    have ht : ∀ k ∈ Finset.univ, Op (T.minor.Q.inv i k * T.minor.A k l)
        (‖(frame A C).Q.inv i k‖ * Γ * (‖(frame A C).A k l‖ * Γ)) := fun k _ =>
      (hq k).mul (op_smul (hV l) ((frame A C).A k l))
    refine (Op.sum _ ht).mono ?_
    have he : ∑ k, ‖(frame A C).Q.inv i k‖ * Γ * (‖(frame A C).A k l‖ * Γ) =
        (∑ k, ‖(frame A C).Q.inv i k‖ * ‖(frame A C).A k l‖) * Γ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [he]
    refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum fun k _ => ?_) (coef_row i))
      (sq_nonneg Γ)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (Finset.single_le_sum (f := fun l => ‖(frame A C).A k l‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one)
  · rw [Frame.internal, Matrix.fromCols_apply_inr, Matrix.mul_apply]
    have hd (k : Window.Rows A C) : Op (Stack.fills (index A C) T.P k b) Γ := by
      cases hk : (index A C).symm k with
      | inl a =>
        have he : Stack.fills (index A C) T.P k b = 0 := by
          rw [Stack.fills, Matrix.of_apply, hk]
          rfl
        rw [he]
        exact op_zero hΓ
      | inr c =>
        have he : Stack.fills (index A C) T.P k b = if c = b then T.P c else 0 := by
          rw [Stack.fills, Matrix.of_apply, hk]
          exact Matrix.diagonal_apply _ _ _
        rw [he]
        split_ifs
        · exact hP c
        · exact op_zero hΓ
    have ht : ∀ k ∈ Finset.univ, Op (T.minor.Q.inv i k * Stack.fills (index A C) T.P k b)
        (‖(frame A C).Q.inv i k‖ * Γ * Γ) := fun k _ => (hq k).mul (hd k)
    refine (Op.sum _ ht).mono ?_
    have he : ∑ k, ‖(frame A C).Q.inv i k‖ * Γ * Γ =
        (∑ k, ‖(frame A C).Q.inv i k‖) * Γ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [he]
    refine mul_le_mul_of_nonneg_right (le_trans (Finset.sum_le_sum fun k _ => ?_) (coef_row i))
      (sq_nonneg Γ)
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_row k)

/-- Each scored block of the negative row has norm at most
`coef A C * Γ ^ 2 * (exp σ * ω)`, if the scores are at most `exp σ` and the wire product
has norm at most `ω`. -/
theorem entry_op {ω σ : ℝ} (hW : Op B.W.gen.mat ω) (hσ : ∀ j, shift T j ≤ σ)
    (i : Window.Rows A C) (j : Window.Cols A C) :
    Op (T.internal.A i j) (coef A C * Γ ^ 2 * (Real.exp σ * ω)) := by
  rw [internal_A]
  refine (reduced_op T hΓ hV hVi hP i j).mul ((op_smul hW (T.scores j)).mono ?_)
  rw [norm_scores]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hσ j)) hW.1

end Point

/-- The hypotheses of Lemma 22.4 that concern neither the gates nor the scores: the
temperature, the dimension, the heights and number of the cloud sites, and the format of
the terms. They are the same for all lifts, markings and windows. -/
structure Format (B : Bank X) (I J : Type) [Fintype I] [Fintype J] (b : VolumeData)
    (k R E : ℝ) : Prop where
  scale : 1 ≤ k
  size : 0 ≤ E
  small : b.t * k ≤ R
  dim : (b.t * k) ^ 2 * Real.log (Fintype.card X) ≤ R ^ 2 * E
  height : ∀ y ∈ B.sites, |y| ≤ E * (b.t * k)
  flags : B.sites.card * Real.log (Fintype.card J) ≤ E
  blocks : Real.log (Fintype.card I * (Fintype.card J : ℝ)) ≤ E

/-- The bounds on the gates, projections, wire product and scores at one point, with
constants `Γ`, `ω`, `σ` that the manuscript keeps uniform. -/
structure Bounds (T : Window B t A C) (Γ ω σ : ℝ) : Prop where
  nonneg : 0 ≤ Γ
  gates : ∀ l, Op (T.gates l).val Γ
  inv : ∀ l, Op (T.gates l).inv Γ
  proj : ∀ b, Op (T.P b) Γ
  wire : Op B.W.gen.mat ω
  scores : ∀ j, |shift T j| ≤ σ

/-- `Scored.Program.Control` for the negative row, from the bounds at that point. The
norms enter through `coef A C * Γ ^ 2 * (exp σ * ω)`, and the least pivot score through
`σ`. -/
theorem control [Nonempty X] {T : Window B t A C} {b : VolumeData} {k R E Γ ω σ : ℝ}
    (hf : Format B (Window.Rows A C) (Window.Cols A C) b k R E) (hb : Bounds T Γ ω σ)
    (hn : coef A C * Γ ^ 2 * (Real.exp σ * ω) ≤ Real.exp (R * E / b.t))
    (hl : b.t * σ ≤ R * E) : T.internal.Control b k R E where
  scale := hf.scale
  size := hf.size
  small := hf.small
  dim := hf.dim
  height := hf.height
  flags := hf.flags
  blocks := hf.blocks
  norm i j := (entry_op T hb.nonneg hb.gates hb.inv hb.proj hb.wire
    (fun j => (abs_le.mp (hb.scores j)).2) i j).mono hn
  least i := by
    change -(R * E) ≤ b.t * Real.log ‖T.scores (.inl (T.minor.j i))‖
    rw [norm_scores, Real.log_exp]
    have h₁ := (abs_le.mp (hb.scores (.inl (T.minor.j i)))).1
    nlinarith [b.tpos]

namespace Charts

variable {g : ℕ} {ι : Type} {Λ : Trace.Basis g} {S : Set (Space g)}

/-- The control field of `ScoredTrace.Family`: the bounds are needed only at the centre
of each chart, with the same constants for all charts and indices. -/
theorem ctrl [Nonempty X] (T : Charts B t A C ι Λ S) {b : VolumeData} {k R E Γ ω σ : ℝ}
    (hf : Format B (Window.Rows A C) (Window.Cols A C) b k R E)
    (hb : ∀ (a : S) i, Bounds (T.W a i a) Γ ω σ)
    (hn : coef A C * Γ ^ 2 * (Real.exp σ * ω) ≤ Real.exp (R * E / b.t))
    (hl : b.t * σ ≤ R * E) :
    ∀ x, ∀ i, ((T.sheets.F x i).P x).Control b k R E :=
  fun x i => control hf (hb x i) hn hl

variable {r : TraceRows.Region g} {L R M : ℝ} {n : ℕ}

/-- The single holomorphic family of the internal readings, for the arc and the common
evaluations alike. -/
def family [Nonempty X] (T : Charts B t A C (Fin n) r.B {x | x ∈ r.U ∧ r.b x < L})
    (price : VolumeData) (k E : ℝ) (hR : 0 < R) (cost : 3 * E + E ^ 3 ≤ M)
    (ctrl : ∀ x, ∀ i, ((T.sheets.F x i).P x).Control price k R E) :
    ScoredTrace.Family r L R M n where
  X := X
  I := Window.Rows A C
  J := Window.Cols A C
  bank := B
  T := T.sheets
  price := price
  radius := hR
  k := k
  E := E
  cost := cost
  ctrl := ctrl

/-- A list of negative volumes over the full index, numbered in any order, is a reading
of that family at any point of the chart. -/
theorem reads [Nonempty X] {T : Charts B t A C (Fin n) r.B {x | x ∈ r.U ∧ r.b x < L}}
    {price : VolumeData} {k E : ℝ} {hR : 0 < R} {cost : 3 * E + E ^ 3 ≤ M}
    {ctrl : ∀ x, ∀ i, ((T.sheets.F x i).P x).Control price k R E}
    {a : {x | x ∈ r.U ∧ r.b x < L}} {x : Space g} (hx : x ∈ T.V a) (e : Equiv.Perm (Fin n))
    {u : Fin n → ℝ} (hu : ∀ i, u i = (T.W a (e i) x).internal.gen.vol price) :
    (T.family price k E hR cost ctrl).Reads x u :=
  ⟨a, e, hx, hu⟩

end Charts

end
end SectionConjecture.LogBound.InternalSheets
