import SectionConjecture.LogBound.EndpointFlags.Gates
import SectionConjecture.LogBound.TerminalFrames.Aligned

/-!
# Ordered scalar runs for the marked receiver

In `trwindow.tex`, lines 314–358, the two calculations start with the same roots
and use the same scalar parameters at each step. Only one coordinate varies.
The two sets of auxiliary roots can therefore be made stationary separately.
We keep the given roots at the junction with the terminal correction.

Only the first `n` steps are used. A positive cutoff at each step keeps the label
space nonempty, and the cost is the sum over these steps with their original centres.
-/

namespace SectionConjecture.LogBound.EndpointFlags

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open OAI.NumberTheory.Transcendence.PadicSchanuel
open MarkedWires TorusCovariance TerminalFrames LocalWeights
open UltrametricAbsoluteValue
open scoped Classical

variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

/-- The vertices of the two calculations, including the shared start and the
prescribed junction. The codes and cutoffs can differ from step to step. -/
structure ScalarRun (b : RegisterMatch.Layout Z S I d₀) (K : Region)
    (C : b.shape.Code) (i : S.Q) where
  final : Correction C i K.len
  aligned : final.Aligned
  common : TorusActions.Endpoint (2 ^ K.len) final.start
  n : ℕ
  x : ℕ → Vertex b.shape (2 ^ K.len)
  initial : (x 0).first = (x 0).second
  junction : x n = b.vertex common final.reference.left
  axis : ℕ → b.shape.Q
  code : ℕ → b.shape.Code
  D : ℕ → ℕ+
  fixed : ∀ j < n, ∀ a, a ≠ axis j → (x j).y a = (x (j + 1)).y a
  left : ∀ j < n, TorusCovariance.Small ν (code j) (axis j) (x j).y
  right : ∀ j < n, TorusCovariance.Small ν (code j) (axis j) (x (j + 1)).y

namespace ScalarRun

attribute [local instance] TorusCovariance.Run.fin

variable (r : ScalarRun b K C i)

/-- Append steps in chronological order, arranging stationary roots at both markings. -/
def stepsTo : (j : ℕ) → j ≤ r.n → Ordered ν (r.x 0) (r.x j)
  | 0, _ => .start
  | j + 1, hj => (stepsTo j (Nat.le_of_succ_le hj)).step (r.x (j + 1))
      (r.axis j) (r.code j) (r.D j) (r.fixed j hj) (r.left j hj) (r.right j hj)

/-- The contribution of a single step, before scaling by the cloud parameter. -/
def charge (j : ℕ) : ℝ :=
  OrderedBounds.cost (r.D j) ((r.x j).y (r.axis j)) ((r.x (j + 1)).y (r.axis j))

theorem total_stepsTo (j : ℕ) (hj : j ≤ r.n) :
    OrderedBounds.total (r.stepsTo j hj) = ∑ k ∈ Finset.range j, r.charge k := by
  induction j with
  | zero => simp [stepsTo, OrderedBounds.total]
  | succ j ih =>
    rw [stepsTo, Ordered.step, OrderedBounds.total, ih, Finset.sum_range_succ, add_comm]
    rfl

private theorem live_stepsTo (J : FI) (j : ℕ) (hj : j ≤ r.n) :
    Nonempty ((r.stepsTo j hj).products (act b J.α K)).labels := by
  induction j with
  | zero =>
    change Nonempty (Ambient b J.α K)
    infer_instance
  | succ j ih =>
    obtain ⟨a⟩ := ih (Nat.le_of_succ_le hj)
    exact ⟨⟨⟨0, (r.D j).2⟩, a⟩⟩

private theorem at_junction (J : FI) {z : Vertex b.shape (2 ^ K.len)} (h : r.x r.n = z) :
    let q : Ordered ν (r.x 0) z := h ▸ r.stepsTo r.n le_rfl
    Nonempty (q.products (act b J.α K)).labels ∧
      OrderedBounds.total q = ∑ j ∈ Finset.range r.n, r.charge j := by
  subst z
  exact ⟨r.live_stepsTo J r.n le_rfl, r.total_stepsTo r.n le_rfl⟩

/-- The labels after `j` steps: one block of each step cutoff on the ambient register. -/
theorem card_stepsTo (J : FI) (j : ℕ) (hj : j ≤ r.n) :
    Fintype.card ((r.stepsTo j hj).products (act b J.α K)).labels =
      (∏ k ∈ Finset.range j, (r.D k : ℕ)) * Fintype.card (Ambient b J.α K) := by
  induction j with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, one_mul]; rfl
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_comm _ ((r.D j : ℕ)), mul_assoc, ← ih (Nat.le_of_succ_le hj)]
    exact (Fintype.card_prod _ _).trans (by rw [Fintype.card_fin])

private theorem card_junction (J : FI) {z : Vertex b.shape (2 ^ K.len)} (h : r.x r.n = z) :
    Fintype.card ((h ▸ r.stepsTo r.n le_rfl : Ordered ν (r.x 0) z).products
      (act b J.α K)).labels =
      (∏ k ∈ Finset.range r.n, (r.D k : ℕ)) * Fintype.card (Ambient b J.α K) := by
  subst z
  exact r.card_stepsTo J r.n le_rfl

/-- The shared calculation with any prescribed set of positions. -/
def shared (J : FI) : Shared b K C i where
  positions := J
  final := r.final
  common := r.common
  start := r.x 0
  initial := r.initial
  steps := r.junction ▸ r.stepsTo r.n le_rfl
  live := (r.at_junction J r.junction).1

theorem total_shared (J : FI) :
    OrderedBounds.total (r.shared J).steps = ∑ j ∈ Finset.range r.n, r.charge j :=
  (r.at_junction J r.junction).2

open Schanuel Schanuel.Presentation Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

/-- The labels of the shared calculation: the step cutoffs on the ambient register. -/
theorem card_shared (J : FI) :
    Fintype.card (r.shared J).run.labels =
      (∏ k ∈ Finset.range r.n, (r.D k : ℕ)) * Fintype.card (Ambient b J.α K) :=
  r.card_junction J r.junction

variable (a : ℕ → ScalarRun b K C i) (τ : ℕ → ℕ) (l : ℕ) (first second : ℕ → ℕ+)

/-- Use the pages at the specified level as the position sets, independently
of the cutoff of either terminal transport. -/
def cloud : Cloud b K C i ℕ where
  data k := (a k).shared (FI.of (Fin (pageLen (fun j => (τ j).succ) l k)))
  first := first
  second := second

theorem pages (k : ℕ) :
    Fintype.card ((cloud a τ l first second).data k).positions.α =
      pageLen (fun j => (τ j).succ) l k :=
  Fintype.card_fin _

theorem cloud_aligned (k : ℕ) :
    ((cloud a τ l first second).data k).final.Aligned :=
  (a k).aligned

theorem cloud_cost (k : ℕ) :
    (cloud a τ l first second).cost k = ∑ j ∈ Finset.range (a k).n, (a k).charge j :=
  (a k).total_shared _

/-- The estimates are only required eventually on one cloud. The list length,
scaled Taylor cutoffs and logarithmic sizes may have separate bounds. -/
theorem fits {W : ValuedEnvironment ℕ} {N : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : ∀ᶠ k in W.U, (a k).n ≤ N)
    (hd : ∀ᶠ k in W.U, ∀ j < (a k).n, W.t k * ((a k).D j : ℝ) ≤ A)
    (hc : ∀ᶠ k in W.U, ∀ j < (a k).n,
      OrderedBounds.size (((a k).x j).y ((a k).axis j))
        (((a k).x (j + 1)).y ((a k).axis j)) ≤ B) :
    OrderedBounds.Fits W (cloud a τ l first second).cost := by
  refine ⟨N * (3 * A * B), ?_⟩
  filter_upwards [hn, hd, hc] with k hkn hkd hkc
  rw [cloud_cost, Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range (a k).n, (3 * A * B) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [charge, OrderedBounds.cost, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_left_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hkd j hj') (by norm_num : (0 : ℝ) ≤ 3)) hB)
      apply mul_le_mul_of_nonneg_left (hkc j hj')
      have := W.t_pos k
      positivity
    _ = ((a k).n : ℝ) * (3 * A * B) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) (by positivity)

end ScalarRun

end
end SectionConjecture.LogBound.EndpointFlags
