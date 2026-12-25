import SectionConjecture.LogBound.ScalarGates.RelativeRun
import SectionConjecture.LogBound.OrderedBounds.Path

/-!
# Bounds for the relative products

Section 23 for the relative gates of `RelativeRun.lean`. Rescaling `D` fresh modes by a value
of log size at most `a` costs `D a` in both directions (`scaleModes_bound`). A relative step
is the port (cost `3 D` times the size of the two centre values, `OrderedBounds.step`)
between two rescalings, so it costs `5 D` times the size (`relStep`): the bound `B^{5D}` for
`B^{3D}`. The two relative products and their inverses satisfy the sum of these costs
(`relProducts`).
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section

open Matrix TorusCovariance
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue
open scoped Classical Kronecker
open Polylogarithm FourierFrames TorusActions
open ScalarGates (modeScale)

variable [UltrametricAbsoluteValue ℂ] {L : Type} [Fintype L] [DecidableEq L]

/-- Rescaling `D` modes by a value of log size at most `a` costs `D a`. -/
theorem scaleModes_bound (D : ℕ) (c : ℂˣ) {a : ℝ} (ha : |Real.log (ν c.val)| ≤ a) :
    Bound (scaleModes (m := L) D c) (D * a) := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  have key : ∀ u : ℂˣ, |Real.log (ν u.val)| ≤ a →
      ∀ k : Fin D, ν ((u : ℂ) ^ (k : ℕ)) ≤ Real.exp (D * a) := by
    intro u hu k
    rw [map_pow]
    have h1 : ν u.val ≤ Real.exp a :=
      (Real.log_le_iff_le_exp (ν.pos u.ne_zero)).mp ((le_abs_self _).trans hu)
    calc ν (u : ℂ) ^ (k : ℕ) ≤ Real.exp a ^ (k : ℕ) := pow_le_pow_left₀ (ν.nonneg _) h1 _
      _ ≤ Real.exp a ^ D := pow_le_pow_right₀ (Real.one_le_exp_iff.mpr ha0) k.2.le
      _ = Real.exp (D * a) := by rw [← Real.exp_nat_mul]
  have hinv : |Real.log (ν ((c⁻¹ : ℂˣ) : ℂ))| ≤ a := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv, abs_neg]
    exact ha
  exact ⟨(EntrywiseNormBound.diagonal _ (Real.exp_pos _).le (key c ha)).kronecker_one,
    (EntrywiseNormBound.diagonal _ (Real.exp_pos _).le (key _ hinv)).kronecker_one⟩

/-- The logarithmic allowance for a relative Taylor step. -/
def relCost (D : ℕ) (x y : ℂˣ) : ℝ := ((5 * D : ℕ) : ℝ) * size x y

variable {N : ℕ} [NeZero N] {s : Shape} {i : s.Q} (p : GL s.Wire (ZMod N) →* Equiv.Perm L)
  (c : s.Code) (D : ℕ) {x y : s.Q → ℂˣ} (A : Route N i x y)

/-- **A relative step costs `5 D` times the size** of the two centre values, for arbitrary
endpoint markings. -/
theorem relStep (hN : ν (N : ℂ) = 1) (hx : Small ν c i x) (hy : Small ν c i y)
    (a : Endpoint N x) (b : Endpoint N y) :
    Bound (A.relPort p ν c D a b) (relCost D (x i) (y i)) := by
  have h1 := scaleModes_bound (L := L) D (y i) (a := size (x i) (y i)) (le_max_right _ _)
  have h2 := scaleModes_bound (L := L) D (x i) (a := size (x i) (y i)) (le_max_left _ _)
  have H := (h1.mul (step p c D A hN hx hy a b)).mul h2.inv
  have e : (D : ℝ) * size (x i) (y i) + cost D (x i) (y i) + D * size (x i) (y i) =
      relCost D (x i) (y i) := by
    simp only [cost, relCost, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [e] at H
  exact H

attribute [local instance] Run.fin Run.dec

variable {o : Vertex s N}

/-- The logarithmic bound of the relative products, computed from the path. -/
def relTotal : {x : Vertex s N} → Ordered ν o x → ℝ
  | _, .start => 0
  | z, .add (x := x) q i _ D _ _ _ _ => relCost D (x.y i) (z.y i) + relTotal q

/-- **The two relative products and both inverses satisfy the same bound.** -/
theorem relProducts (hN : ν (N : ℂ) = 1) {x : Vertex s N} (q : Ordered ν o x) :
    Bound (q.relProducts p).common (relTotal q) ∧ Bound (q.relProducts p).arc (relTotal q) := by
  induction q with
  | start => exact ⟨Bound.one, Bound.one⟩
  | @add x z q i c D A B hx hz ih =>
    exact ⟨(relStep (q.relProducts p).act c D A hN hx hz x.first z.first).mul (ih.1.extended D),
      (relStep (q.relProducts p).act c D B hN hx hz x.second z.second).mul (ih.2.extended D)⟩

end
end SectionConjecture.LogBound.OrderedBounds
