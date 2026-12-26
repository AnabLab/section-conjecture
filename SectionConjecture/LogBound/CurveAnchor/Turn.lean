import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-!
# The inertia weight bound for a nilpotent residue

The power kernels in the turn condition of a boundary link are
measured in the Betti marking. Projection of the monodromy filtration
gives the required bound, with index one below the exponent.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open Matrix OAI.NumberTheory.Transcendence MumfordTate.Spec Groups

variable {n y : Type} [DecidableEq n] [Fintype n]

/-- The weight bound in Link.turn, once the inertia and comparison are identified. -/
theorem turnWeight (N T : Matrix n n ℂ) (q : Matrix y n ℂ)
    (W : ℤ → Submodule ℂ (y → ℂ))
    (hW : ∀ i, (mw N i).map q.mulVecLin ≤ W i)
    (hT : ∀ k : ℕ, LinearMap.ker ((T - 1) ^ k).mulVecLin ≤
      LinearMap.ker (N ^ k).mulVecLin) (k : ℕ) :
    (LinearMap.ker ((T - 1) ^ k).mulVecLin).map q.mulVecLin ≤ W ((k : ℤ) - 1) := by
  apply le_trans (Submodule.map_mono (hT k))
  refine le_trans (Submodule.map_mono ?_) (hW _)
  intro x hx
  change N ^ k *ᵥ x = 0 at hx
  cases k with
  | zero => simp at hx; rw [hx]; exact zero_mem _
  | succ k =>
    simpa using (mem_mw (N := N) (j := 0) (k := k) (v := x)
      (a := (↑(k + 1 : ℕ) : ℤ) - 1) (by omega) (by simpa using hx))

/-- A commuting factorization of the logarithm gives the inclusion
of power kernels needed for the weight bound. -/
theorem turnOfFactor (N T R : Matrix n n ℂ) (q : Matrix y n ℂ)
    (W : ℤ → Submodule ℂ (y → ℂ))
    (hW : ∀ i, (mw N i).map q.mulVecLin ≤ W i)
    (hN : N = R * (T - 1)) (hc : Commute R (T - 1)) (k : ℕ) :
    (LinearMap.ker ((T - 1) ^ k).mulVecLin).map q.mulVecLin ≤ W ((k : ℤ) - 1) := by
  refine turnWeight N T q W hW ?_ k
  intro j x hx
  change (T - 1)^j *ᵥ x = 0 at hx
  change N ^ j *ᵥ x = 0
  rw [hN, hc.mul_pow, ← mulVec_mulVec, hx, mulVec_zero]

/-- The logarithm has no constant term. This factorization does
not require a bound on the length of a Jordan block. -/
lemma logFactor (T : GL n ℂ) :
    ∃ R, nilLog T = R * (T.val - 1) ∧ Commute R (T.val - 1) := by
  let c (i : ℕ) := (-1 : ℚ) ^ (i + 1) / i
  refine ⟨∑ i ∈ Finset.range (Fintype.card n), c i • (T.val - 1) ^ (i - 1), ?_, ?_⟩
  · rw [nilLog, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i with
    | zero => simp [c]
    | succ i => rw [smul_mul_assoc, Nat.succ_sub_one, ← pow_succ]
  · exact Commute.sum_left _ _ _ fun i _ =>
      ((Commute.refl _).pow_left (i - 1)).smul_left (c i)

/-- For any nilpotent residue the weight test follows for its
exponential. The sign convention is fixed by the chosen residue. -/
lemma turnOfExp (N : Matrix n n ℂ) (q : Matrix y n ℂ)
    (W : ℤ → Submodule ℂ (y → ℂ))
    (hW : ∀ i, (mw N i).map q.mulVecLin ≤ W i)
    (hn : IsNilpotent N) (k : ℕ) :
    (LinearMap.ker (((nilExp N).val - 1) ^ k).mulVecLin).map q.mulVecLin ≤ W ((k : ℤ) - 1) := by
  obtain ⟨R, he, hc⟩ := logFactor (nilExp N)
  rw [nilLog_nilExp hn] at he
  exact turnOfFactor _ _ R q W hW he hc k

/-- The coinvariant projection is fixed by the exponential of the residue. -/
lemma fixed_exp {N : Matrix n n ℂ} (hn : IsNilpotent N)
    {q : Matrix y n ℂ} (h : q * N = 0) : q * (nilExp N).val = q := by
  obtain ⟨k, hk⟩ := hn
  have hk' : N ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
  rw [nilExp_val ⟨k,hk⟩, IsNilpotent.exp_eq_sum hk', Finset.sum_range_succ',
    Matrix.mul_add, Matrix.mul_sum]
  simp only [Matrix.mul_smul, pow_succ' N, ← Matrix.mul_assoc, h, Matrix.zero_mul,
    smul_zero, Finset.sum_const_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, pow_zero, Matrix.mul_one]

/-- Both conclusions of the turn condition, for a rational Betti
matrix identified after extension of scalars. -/
theorem turn {N : Matrix n n ℂ} (hn : IsNilpotent N)
    {q : Matrix y n ℚ} {T : Matrix n n ℚ}
    (ht : T.map (algebraMap ℚ ℂ) = (nilExp N).val)
    (hq : q.map (algebraMap ℚ ℂ) * N = 0)
    (W : ℤ → Submodule ℂ (y → ℂ))
    (hW : ∀ i, (mw N i).map (q.map (algebraMap ℚ ℂ)).mulVecLin ≤ W i) :
    q * T = q ∧ ∀ k : ℕ, (LinearMap.ker ((T.map (algebraMap ℚ ℂ) - 1) ^ k).mulVecLin).map
      (q.map (algebraMap ℚ ℂ)).mulVecLin ≤ W ((k : ℤ) - 1) := by
  constructor
  · apply Matrix.map_injective (algebraMap ℚ ℂ).injective
    dsimp only
    rw [Matrix.map_mul, ht, fixed_exp hn hq]
  rw [ht]
  exact turnOfExp N _ W hW hn

end SectionConjecture.LogBound.CurveAnchor
