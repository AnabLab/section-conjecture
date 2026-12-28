import SectionConjecture.LogBound.PriceChange.FibrePool

/-!
# One slope bound for a finite family of lifted moving wires

Trchoice 89–104. Pay once per lift and seed. All chart occurrences on
that lift can reuse the same majorant, regardless of the number of
frame choices or repetitions on the receiver tape.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open CompositeHeights (Airy)

/-- Aggregate an inverse-chart charge and a frame charge at each lift.
The constants in the normalized bound are independent of the chosen
family of readings, even when some lifts are unused. -/
theorem lifted_majorant {I : Type} [Fintype I] (C : I → ℝ) (d : I → ℕ)
    (hc : ∀ i, 0 ≤ C i) {k H : ℝ} (hk : 1 ≤ k) (hH : 1 ≤ H)
    (inv frame : I → Airy qbar)
    (cost : ∀ i, Emb.mean qbar (inv i).val + Emb.mean qbar (frame i).val ≤
      C i * (1 + Real.log k) ^ d i * H) :
    ∃ A : Airy qbar, (∀ i v, inv i v + frame i v ≤ A v) ∧
      (Emb.mean qbar A.val + 1) / H ≤
        ((∑ i, C i) + 1) * (1 + Real.log k) ^ (Finset.univ.sup d) := by
  refine ⟨Airy.joint Finset.univ (fun i => inv i + frame i), fun i v => ?_, ?_⟩
  · exact Airy.le_joint Finset.univ (fun i => inv i + frame i) v (Finset.mem_univ i)
  set L : ℝ := 1 + Real.log k with hL
  set D : ℕ := Finset.univ.sup d with hD
  have hL1 : 1 ≤ L := by
    have := Real.log_nonneg hk
    linarith
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  -- the mean of the joint majorant is the sum of the means of the two charges
  have hmean : Emb.mean qbar (Airy.joint Finset.univ (fun i => inv i + frame i)).val =
      ∑ i, (Emb.mean qbar (inv i).val + Emb.mean qbar (frame i).val) := by
    change Emb.mean qbar (fun v => ∑ i, ((inv i).val v + (frame i).val v)) = _
    rw [Emb.mean_sum Finset.univ (fun i v => (inv i).val v + (frame i).val v)]
    exact Finset.sum_congr rfl fun i _ => Emb.mean_add (inv i).val (frame i).val
  -- every degree is at most the supremum degree, and the base is at least one
  have hpow (i : I) : L ^ d i ≤ L ^ D :=
    pow_le_pow_right₀ hL1 (Finset.le_sup (Finset.mem_univ i))
  have hLD : 1 ≤ L ^ D := one_le_pow₀ hL1
  rw [div_le_iff₀ hH0, hmean]
  calc ∑ i, (Emb.mean qbar (inv i).val + Emb.mean qbar (frame i).val) + 1
      ≤ ∑ i, C i * L ^ D * H + L ^ D * H := by
        refine add_le_add (Finset.sum_le_sum fun i _ => (cost i).trans ?_) ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow i) (hc i)) hH0.le
        · exact one_le_mul_of_one_le_of_one_le hLD hH
    _ = ((∑ i, C i) + 1) * L ^ D * H := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring

end SectionConjecture.LogBound.MovingGates
