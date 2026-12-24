import SectionConjecture.PartI.SplitRankStatement

/-!
# `τ` kills the sum over a line in the direction of `W` (layer.tex `eq:tausplit`)

Step E of the proof of Proposition 4.4 for `Γ`, `μ'` and `(L, W)` (#1024). In the coordinates of
Proposition 4.4 the first basis vector `e₁` of `L` lies in `W`, and the map `τ` of `eq:tausplit`
sends the point mass at `y ∈ T_{b,n}` to `ζ^{y₁}` at the remaining coordinates of `y`. The
translations by `p^{b−1} W` contain those by `p^{b−1} e₁`, which move only the first coordinate,
by multiples of `p^{b−1}`. So the sum of the point masses over a line `{y + j p^{b−1} e₁ : j < p}`
goes to `ζ^{y₁} Σ_{j<p} ζ^{j p^{b−1}} = ζ^{y₁} Φ_{p^b}(ζ) = 0` ("the sum over the line of this
vector in the average defining `E` vanishes under `τ` by the sum of the `p`-th roots of unity",
`SplitRankStatement.lean`).

* `sum_zeta_pow_mul_eq_zero`: `Σ_{j<p} ζ^{j p^{b−1}} = 0` in `ℤ_p[ζ_{p^b}]`, for `b ≥ 1`.
* `tau_sum_line`: `τ` of the sum of the point masses over a line in the direction `p^{b−1} e₁`
  vanishes.
-/

noncomputable section

namespace SectionConjecture.PartI.SplitRank

open Polynomial

variable (p : ℕ) [Fact p.Prime] {k f b n : ℕ}

/-- **The `p`-th roots of unity sum to zero**: `Σ_{j<p} ζ^{j p^{b−1}} = Φ_{p^b}(ζ) = 0` in
`ℤ_p[ζ_{p^b}]`, for `b ≥ 1`. -/
theorem sum_zeta_pow_mul_eq_zero (hb : 1 ≤ b) :
    ∑ j ∈ Finset.range p, zeta p b ^ (j * p ^ (b - 1)) = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h : aeval (zeta p (c + 1)) (cyclotomic (p ^ (c + 1)) ℤ_[p]) = 0 := by
    rw [zeta, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h2 := congrArg (aeval (zeta p (c + 1)))
    (cyclotomic_prime_pow_eq_geom_sum (R := ℤ_[p]) (n := c) (Fact.out : p.Prime))
  rw [h, map_sum] at h2
  simpa only [map_pow, aeval_X, ← pow_mul, mul_comm, Nat.add_sub_cancel] using h2.symm

/-- `ζ^{m mod p^b} = ζ^m`, since `ζ` has order `p^b`. -/
theorem zeta_pow_mod (m : ℕ) : zeta p b ^ (m % p ^ b) = zeta p b ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m (p ^ b), pow_add, pow_mul,
    (isPrimitiveRoot_zeta p b).pow_eq_one, one_pow, mul_one]

/-- `ζ^{(a + c).val} = ζ^{a.val} ζ^{c.val}` for `a, c ∈ ℤ/p^b`. -/
theorem zeta_pow_val_add (a c : ZMod (p ^ b)) :
    zeta p b ^ (a + c).val = zeta p b ^ a.val * zeta p b ^ c.val := by
  have : NeZero (p ^ b) := ⟨(pow_pos (Fact.out : p.Prime).pos b).ne'⟩
  rw [ZMod.val_add, zeta_pow_mod, pow_add]

/-- **`τ` kills the sum over a line in the direction `p^{b−1} e₁`** (layer.tex `eq:tausplit`):
for `b ≥ 1` and `y ∈ T_{b,n}`, the point masses at `y + j p^{b−1} e₁`, `j < p`, have `τ`-images
summing to `ζ^{y₁} Σ_{j<p} ζ^{j p^{b−1}} = 0` at the remaining coordinates of `y`. -/
theorem tau_sum_line (hb : 1 ≤ b) (y : SplitLevel p k f b n) :
    ∑ j ∈ Finset.range p, tau p k f b n
      (Finsupp.single (y.1 + ((j * p ^ (b - 1) : ℕ) : ZMod (p ^ b)), y.2) 1) = 0 := by
  simp only [tau_single]
  rw [← Finsupp.single_finsetSum]
  convert Finsupp.single_zero y.2 using 2
  simp only [zeta_pow_val_add, ZMod.val_natCast, zeta_pow_mod, ← Finset.mul_sum,
    sum_zeta_pow_mul_eq_zero p hb, mul_zero]

end SectionConjecture.PartI.SplitRank
