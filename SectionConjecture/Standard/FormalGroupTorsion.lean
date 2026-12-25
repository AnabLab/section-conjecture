import SectionConjecture.PartI.LocalPointTopology
import SectionConjecture.AbelianVarieties.Local.Orbit
import Mathlib.NumberTheory.Padics.Complex

/-!
# Small chart balls of `A(ℂ_p)`: contraction by `p` and torsion quotient

The torsion of `A(ℂ_p)/U` for open subgroups `U` (`Standard.exists_pos_nsmul_mem_of_isOpen`)
has two steps, as in the proof for formal groups.

* On the chart ball where a scaled law controls all multiples, `n • x` has coordinates within
  `‖n‖ * r` of the origin (`AV.Local.Law.scaled`). So powers of `p` move every point of that
  ball into every neighbourhood of `0` (`ScaledLaw.exists_forall_mul_pow_nsmul_mem_chartBall`).
  This is proved here.
* For one scaled law, every point of `A(ℂ_p)` has a positive multiple in that ball
  (`Standard.exists_scaledLaw_forall_exists_pos_nsmul_mem_chartBall`), the standard result
  left open.
-/

namespace SectionConjecture

open SAV

namespace AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L] [IsUltrametricDist L]
  {G : AbVar k} {O : OriginChart G} {s : Finset O.R}

/-- **Powers of `p` contract the small chart ball of a scaled law.** If the coordinates of `x`
are within `min F.radius F.D⁻¹` of the origin, then for some `j` every multiple
`(m * p ^ j) • x` lies in the chart ball of radius `ε`, since the coordinates of `n • x` are
within `‖n‖ * r` of the origin (`Law.scaled`). -/
theorem ScaledLaw.exists_forall_mul_pow_nsmul_mem_chartBall (F : ScaledLaw O L s)
    {x : O.R →ₐ[k] L} (hx : Near s (O.atZero L) x (min F.radius F.D⁻¹)) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ m : ℕ, (m * F.prime ^ j) • O.toChart.point x ∈ chartBall O s L ε := by
  set r := min F.radius F.D⁻¹
  have hr0 : 0 ≤ r := le_min F.pos.le (inv_nonneg.mpr F.positive.le)
  have hd : F.D * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) F.positive.le).trans
      (mul_inv_cancel₀ F.positive.ne').le
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < r + 1)) F.hv
  refine ⟨j, fun m => ?_⟩
  obtain ⟨y, hy, hnear, -⟩ := F.toLaw.scaled F.hp F.hv F.positive.le F.bound hr0
    (min_le_left _ _) hd hx (m * F.prime ^ j)
  refine ⟨y, hy, hnear.mono ?_⟩
  have hn : ‖((m * F.prime ^ j : ℕ) : L)‖ ≤ ‖(F.prime : L)‖ ^ j := by
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one L m)
  calc ‖((m * F.prime ^ j : ℕ) : L)‖ * r ≤ ε / (r + 1) * r :=
        mul_le_mul_of_nonneg_right (hn.trans hj.le) hr0
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

end

end AV.Local

namespace Standard

open AV AV.Local

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **Standard result.** Let `A` be an abelian variety over a number field `k`, with
`k → ℂ_p`, and `O` an origin chart with generators `s` of its coordinate ring. Some scaled
quadratic law `F` for `O` over `ℂ_p` has the following property: every point of `A(ℂ_p)` has a
positive multiple in the chart ball of radius `min F.radius F.D⁻¹`. One law is asked for, and
so one fixed ball: on it `F` controls all multiples, `n • x` having coordinates of size
`≤ ‖n‖ * r` (`Law.scaled`), and these points play the role of the points of the formal group of
`A`. So `A(ℂ_p)` is torsion modulo one fixed small ball; the passage to every open subgroup is
the contraction `ScaledLaw.exists_forall_mul_pow_nsmul_mem_chartBall`.

Any scaled law is a witness, by Yu. G. Zarhin, *p-adic abelian integrals and commutative Lie
groups*, J. Math. Sci. 81 (1996), §1, Example 3 (arXiv alg-geom/9603006): for every open
subgroup `U` of `A(ℂ_p)` the quotient `A(ℂ_p)/U` is torsion; apply it to the single open
subgroup `U = symBall O s ℂ_p (min F.radius F.D⁻¹)`, which lies in the ball. Zarhin attributes
it to R. F. Coleman, *Reciprocity laws on curves*, Compositio Math. 72 (1989), 205–235, with a
proof based on Raynaud's uniformization (M. Raynaud, *Variétés abéliennes et géométrie rigide*,
Actes ICM Nice 1970, Tome 1, 473–477). For good reduction it says that the image `Ã(𝔽̄_p)` of
the reduction map, whose kernel is the formal group, is torsion.

Here `k` is a number field, as in all uses (`EmbCp.exists_logarithm` for Theorem 5.1), and then
uniformization is not needed: the statement follows from density and compactness. First,
`A(ℚ̄_p)` is dense in `A(ℂ_p)`. Near a point of `A(ℂ_p)` the smooth `A` is étale over affine
space, and by Hensel's lemma the algebraic points of affine space near its image lift to
algebraic points of `A` near it (the `p`-adic implicit function theorem). Second, a point
`Q ∈ A(ℚ̄_p)` lies in `A(L)` for a finite extension `L` of `ℚ_p` containing the image of `k`.
`A(L)` is compact, so `Q` has a positive multiple in every neighbourhood of `0`
(`AV.Local.small_multiple`). Given `P`, choose such a `Q` with `P - Q` in the subgroup `U` above,
and `m > 0` with `m • Q ∈ U`; then `m • P ∈ U`.

Searched Mathlib, TauCeti and openai/math: none has rigid uniformization, semistable reduction
of abelian varieties, or formal groups of abelian varieties over `𝒪_{ℂ_p}`. -/
theorem exists_scaledLaw_forall_exists_pos_nsmul_mem_chartBall [NumberField k] {G : SAV.AbVar k}
    (O : OriginChart G) {s : Finset O.R} (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∃ F : ScaledLaw O ℂ_[p] s, ∀ P : G.Point ℂ_[p],
      ∃ n : ℕ, 0 < n ∧ n • P ∈ chartBall O s ℂ_[p] (min F.radius F.D⁻¹) := by
  sorry

end Standard

end SectionConjecture
