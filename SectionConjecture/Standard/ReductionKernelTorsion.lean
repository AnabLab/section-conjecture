import SectionConjecture.PartI.SplitNear.FormalBall
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.Foundations.CpExtensions

/-!
# The kernel of reduction modulo `p` is torsion-free for `p` odd

Draft §4, `splitlocal.tex` l.264–268 and l.352–356 use the formal logarithm of a good model on
the points reducing to zero modulo `p`. This file states its injectivity half: those points form
a torsion-free group. `exists_eq_pow_smul_of_reductionMod_eq_zero` (#1267, `PartI/SplitNear.lean`)
is its surjectivity half (division in the `p`-ball); neither implies the other.
-/

noncomputable section

namespace SectionConjecture

open CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **Standard result.** Let `p` be odd, `E` a finite extension of a `p`-adic field inside `ℂ_p`
and `𝒜` an abelian scheme over `O_E` with generic fibre `A`. The points of `A(ℂ_p)` that reduce
to zero modulo `p` on `𝒜` form a torsion-free group.

These points are the points `F̂(p O_{ℂ_p})` of the formal group `F̂` of `𝒜` (a formal group law
in `g = dim A` variables over `O_E`), with coordinates of valuation at least `v(p) = 1`. Since
`1 > v(p)/(p − 1)` for `p` odd, the formal logarithm is injective there and `F̂(p O_{ℂ_p})` has
no torsion. For one-dimensional formal groups: J. H. Silverman, *The Arithmetic of Elliptic
Curves*, 2nd ed., Ch. IV, Proposition 3.2(b) (no torsion of order prime to `p`) and Theorem 6.1
(a point of exact order `p^n` has `v(z) ≤ v(p)/(p^n − p^{n−1})`); the proofs apply verbatim to
formal group laws in `g` variables (J.-P. Serre, *Lie Algebras and Lie Groups*, Part II, Ch. IV,
the standard groups `G_h` and their logarithm; M. Hazewinkel, *Formal Groups and Applications*).

Searched Mathlib, TauCeti and openai/math: `OAI.RingTheory.FormalGroup` treats formal groups
over a field (endomorphisms in characteristic `p`); none has the formal group of an abelian scheme
or compares it with reduction of points. -/
theorem Standard.eq_zero_of_reductionMod_eq_zero_of_nsmul_eq_zero [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] (hp : p ≠ 2)
    (E : IntermediateField k ℂ_[p]) (hE : FiniteDimensional k E) {A : SAV.AbVar E}
    (𝒜 : A.GoodModel (intSubring p E)) {y : A.Point ℂ_[p]}
    (hy : 𝒜.reductionMod (W := PadicComplexInt p) rfl
      (Ideal.span {(p : PadicComplexInt p)}) y = 0)
    {n : ℕ} (hn : 0 < n) (h : n • y = 0) : y = 0 := by
  have hprime := (Fact.out : p.Prime)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hprime.ne_one
  have hm₀ : 0 < m := Nat.pos_of_mul_pos_left hn
  -- Multiplication by p is injective on the formal ball, so m annihilates y.
  have hmy : m • y = 0 := by
    have hmred : 𝒜.reductionMod (W := PadicComplexInt p) rfl
        (Ideal.span {(p : PadicComplexInt p)}) (m • y) = 0 := by
      rw [map_nsmul, hy, smul_zero]
    rw [mul_smul] at h
    exact SplitLocal.eq_zero_of_pow_smul_eq_zero p hp 𝒜 hmred h
  -- Reduction to the residue field detects the remaining prime-to-p torsion.
  have hle : Ideal.span {(p : PadicComplexInt p)} ≤
      IsLocalRing.maximalIdeal (PadicComplexInt p) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact LocalCover.natCast_mem_maximalIdeal p
  have hred : 𝒜.reduction (W := PadicComplexInt p) rfl y = 0 :=
    (LocalCover.reduction_eq_of_reductionMod_eq 𝒜 rfl hle
      (hy.trans (map_zero _).symm)).trans (map_zero _)
  exact LocalCover.eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero p 𝒜 hm₀
    (hprime.coprime_iff_not_dvd.mpr hm).symm hmy hred

end SectionConjecture
