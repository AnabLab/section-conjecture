import SectionConjecture.PartI.LocalPointTopology
import SectionConjecture.Standard.FormalGroupTorsion
import Mathlib.NumberTheory.Padics.Complex

/-!
# Open subgroups of `A(ℂ_p)` have torsion quotients

For an abelian variety `A` over a field `k` and a `k`-algebra structure on `ℂ_p`, the group
`A(ℂ_p) = A_{ℂ_p}(ℂ_p)` is a `ℂ_p`-analytic Lie group. Its topology near the origin is given by
the coordinates of any origin chart (`AV.Local.chartTopology`).
-/

namespace SectionConjecture.Standard

open AV AV.Local Topology

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **Standard result.** Let `A` be an abelian variety over a number field `k`, with `k → ℂ_p`.
For every open subgroup `U` of `A(ℂ_p)`, the quotient `A(ℂ_p)/U` is a torsion group: every point
has a positive multiple in `U`. Here the topology is the chart topology of an origin chart `O`
with generators `s` of its coordinate ring; it is the `ℂ_p`-analytic topology of
`A_{ℂ_p}(ℂ_p)`.

Yu. G. Zarhin, *p-adic abelian integrals and commutative Lie groups*, J. Math. Sci. 81 (1996),
§1, Example 3 (arXiv alg-geom/9603006), for `A_{ℂ_p}` over the complete subfield `ℂ_p` of
`ℂ_p`; there attributed to R. F. Coleman, *Reciprocity laws on curves*, Compositio Math. 72
(1989), 205–235, with a proof based on Raynaud's uniformization (M. Raynaud, *Variétés
abéliennes et géométrie rigide*, Actes ICM Nice 1970, Tome 1, 473–477). Over a finite
extension of `ℚ_p` it follows from compactness (`AV.Local.small_multiple`); `ℂ_p` is not
locally compact. For `k` a number field, as here, it follows from compactness and the density
of `A(ℚ̄_p)` in `A(ℂ_p)` (see `exists_scaledLaw_forall_exists_pos_nsmul_mem_chartBall`).

Searched Mathlib, TauCeti and openai/math: none has rigid uniformization, semistable reduction
of abelian varieties, or formal groups of abelian varieties over `𝒪_{ℂ_p}`. -/
theorem exists_pos_nsmul_mem_of_isOpen [NumberField k] {G : SAV.AbVar k} (O : OriginChart G)
    (s : Finset O.R) (hs : Algebra.adjoin k (s : Set O.R) = ⊤) (U : AddSubgroup (G.Point ℂ_[p]))
    (hU : IsOpen[chartTopology O s ℂ_[p] hs] (U : Set (G.Point ℂ_[p])))
    (P : G.Point ℂ_[p]) : ∃ n : ℕ, 0 < n ∧ n • P ∈ U := by
  let _ := chartTopology O s ℂ_[p] hs
  obtain ⟨t, ht, htU⟩ := (hasBasis_nhds (L := ℂ_[p]) hs 0).mem_iff.mp (hU.mem_nhds U.zero_mem)
  obtain ⟨F, hF⟩ := exists_scaledLaw_forall_exists_pos_nsmul_mem_chartBall (p := p) O hs
  obtain ⟨n, hn, x, hx, hnear⟩ := hF P
  obtain ⟨n', hn', x', hx', hnear'⟩ := hF (-P)
  obtain ⟨j, hj⟩ := F.exists_forall_mul_pow_nsmul_mem_chartBall hnear ht.1
  obtain ⟨j', hj'⟩ := F.exists_forall_mul_pow_nsmul_mem_chartBall hnear' ht.1
  have hq : 0 < F.prime := F.hp.pos
  refine ⟨n * n' * F.prime ^ j * F.prime ^ j', by positivity, htU ⟨_, ⟨?_, ?_⟩, zero_add _⟩⟩
  · have h := hj (n' * F.prime ^ j')
    rwa [hx, ← mul_smul, show n' * F.prime ^ j' * F.prime ^ j * n =
      n * n' * F.prime ^ j * F.prime ^ j' by ring] at h
  · have h := hj' (n * F.prime ^ j)
    rwa [hx', ← mul_smul, smul_neg, show n * F.prime ^ j * F.prime ^ j' * n' =
      n * n' * F.prime ^ j * F.prime ^ j' by ring] at h

end SectionConjecture.Standard
