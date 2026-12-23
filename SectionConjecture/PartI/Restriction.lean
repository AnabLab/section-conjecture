import SectionConjecture.PartI.Avoid
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace SectionConjecture.PartI

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- On a sufficiently small open normal subgroup, taking a `q`th power moves every
nonidentity `q`-adic image strictly closer to the identity (draft Lemma 8.1, `lem:avoid`). -/
private theorem exists_openNormalSubgroup_norm_pow_sub_one_lt {q : ℕ} [Fact q.Prime]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℚ_[q] W]
    (ρ : G →* (W →L[ℚ_[q]] W)) (hρ : Continuous ρ) :
    ∃ N : OpenNormalSubgroup G, ∀ x ∈ N, ρ x ≠ 1 → ‖ρ (x ^ q) - 1‖ < ‖ρ x - 1‖ := by
  let F (x : G) := ∑ i ∈ Finset.range q, ρ x ^ i
  have hF : Continuous F := continuous_finsetSum _ fun i _ => hρ.pow i
  have h1 : ‖F 1‖ < 1 := by
    have hid : ‖(1 : W →L[ℚ_[q]] W)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    unfold F
    rw [map_one, one_geom_sum, ← nsmul_one, ← Nat.cast_smul_eq_nsmul ℚ_[q], norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hid).trans_lt
      (Padic.norm_natCast_lt_one_iff.mpr dvd_rfl)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_lt hF.norm continuous_const) h1
  refine ⟨N, fun x hx hne => ?_⟩
  rw [map_pow, ← geom_sum_mul]
  exact (norm_mul_le _ _).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (hN hx))

/-- The cross-prime restriction in draft Lemma 8.1 (`lem:avoid`, `cutjoint.tex`, lines 51–74),
used for the sheet tests of Lemma 9.3 (`lem:fibre`, `genapp.tex`). A nonzero `p`-adic class on
`S` remains nonzero on `S ∩ ker ρ` for a `q`-adic action with `p ≠ q`. Only the power law of
the restricted homomorphism is needed. -/
theorem exists_ne_zero_on_ker_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [NormedAddCommGroup W] [NormedSpace ℚ_[q] W]
    (ρ : G →* (W →L[ℚ_[q]] W)) (hρ : Continuous ρ) (z : G → V) (hz : Continuous z)
    (S : Subgroup G) (hS : IsClosed (S : Set G))
    (hzpow : ∀ g ∈ S, ∀ n : ℕ, z (g ^ n) = n • z g) (hne : ∃ g ∈ S, z g ≠ 0) :
    ∃ g ∈ S, ρ g = 1 ∧ z g ≠ 0 := by
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_norm_pow_sub_one_lt ρ hρ
  obtain ⟨g, hg, hzg⟩ := hne
  -- Pass to a positive power in N without killing the class.
  let a := g ^ N.toSubgroup.index
  have ha : a ∈ N := N.toSubgroup.pow_index_mem g
  have hza : z a ≠ 0 := by
    have hfin : N.toSubgroup.FiniteIndex := N.toSubgroup.finiteIndex_of_finite_quotient
    unfold a
    rw [hzpow g hg, ← Nat.cast_smul_eq_nsmul ℚ_[p]]
    exact smul_ne_zero (Nat.cast_ne_zero.mpr hfin.index_ne_zero) hzg
  -- Minimize the distance to the identity at a fixed positive norm of z.
  let T := ((S : Set G) ∩ (N : Set G)) ∩ {x | ‖z x‖ = ‖z a‖}
  have hT : IsCompact T :=
    ((hS.inter N.toOpenSubgroup.isClosed).inter (isClosed_eq hz.norm continuous_const)).isCompact
  have haT : a ∈ T := ⟨⟨S.pow_mem hg _, ha⟩, rfl⟩
  obtain ⟨x, ⟨⟨hxS, hxN⟩, hxz⟩, hmin⟩ := hT.exists_isMinOn ⟨a, haT⟩
    (hρ.sub (continuous_const (y := 1))).norm.continuousOn
  change ‖z x‖ = ‖z a‖ at hxz
  have hxq : x ^ q ∈ T := by
    refine ⟨⟨S.pow_mem hxS _, N.toSubgroup.pow_mem hxN _⟩, ?_⟩
    have hq : ‖(q : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)
    change ‖z (x ^ q)‖ = ‖z a‖
    rw [hzpow x hxS, ← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul, hq, one_mul, hxz]
  refine ⟨x, hxS, ?_, norm_pos_iff.mp (hxz.symm ▸ norm_pos_iff.mpr hza)⟩
  by_contra h
  exact (hN x hxN h).not_ge (hmin hxq)

end SectionConjecture.PartI
