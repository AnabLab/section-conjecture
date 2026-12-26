import SectionConjecture.Standard.GlobalEulerProduct
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The p-part of the indices in the Galois group unramified outside S

For p in S, the extension unramified outside S contains all p-power roots of
unity. A primitive root of order p^(n+1) forces a factor of p^n in the absolute
degree. Only a bounded part of that factor can come from the ground field or
from the index of a given open subgroup.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IntermediateField Module Polynomial PartI

private theorem totient_dvd_finrank {L : Type} [Field L] [NumberField L]
    {n : ℕ} (hn : 0 < n) {ζ : L} (hζ : IsPrimitiveRoot ζ n) :
    n.totient ∣ finrank ℚ L := by
  rw [← natDegree_cyclotomic n ℚ, cyclotomic_eq_minpoly_rat hζ hn,
    ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ)]
  exact ⟨_, (finrank_mul_finrank ℚ ℚ⟮ζ⟯ L).symm⟩

variable (K Kb : Type) [Field K] [NumberField K] [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  (S : Set ℕ)

local notation "Nₛ" => ramKernel K Kb S
local notation "G" => GalS K Kb S

omit [NumberField K] in
private theorem ramKernel_le_fixingSubgroup_root {n : ℕ} (hn : n ≠ 0)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) {ζ : Kb} (hζ : IsPrimitiveRoot ζ n) :
    Nₛ ≤ K⟮ζ⟯.fixingSubgroup := by
  have : NeZero n := ⟨hn⟩
  rw [← IntermediateField.le_iff_le, adjoin_simple_le_iff, mem_fixedField_iff]
  intro g hg
  have h : Additive.ofMul hζ.toRootsOfUnity ∈
      FixedPoints.addSubgroup Nₛ (Additive (rootsOfUnity n Kb)) := by
    rw [fixedPoints_ramKernel_rootsOfUnity_eq_top K Kb S hn hS]
    exact AddSubgroup.mem_top _
  exact congrArg (fun z : Additive (rootsOfUnity n Kb) ↦ ((z.toMul : Kbˣ) : Kb))
    ((FixedPoints.mem_addSubgroup _ _ _).mp h ⟨g, hg⟩)

private theorem exists_open_totient_dvd {n : ℕ} (hn : 0 < n)
    (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) :
    ∃ W : OpenSubgroup G, n.totient ∣ finrank ℚ K * W.toSubgroup.index := by
  have : NeZero n := ⟨hn.ne'⟩
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  have : NeZero (n : Kb) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Kb n
  let E := K⟮ζ⟯
  have : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : NumberField E := .of_module_finite K _
  let ξ : E := ⟨ζ, mem_adjoin_simple_self K ζ⟩
  have hξ : IsPrimitiveRoot ξ n := (IsPrimitiveRoot.map_iff_of_injective E.val.injective).mp hζ
  let W : OpenSubgroup G :=
    { toSubgroup := E.fixingSubgroup.map (QuotientGroup.mk' Nₛ)
      isOpen' := QuotientGroup.isOpenMap_coe _ E.fixingSubgroup_isOpen }
  have hi : W.toSubgroup.index = finrank K E := by
    have hle : (QuotientGroup.mk' Nₛ).ker ≤ E.fixingSubgroup := by
      rw [QuotientGroup.ker_mk']
      exact ramKernel_le_fixingSubgroup_root K Kb S hn.ne' hS hζ
    rw [← Subgroup.index_comap_of_surjective W.toSubgroup (QuotientGroup.mk'_surjective Nₛ)]
    exact (congrArg Subgroup.index (Subgroup.comap_map_eq_self hle)).trans
      (IntermediateField.finrank_eq_fixingSubgroup_index Kb E).symm
  refine ⟨W, ?_⟩
  rw [hi, finrank_mul_finrank]
  exact totient_dvd_finrank hn hξ

/-- For p in S, the order of a finite quotient of any given open subgroup of
the Galois group unramified outside S can be made divisible by any power of p. -/
theorem exists_openNormalSubgroup_pow_dvd_index {p : ℕ} (hp : p.Prime) (hpS : p ∈ S)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (k : ℕ) :
    ∃ V : OpenNormalSubgroup U, p ^ k ∣ V.toSubgroup.index := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have : U.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup (⟨U, hU⟩ : OpenSubgroup G)
  have hn : finrank ℚ K * U.index ≠ 0 :=
    mul_ne_zero finrank_pos.ne' Subgroup.index_ne_zero_of_finite
  obtain ⟨b, d, hd, hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  obtain ⟨W, hW⟩ := exists_open_totient_dvd K Kb S
    (pow_pos hp.pos (b + k + 1)) (fun q hq h ↦
      (Nat.prime_dvd_prime_iff_eq hq hp |>.mp (hq.dvd_of_dvd_pow h)).symm ▸ hpS)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U.subgroupOf_isOpen W.toSubgroup W.isOpen) (Subgroup.one_mem _)
  have hle : V.toSubgroup.map U.subtype ≤ W.toSubgroup :=
    Subgroup.map_le_iff_le_comap.mpr hV
  have hdiv := hW.trans (Nat.mul_dvd_mul_left (finrank ℚ K) (Subgroup.index_dvd_of_le hle))
  rw [Nat.totient_prime_pow_succ hp, Subgroup.index_map_subtype, mul_comm V.toSubgroup.index,
    ← mul_assoc, hb, mul_assoc (p ^ b), pow_add] at hdiv
  refine ⟨V, ((hp.coprime_iff_not_dvd.mpr hd).pow_left k).dvd_of_dvd_mul_left ?_⟩
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos b) ((dvd_mul_right _ _).trans hdiv)

end SectionConjecture.Standard
