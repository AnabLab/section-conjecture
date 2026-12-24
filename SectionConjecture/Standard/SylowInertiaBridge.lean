import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.Topology.Algebra.ClopenNhdofOne
import SectionConjecture.Standard.PadicSylow
import TauCeti.NumberTheory.LocalField.Teichmuller

/-!
# Sylow subgroups and inertia: from valuation subrings to TauCeti's local fields

Let `F` be a nonarchimedean local field and `L` an algebraic extension carrying a valuation
subring `R` over `𝒪[F]`. Every `F`-automorphism of `L` preserves `R`, and an automorphism fixing
the roots of unity of order prime to the residue characteristic acts trivially on the residue
field of `R`, by Teichmüller representatives in finite subextensions. With TauCeti's description
of the inertia group of `G_F` as the fixer of the maximal unramified extension, this identifies
TauCeti's inertia with (a subgroup of) Mathlib's `ValuationSubring.inertiaSubgroup`.

On the group side, a closed subgroup of a profinite group mapping onto a Sylow subgroup of every
finite quotient is a Sylow pro-`ℓ` subgroup in TauCeti's sense, and such a subgroup of `G_F`
(`ℓ` different from the residue characteristic) is torsion-free and meets inertia nontrivially.
-/

namespace SectionConjecture.Standard

open TauCeti ValuativeRel
open scoped Pointwise

/-! ### Sylow subgroups -/

/-- A closed subgroup of a profinite group whose image in every finite quotient is a Sylow
`ℓ`-subgroup is a Sylow pro-`ℓ` subgroup: an open normal subgroup `V` of `P` contains `P ∩ U` for
some open normal subgroup `U` of `G`, and `P / (P ∩ U)` is the image of `P` in `G / U`. -/
theorem isProPSylow_of_forall_map_eq_sylow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (ℓ : ℕ) [Fact ℓ.Prime]
    {P : Subgroup G} (hPc : IsClosed (P : Set G))
    (hPs : ∀ U : OpenNormalSubgroup G, ∃ Q : Sylow ℓ (G ⧸ U.toSubgroup),
      P.map (QuotientGroup.mk' U.toSubgroup) = Q) : IsProPSylow ℓ P := by
  refine isProPSylow_iff.mpr ⟨hPc, isProP_iff.mpr fun V ↦ ?_, fun U ↦ ?_⟩
  · obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp V.isOpen
    have h1 : (1 : G) ∈ O := by
      have h : (1 : P) ∈ Subtype.val ⁻¹' O := by
        rw [hOV]
        exact V.one_mem
      exact h
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
    obtain ⟨Q, hQ⟩ := hPs U
    intro x
    induction x using QuotientGroup.induction_on with | H g => ?_
    have hmem : QuotientGroup.mk' U.toSubgroup (g : G) ∈ (Q : Subgroup _) := by
      rw [← hQ]
      exact Subgroup.mem_map_of_mem _ g.2
    obtain ⟨k, hk⟩ := Q.isPGroup' ⟨_, hmem⟩
    refine ⟨k, ?_⟩
    have hgU : ((g ^ ℓ ^ k : P) : G) ∈ U := by
      have h := congrArg Subtype.val hk
      rw [Subgroup.coe_pow, Subgroup.coe_one, ← map_pow, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff] at h
      exact h
    have hgV : (g ^ ℓ ^ k : P) ∈ Subtype.val ⁻¹' O := hU hgU
    rw [hOV] at hgV
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hgV
  · obtain ⟨Q, hQ⟩ := hPs U
    rw [hQ]
    have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    exact Q.not_dvd_index

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A Sylow pro-`q` subgroup `P` of `G_K`, for a prime `q` different from the residue
characteristic `p`, is torsion-free and contains a nontrivial element of the inertia group.
`P ∩ P_K` is pro-`p` and pro-`q`, hence trivial; torsion lies in `I_K` (`ℤ̂` is torsion-free)
and then in `P_K` (`I_K / P_K` is torsion-free); and the pro-`q` subgroup of
`exists_isProP_inertia_not_commute` lies in a conjugate of `P`, carrying a nontrivial element of
the normal subgroup `I_K` into `P`. -/
theorem isProPSylow_torsionFree_and_exists_mem_inertia (q : ℕ) [Fact q.Prime]
    (hq : q ≠ ringChar 𝓀[K]) {P : Subgroup (Field.absoluteGaloisGroup K)}
    (hP : IsProPSylow q P) :
    (∀ g ∈ P, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) ∧
      ∃ a ∈ P, a ∈ inertiaSubgroup K ∧ a ≠ 1 := by
  have : Fact (ringChar 𝓀[K]).Prime := ⟨prime_ringChar_residueField K⟩
  have htors := (inertia_commutator_mem_and_torsionFree_mod_wildInertia K).2
  have hwild : ∀ x ∈ P, x ∈ wildInertiaSubgroup K → x = 1 := by
    intro x hxP hxW
    let Q := P ⊓ wildInertiaSubgroup K
    have hQq : IsProP q Q := hP.isProP.mono inf_le_left
    have hQp : IsProP (ringChar 𝓀[K]) Q :=
      (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).mono inf_le_right
    have hQc : IsClosed (Q : Set (Field.absoluteGaloisGroup K)) :=
      hP.isClosed.inter (isClosed_wildInertiaSubgroup K)
    have : CompactSpace Q := isCompact_iff_compactSpace.mp hQc.isCompact
    have := hQq.subsingleton_of_ne hQp hq
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hxP, hxW⟩ : Q) 1)
  have hfin : ∀ g : Field.absoluteGaloisGroup K, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 →
      g ∈ inertiaSubgroup K := by
    intro g n hn hgn
    let e := maximalUnramifiedGaloisGroupEquivZHat K (AlgebraicClosure K)
    have h1 : e (restrictMaximalUnramifiedHom K g) = 1 :=
      zHat_eq_one_of_pow_eq_one hn (by rw [← map_pow, ← map_pow, hgn, map_one, map_one])
    rw [← ker_restrictMaximalUnramifiedHom, MonoidHom.mem_ker]
    exact e.injective (h1.trans (map_one e).symm)
  obtain ⟨H, hH, a₀, ha₀H, ha₀I, b₀, -, hab₀⟩ := exists_isProP_inertia_not_commute K q hq
  obtain ⟨g, hg⟩ := hH.exists_le_map_conj hP
  obtain ⟨a, ha, rfl⟩ := hg ha₀H
  refine ⟨fun x hx n hn hxn ↦ hwild x hx (htors x (hfin x n hn hxn) n hn ?_), a, ha, ?_, ?_⟩
  · rw [hxn]
    exact one_mem _
  · have := (inertiaSubgroup_normal K).conj_mem _ ha₀I g⁻¹
    simpa [MulAut.conj_apply, mul_assoc] using this
  · rintro rfl
    exact hab₀ (by simp)

/-! ### Valuation subrings over a local field -/

section Bridge

variable {K} {L : Type*} [Field L] (R : ValuationSubring L)

/-- Let `ι : M → L` embed a finite extension `M` of `K` into a field with a valuation subring
`R` meeting `K` in `𝒪[K]`. Then `R` pulls back to the unit ball of the spectral norm of `M`:
the extension of the valuation of `K` to `M` is unique
(`TauCeti.finiteExtensionNormedField_norm_le_one_iff`). -/
theorem mem_iff_norm_le_one_of_ringHom {M : Type*} [Field M] [Algebra K M]
    [FiniteDimensional K M] (ι : M →+* L)
    (hR : ∀ y : K, ι (algebraMap K M y) ∈ R ↔ valuation K y ≤ 1) (x : M) :
    letI := finiteExtensionNormedField K M
    ι x ∈ R ↔ ‖x‖ ≤ 1 := by
  let := finiteExtensionNormedField K M
  have hw : ((R.valuation.comap ι).comap (algebraMap K M)).IsEquiv (valuation K) := by
    refine Valuation.isEquiv_iff_val_le_one.mpr fun {y} ↦ ?_
    rw [Valuation.comap_apply, Valuation.comap_apply, R.valuation_le_one_iff]
    exact hR y
  rw [finiteExtensionNormedField_norm_le_one_iff hw x, Valuation.comap_apply,
    R.valuation_le_one_iff]

/-- The valuation of `R` is `< 1` exactly off the inverses of nonzero elements of `R`. -/
theorem valuation_lt_one_iff_inv_not_mem {x : L} (hx : x ≠ 0) :
    R.valuation x < 1 ↔ x⁻¹ ∉ R := by
  have h0 : 0 < R.valuation x := (Valuation.pos_iff _).mpr hx
  rw [← R.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ h0]

variable [Algebra K L] [Algebra.IsAlgebraic K L]
  (hR : ∀ y : K, algebraMap K L y ∈ R ↔ valuation K y ≤ 1)
include hR

/-- Every `K`-automorphism of `L` preserves `R`: on `K⟮x⟯` both `R` and its transform pull back
to the unit ball of the spectral norm. -/
theorem apply_mem_iff (σ : L ≃ₐ[K] L) (x : L) : σ x ∈ R ↔ x ∈ R := by
  let M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let x' : M := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  have h1 := mem_iff_norm_le_one_of_ringHom R (M.val : M →+* L) (fun y ↦ hR y) x'
  have h2 := mem_iff_norm_le_one_of_ringHom R ((σ : L →+* L).comp (M.val : M →+* L)) (fun y ↦ by
    change σ (algebraMap K L y) ∈ R ↔ _
    rw [σ.commutes]
    exact hR y) x'
  exact h2.trans h1.symm

/-- Every `K`-automorphism of `L` lies in the decomposition group of `R`. -/
theorem mem_decompositionSubgroup (σ : L ≃ₐ[K] L) : σ ∈ R.decompositionSubgroup K := by
  rw [MulAction.mem_stabilizer_iff]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
    apply_mem_iff R hR]

/-- `K`-automorphisms of `L` preserve the maximal ideal of `R`. -/
theorem valuation_apply_lt_one (σ : L ≃ₐ[K] L) {x : L} (hx : R.valuation x < 1) :
    R.valuation (σ x) < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rw [valuation_lt_one_iff_inv_not_mem R hx0] at hx
  rw [valuation_lt_one_iff_inv_not_mem R ((map_ne_zero σ).mpr hx0), ← map_inv₀, apply_mem_iff R hR]
  exact hx

/-- **Teichmüller representatives.** Every element of `R` is congruent modulo the maximal ideal
of `R` to `0` or to a root of unity of order prime to the residue characteristic of `K`: take the
Teichmüller representative of its residue in the local field `K⟮x⟯`. -/
theorem exists_valuation_sub_lt_one {x : L} (hx : x ∈ R) :
    ∃ ζ : L, R.valuation (x - ζ) < 1 ∧
      (ζ = 0 ∨ ∃ m : ℕ, m.Coprime (ringChar 𝓀[K]) ∧ ζ ^ m = 1) := by
  let M := IntermediateField.adjoin K {x}
  have : FiniteDimensional K M :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let := finiteExtensionValuativeRel K M
  let := finiteExtensionNormedFieldTopology K M
  have := finiteExtension_isNonarchimedeanLocalField K M
  have := finiteExtension_valuativeExtension K M
  let ι : M →+* L := M.val
  have hι : ∀ y : K, ι (algebraMap K M y) ∈ R ↔ valuation K y ≤ 1 := fun y ↦ hR y
  have hval (y : M) : valuation M y ≤ 1 ↔ ι y ∈ R := by
    let := finiteExtensionNormedField K M
    rw [mem_iff_norm_le_one_of_ringHom R ι hι y, ← map_one (valuation M),
      ← (valuation M).vle_iff_le, finiteExtensionValuativeRel_vle_iff, norm_one]
  have hlt (y : M) (hy : valuation M y < 1) : R.valuation (ι y) < 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    rw [valuation_lt_one_iff_inv_not_mem R ((map_ne_zero ι).mpr hy0), ← map_inv₀, ← hval,
      map_inv₀, not_le, one_lt_inv₀ ((Valuation.pos_iff _).mpr hy0)]
    exact hy
  let x' : 𝒪[M] := ⟨⟨x, IntermediateField.mem_adjoin_simple_self K x⟩, (hval _).mpr hx⟩
  let t : 𝒪[M] := teichmullerLift M (IsLocalRing.residue 𝒪[M] x')
  refine ⟨ι t, ?_, ?_⟩
  · have hres : IsLocalRing.residue 𝒪[M] (x' - t) = 0 := by
      rw [map_sub, residue_teichmullerLift, sub_self]
    rw [IsLocalRing.residue_eq_zero_iff] at hres
    have h := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
      ((IsLocalRing.mem_maximalIdeal _).mp hres)
    simpa [ι, x'] using hlt _ h
  · rcases eq_or_ne t 0 with ht | ht
    · left
      simp [ht]
    right
    have : CharP 𝓀[M] (ringChar 𝓀[K]) :=
      charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[M]).injective _
    have hcard := teichmullerLift_pow_natCard M (IsLocalRing.residue 𝒪[M] x')
    have hQ : 1 ≤ Nat.card 𝓀[M] := Nat.card_pos
    refine ⟨Nat.card 𝓀[M] - 1, ?_, ?_⟩
    · have hu := isUnit_natCast_natCard_pow_sub_one M (f := 1) one_ne_zero
      rw [pow_one] at hu
      have hp := CharP.prime_ringChar 𝓀[K]
      refine Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd ↦ ?_)
      have h0 := (CharP.cast_eq_zero_iff 𝓀[M] (ringChar 𝓀[K]) _).mpr hdvd
      rw [← map_natCast (IsLocalRing.residue 𝒪[M])] at h0
      exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu h0
    · have h : t ^ (Nat.card 𝓀[M] - 1) * t = 1 * t := by
        rw [← pow_succ, Nat.sub_add_cancel hQ, one_mul]
        exact hcard
      rw [← map_pow, ← SubmonoidClass.coe_pow, mul_right_cancel₀ ht h]
      simp

/-- **Inertia from roots of unity.** A `K`-automorphism of `L` fixing the roots of unity of order
prime to the residue characteristic of `K` lies in the inertia group of `R`: it preserves `R`
(`apply_mem_iff`) and fixes the Teichmüller representatives of `exists_valuation_sub_lt_one`. -/
theorem mem_inertiaSubgroup_of_forall_pow_eq_one (σ : L ≃ₐ[K] L)
    (hσ : ∀ ζ : L, ∀ m : ℕ, m.Coprime (ringChar 𝓀[K]) → ζ ^ m = 1 → σ ζ = ζ) :
    σ ∈ (R.inertiaSubgroup K).map (Subgroup.subtype _) := by
  refine ⟨⟨σ, mem_decompositionSubgroup R hR σ⟩, ?_, rfl⟩
  refine MonoidHom.mem_ker.mpr ?_
  refine RingEquiv.ext fun y ↦ ?_
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  change (⟨σ, _⟩ : R.decompositionSubgroup K) • IsLocalRing.residue R r = IsLocalRing.residue R r
  rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  obtain ⟨ζ, hζ, hζ'⟩ := exists_valuation_sub_lt_one R hR r.2
  have hσζ : σ ζ = ζ := by
    rcases hζ' with rfl | ⟨m, hm, hζm⟩
    · exact map_zero σ
    · exact hσ ζ m hm hζm
  have hsub : ((⟨σ, mem_decompositionSubgroup R hR σ⟩ : R.decompositionSubgroup K) • r - r : R) =
      σ ((r : L) - ζ) - ((r : L) - ζ) := by
    rw [map_sub, hσζ, sub_sub_sub_cancel_right]
    rfl
  rw [hsub]
  exact R.valuation.map_sub_lt (valuation_apply_lt_one R hR σ hζ) hζ

end Bridge

/-! ### `p`-adic fields -/

/-- A valuation subring `R` of an extension `L` of a finite extension `K` of `ℚ_p`, containing
`ℤ_p` but not `1/p`, meets `K` in the ring of integers of `K` for the spectral norm. -/
theorem algebraMap_mem_iff_valuation_le_one (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {L : Type*} [Field L] [Algebra K L]
    (R : ValuationSubring L)
    (hR : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap K L (algebraMap ℚ_[p] K a) ∈ R)
    (hp : (p : L)⁻¹ ∉ R) :
    letI := finiteExtensionValuativeRel ℚ_[p] K
    ∀ y : K, algebraMap K L y ∈ R ↔ valuation K y ≤ 1 := by
  let := finiteExtensionValuativeRel ℚ_[p] K
  have hQ (a : ℚ_[p]) : algebraMap K L (algebraMap ℚ_[p] K a) ∈ R ↔ valuation ℚ_[p] a ≤ 1 := by
    have h : valuation ℚ_[p] a ≤ 1 ↔ ‖a‖ ≤ 1 := by
      have := congrArg (a ∈ ·) (Padic.integerRing_eq_subring p)
      simpa [Valuation.mem_integer_iff, PadicInt.mem_subring_iff] using this
    rw [h]
    refine ⟨fun ha ↦ ?_, hR a⟩
    by_contra h1
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at h1
    have hb : ‖((p : ℚ_[p]) * a)⁻¹‖ ≤ 1 := by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hna := Padic.norm_eq_zpow_neg_valuation ha0
      have hv : 1 ≤ -a.valuation := by
        have h2 : (1 : ℝ) < (p : ℝ) ^ (-a.valuation) := hna ▸ not_le.mp h1
        have := (one_lt_zpow_iff_right₀ hp1).mp h2
        omega
      have hpa : (p : ℝ) ≤ ‖a‖ := by
        rw [hna]
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
          _ ≤ _ := zpow_le_zpow_right₀ hp1.le hv
      rw [norm_inv, norm_mul, Padic.norm_p]
      refine inv_le_one_of_one_le₀ ?_
      rw [inv_mul_eq_div, one_le_div (by positivity)]
      exact hpa
    apply hp
    have h2 := mul_mem (hR _ hb) ha
    convert h2 using 1
    rw [← map_mul, ← map_mul, show ((p : ℚ_[p]) * a)⁻¹ * a = (p : ℚ_[p])⁻¹ by field_simp,
      map_inv₀, map_inv₀, map_natCast, map_natCast]
  intro y
  let := finiteExtensionNormedField ℚ_[p] K
  rw [mem_iff_norm_le_one_of_ringHom R (algebraMap K L) hQ y, ← map_one (valuation K),
    ← (valuation K).vle_iff_le, finiteExtensionValuativeRel_vle_iff, norm_one]

end SectionConjecture.Standard
