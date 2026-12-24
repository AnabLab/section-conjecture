import SectionConjecture.Standard.GaloisLocalization

/-!
# Finite ramification support

For the odd-order cohomological dimension bound in §5 (`eq:metroclasses`), a finite
quotient unramified outside an arbitrary set of rational primes already factors
through a group unramified outside some finite subset.
-/

namespace SectionConjecture.Standard

open PartI Filter
open scoped Topology

variable {K Kb : Type} [Field K] [NumberField K] [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

omit [NumberField K] [IsAlgClosure K Kb] [CharZero Kb] in
private theorem residue_eq_of_mem_inertia (W : ValuationSubring Kb)
    (τ : ValuationSubring.decompositionSubgroup K W) (hτ : τ ∈ ValuationSubring.inertiaSubgroup K W)
    (z : W) : IsLocalRing.residue W (τ • z) = IsLocalRing.residue W z := by
  rw [IsLocalRing.ResidueField.residue_smul]
  change MulSemiringAction.toRingAut (ValuationSubring.decompositionSubgroup K W)
    (IsLocalRing.ResidueField W) τ (IsLocalRing.residue W z) = _
  rw [MonoidHom.mem_ker.mp hτ]
  rfl

omit [CharZero Kb] in
private theorem mem_valuationSubring_of_isIntegral (W : ValuationSubring Kb) {z : Kb}
    (hz : IsIntegral ℤ z) : z ∈ W := by
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := W)
    (hz.tower_top (A := W))
  exact w.property

private theorem exists_integral_mul_nat [Algebra.IsAlgebraic ℚ Kb] (x : Kb) :
    ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : Kb) * x) := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ Kb).mpr
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)
  obtain ⟨n, w, hn, hw⟩ := hx.exists_nsmul_eq (integralClosure ℤ Kb)
  refine ⟨n, hn, ?_⟩
  rw [← nsmul_eq_mul, hw]
  exact w.property

/-- An algebraic number is fixed by inertia outside a finite set of residue
characteristics. -/
theorem exists_finset_inertia_fixes (x : Kb) :
    ∃ B : Finset ℕ, ∀ (W : ValuationSubring Kb), ringChar (IsLocalRing.ResidueField W) ∉ B →
      ∀ τ ∈ ValuationSubring.inertiaSubgroup K W, (τ : Gal(Kb/K)) x = x := by
  classical
  have : IsAlgClosure ℚ Kb := isAlgClosure_rat K Kb
  have : Algebra.IsAlgebraic ℚ Kb := IsAlgClosure.isAlgebraic
  obtain ⟨n, hn, hy⟩ := exists_integral_mul_nat x
  let y : Kb := (n : Kb) * x
  let F : Finset Kb := ((minpoly K y).aroots Kb).toFinset
  have hroot (σ : Gal(Kb/K)) : σ y ∈ F := by
    apply Multiset.mem_toFinset.mpr
    apply Polynomial.mem_aroots.mpr
    refine ⟨minpoly.ne_zero (hy.tower_top (A := K)), ?_⟩
    change Polynomial.aeval (σ.toAlgHom y) (minpoly K y) = 0
    rw [Polynomial.aeval_algHom_apply σ.toAlgHom, minpoly.aeval, map_zero]
  choose d hd0 hd using fun z : Kb ↦ exists_integral_mul_nat (z - y)⁻¹
  let B := F.biUnion fun z ↦ (d z).divisors
  refine ⟨B, fun W hW τ hτ ↦ ?_⟩
  let σ : Gal(Kb/K) := τ
  let z : W := ⟨y, mem_valuationSubring_of_isIntegral W hy⟩
  have hz : IsLocalRing.residue W (τ • z - z) = 0 := by
    rw [map_sub, residue_eq_of_mem_inertia W τ hτ z, sub_self]
  by_contra hne
  have hdiff : σ y - y ≠ 0 := sub_ne_zero.mpr (by
    intro he
    apply hne
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn)
      (by simpa only [y, map_mul, map_natCast] using he))
  let a : W := ⟨(d (σ y) : Kb) * (σ y - y)⁻¹, mem_valuationSubring_of_isIntegral W (hd _)⟩
  have ha : (τ • z - z) * a = (d (σ y) : W) := by
    apply Subtype.ext
    change (σ y - y) * ((d (σ y) : Kb) * (σ y - y)⁻¹) = (d (σ y) : Kb)
    rw [mul_left_comm, mul_inv_cancel₀ hdiff, mul_one]
  have hchar : (d (σ y) : IsLocalRing.ResidueField W) = 0 := by
    rw [← map_natCast (IsLocalRing.residue W), ← ha, map_mul, hz, zero_mul]
  exact hW (Finset.mem_biUnion.mpr ⟨σ y, hroot σ, Nat.mem_divisors.mpr ⟨ringChar.dvd hchar, hd0 _⟩⟩)

/-- Every open normal subgroup containing the ramification kernel for `S` already contains
the kernel for some finite subset of `S`. One can include any prescribed finite subset. -/
theorem exists_finset_ramKernel_le {S : Set ℕ} (U : OpenNormalSubgroup Gal(Kb/K))
    (hU : ramKernel K Kb S ≤ U.toSubgroup) (T₀ : Finset ℕ) (hT₀ : (T₀ : Set ℕ) ⊆ S) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ T₀ ⊆ T ∧ ramKernel K Kb (T : Set ℕ) ≤ U.toSubgroup := by
  classical
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K Kb (U : Set Gal(Kb/K))).1
    (U.isOpen.mem_nhds U.one_mem)
  let b := Module.finBasis K E
  choose B hB using fun i ↦ exists_finset_inertia_fixes (K := K) (b i : Kb)
  let F := Finset.univ.biUnion B
  let T := T₀ ∪ F.filter (· ∈ S)
  refine ⟨T, ?_, Finset.subset_union_left, ?_⟩
  · intro p hp
    change p ∈ T at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hT₀ hp
    · exact (Finset.mem_filter.mp hp).2
  · apply Subgroup.topologicalClosure_minimal _ _ U.toOpenSubgroup.isClosed
    apply Subgroup.normalClosure_le_normal
    rintro σ ⟨W, hW, τ, hτ, rfl⟩
    by_cases h : ringChar (IsLocalRing.ResidueField W) ∈ S
    · apply hEU
      apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      intro x hx
      have heq : (((τ : Gal(Kb/K)).toAlgHom.comp E.val).toLinearMap) = E.val.toLinearMap := by
        apply b.ext
        intro i
        refine hB i W (fun hi ↦ hW ?_) τ hτ
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩, h⟩)
      exact DFunLike.congr_fun heq ⟨x, hx⟩
    · exact hU (Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure ⟨W, h, τ, hτ, rfl⟩))

private def continuousQuotientLift {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (N : Subgroup G) [N.Normal] (f : G →ₜ* H)
    (hN : N ≤ f.toMonoidHom.ker) : G ⧸ N →ₜ* H where
  __ := QuotientGroup.lift N f.toMonoidHom hN
  continuous_toFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr f.continuous

/-- A quotient of `GalS K Kb S` by an open normal subgroup factors through the restricted
Galois group for some finite subset of `S` containing any prescribed finite subset. -/
theorem exists_galS_factor (S : Set ℕ) (T₀ : Finset ℕ) (hT₀ : (T₀ : Set ℕ) ⊆ S)
    (U : OpenNormalSubgroup (GalS K Kb S)) :
    ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ T₀ ⊆ T ∧
      ∃ (φ : GalS K Kb S →ₜ* GalS K Kb T)
        (ψ : GalS K Kb T →ₜ* (GalS K Kb S ⧸ U.toSubgroup)),
        ∀ g, ψ (φ g) = QuotientGroup.mk g := by
  let m := galSMk (K := K) (Kb := Kb) S
  let V : OpenNormalSubgroup Gal(Kb/K) :=
    { toOpenSubgroup := U.toOpenSubgroup.comap m.toMonoidHom m.continuous
      isNormal' := U.isNormal'.comap m.toMonoidHom }
  have hV : ramKernel K Kb S ≤ V.toSubgroup := by
    intro σ hσ
    change (σ : GalS K Kb S) ∈ U
    rw [(QuotientGroup.eq_one_iff _).2 hσ]
    exact U.one_mem
  obtain ⟨T, hTS, hT₀T, hTV⟩ := exists_finset_ramKernel_le V hV T₀ hT₀
  have hST : ramKernel K Kb S ≤ ramKernel K Kb (T : Set ℕ) := by
    apply Subgroup.topologicalClosure_mono (Subgroup.normalClosure_mono ?_)
    rintro σ ⟨W, hW, τ, hτ, rfl⟩
    exact ⟨W, fun h ↦ hW (hTS h), τ, hτ, rfl⟩
  let φ : GalS K Kb S →ₜ* GalS K Kb T :=
    continuousQuotientLift (ramKernel K Kb S) (galSMk (T : Set ℕ))
      (fun _ hσ ↦ (QuotientGroup.eq_one_iff _).2 (hST hσ))
  let q : GalS K Kb S →ₜ* (GalS K Kb S ⧸ U.toSubgroup) :=
    { __ := QuotientGroup.mk' U.toSubgroup
      continuous_toFun := QuotientGroup.continuous_mk }
  let ψ : GalS K Kb T →ₜ* (GalS K Kb S ⧸ U.toSubgroup) :=
    continuousQuotientLift (ramKernel K Kb (T : Set ℕ)) (q.comp m)
      (fun _ hσ ↦ (QuotientGroup.eq_one_iff _).2 (hTV hσ))
  refine ⟨T, hTS, hT₀T, φ, ψ, ?_⟩
  intro g
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  rfl

end SectionConjecture.Standard
