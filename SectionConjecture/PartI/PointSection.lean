import SectionConjecture.PartI.PointSectionSurj

/-!
# Point sections of rational places

For a rational place `P` of `F/K` we construct a point section `s : G_K → π₁(X)`. Choose a
place `W` of `Ω` over `P` (`exists_liesOver`, Chevalley's extension theorem). Restriction to
`K̄` maps the decomposition group `D_W` onto `G_K` (`exists_mem_decompositionSubgroup_res_eq`).
An element of `D_W` acting trivially on `K̄` lies in the inertia group of `W`, because the
residue field of `W` is the image of `K̄` (`exists_residue_eq_of_liesOver`). Inertia dies in
`π₁(X)`, so lifting `g ∈ G_K` into `D_W` gives a well defined homomorphism. It is continuous
since `res : D_W → G_K` is a continuous surjection of compact Hausdorff groups, hence a
quotient map. It splits `π₁(X) → G_K` because inertia acts trivially on `K̄`
(`inertiaKernel_le_ker_res`).
-/

noncomputable section

namespace SectionConjecture

open ValuationSubring IsLocalRing
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **Chevalley's extension theorem** for `Ω/F`: every place of `F/K` extends to a place of
`Ω`. -/
theorem exists_liesOver (P : Place K F) : ∃ W : ValuationSubring (Ω F), LiesOver K F W P := by
  let A : LocalSubring (Ω F) := P.valuationSubring.toLocalSubring.map (algebraMap F (Ω F))
  obtain ⟨W, hle, hloc⟩ := A.exists_le_valuationSubring
  refine ⟨W, fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  by_contra h
  push Not at h
  obtain ⟨hx0, hneg⟩ := h
  have hinv : x⁻¹ ∈ P.valuationSubring := .inr (by rw [P.ord_inv hx0]; omega)
  let y : A.toSubring := ⟨algebraMap F (Ω F) x⁻¹, x⁻¹, hinv, rfl⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap F (Ω F) x, hx⟩, Subtype.ext ?_⟩
    simp [y, inv_mul_cancel₀ ((map_ne_zero _).mpr hx0)]
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  obtain ⟨w, hw, hwz⟩ := z.2
  have h1 : algebraMap F (Ω F) (x⁻¹ * w) = 1 := by
    rw [map_mul, hwz]
    exact congrArg Subtype.val hz
  have hxw : x = w := (inv_mul_eq_one₀ hx0).mp ((algebraMap F (Ω F)).injective (by simpa using h1))
  subst hxw
  rcases hw with h | h
  · exact hx0 h
  · omega

/-- Inertia acts trivially on the constants: an element of the inertia group of a place `W`
of `Ω` over a place of `F/K` restricts to the identity on `K̄`, because `K̄ ⊆ W` maps
injectively to the residue field of `W`. -/
theorem res_eq_one_of_mem_inertiaSubgroup {Q : Place K F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver K F W Q) (τ : decompositionSubgroup F W) (hτ : τ ∈ inertiaSubgroup F W) :
    res K F τ = 1 := by
  ext c
  rw [res_apply_coe]
  change (τ : Gal(Ω F / F)) c = c
  by_contra hne
  have hdK : (τ : Gal(Ω F / F)) c - c ∈ Kbar K F := by
    refine sub_mem ?_ c.2
    rw [← res_apply_coe]
    exact (res K F τ c).2
  set d : Kbar K F := ⟨_, hdK⟩
  have hd0 : (d : Ω F) ≠ 0 := sub_ne_zero.mpr hne
  have hunit : IsUnit (⟨d, coe_mem_of_liesOver hW d⟩ : W) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(d : Ω F)⁻¹, coe_mem_of_liesOver hW ⟨_, inv_mem d.2⟩⟩,
      Subtype.ext ?_⟩
    simp [hd0]
  have hres : residue W ⟨d, coe_mem_of_liesOver hW d⟩ = 0 := by
    have hτ' := congrArg (fun φ => φ (residue W ⟨c, coe_mem_of_liesOver hW c⟩))
      (MonoidHom.mem_ker.mp hτ)
    change τ • residue W _ = residue W _ at hτ'
    rw [← ResidueField.residue_smul] at hτ'
    have : (⟨d, coe_mem_of_liesOver hW d⟩ : W) = τ • ⟨c, coe_mem_of_liesOver hW c⟩ -
        ⟨c, coe_mem_of_liesOver hW c⟩ := Subtype.ext rfl
    rw [this, map_sub, hτ', sub_self]
  exact (residue_eq_zero_iff _).mp hres hunit

variable (K F) in
/-- Restriction `Gal(Ω/F) → G_K` is continuous for the Krull topologies. -/
theorem continuous_res : Continuous (res K F) := by
  refine continuous_of_continuousAt_one (res K F) (continuousAt_def.mpr fun N hN => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨E, hE, hEN⟩ := hN
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := K) (M := E)
  let U : Set Gal(Ω F / F) := ⋂ i, MulAction.stabilizer Gal(Ω F / F) ((b i : Kbar K F) : Ω F)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  refine Filter.mem_of_superset (hU.mem_nhds (Set.mem_iInter.mpr fun i => one_mem _)) ?_
  intro σ hσ
  apply hEN
  have hfix : ((res K F σ).toLinearMap ∘ₗ E.val.toLinearMap) = E.val.toLinearMap := by
    refine LinearMap.ext_on_range hb fun i => Subtype.ext ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.toLinearMap_apply, IntermediateField.coe_val, res_apply_coe]
    exact Set.mem_iInter.mp hσ i
  exact (IntermediateField.mem_fixingSubgroup_iff E _).mpr fun x hx =>
    LinearMap.congr_fun hfix ⟨x, hx⟩

/-- `π₁(X) → G_K` is well defined: the inertia kernel lies in the kernel of restriction to
the constants. -/
theorem inertiaKernel_le_ker_res : inertiaKernel K F ≤ (res K F).ker := by
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hclosed : IsClosed ((res K F).ker : Set Gal(Ω F / F)) :=
    (isClosed_singleton (x := 1)).preimage (continuous_res K F)
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) hclosed
  rintro σ ⟨W, Q, hW, τ, hτ, rfl⟩
  exact res_eq_one_of_mem_inertiaSubgroup hW τ hτ

/-- An element of the decomposition group of a place `W` over a rational place that acts
trivially on the constants lies in the inertia kernel. -/
theorem mem_inertiaKernel_of_res_eq_one {P : Place K F} (hP : P.IsRational)
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) {σ : Gal(Ω F / F)}
    (hσ : σ ∈ decompositionSubgroup F W) (h1 : res K F σ = 1) : σ ∈ inertiaKernel K F := by
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_normalClosure
  refine ⟨W, P, hW, ⟨σ, hσ⟩, ?_, rfl⟩
  refine MonoidHom.mem_ker.mpr (RingEquiv.ext fun r => ?_)
  obtain ⟨x, rfl⟩ := residue_surjective r
  obtain ⟨c, hc, hxc⟩ := exists_residue_eq_of_liesOver hP hW x
  change (⟨σ, hσ⟩ : decompositionSubgroup F W) • residue W x = residue W x
  rw [hxc, ← ResidueField.residue_smul]
  congr 1
  refine Subtype.ext ?_
  change σ c = c
  rw [← res_apply_coe, h1]
  rfl

/-- Decomposition groups are closed in `Gal(Ω/F)`. -/
theorem isClosed_decompositionSubgroup (W : ValuationSubring (Ω F)) :
    IsClosed (decompositionSubgroup F W : Set Gal(Ω F / F)) := by
  have h : (decompositionSubgroup F W : Set Gal(Ω F / F)) =
      ⋂ x : Ω F, {σ : Gal(Ω F / F) | σ x ∈ W ↔ x ∈ W} := by
    ext σ
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hσ x
      conv_lhs => rw [← hσ]
      rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv,
        AlgEquiv.symm_apply_apply]
    · intro hσ
      ext y
      rw [mem_pointwise_smul_iff_inv_smul_mem, ← hσ, AlgEquiv.smul_def, AlgEquiv.aut_inv,
        AlgEquiv.apply_symm_apply]
  rw [h]
  refine isClosed_iInter fun x => ?_
  by_cases hx : x ∈ W
  · simp only [hx, iff_true]
    have h1 := isLocallyConstant_apply x ((W : Set (Ω F))ᶜ)
    rw [Set.preimage_compl] at h1
    exact isOpen_compl_iff.mp h1
  · simp only [hx, iff_false]
    exact (isLocallyConstant_apply x (W : Set (Ω F))).isClosed_compl

variable (K F) in
/-- **Point sections exist** over any field of characteristic zero: every rational place of
`F/K` has a point section. This covers the finite extensions of `ℚ_p` in the p-adic section
conjecture (Phase 2) as well as number fields. -/
theorem exists_pointSection_of_charZero [CharZero K] {P : Place K F} (hP : P.IsRational) :
    ∃ s : GaloisSection K F, IsPointSection K F P s := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  obtain ⟨W, hW⟩ := exists_liesOver P
  let D := decompositionSubgroup F W
  let f : D →* GK K F := (res K F).comp D.subtype
  have hf : Function.Surjective f := fun g => by
    obtain ⟨σ, hσ, h⟩ := exists_mem_decompositionSubgroup_res_eq_of_charZero hP hW g
    exact ⟨⟨σ, hσ⟩, h⟩
  let q : D →* Pi1 K F := (QuotientGroup.mk' (inertiaKernel K F)).comp D.subtype
  have hker : f.ker ≤ q.ker := fun σ hσ => by
    simp only [MonoidHom.mem_ker, q, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact mem_inertiaKernel_of_res_eq_one hP hW σ.2 hσ
  let s : GK K F →* Pi1 K F := f.liftOfSurjective hf ⟨q, hker⟩
  have hs : ∀ σ : D, s (f σ) = q σ := fun σ =>
    f.liftOfRightInverse_comp_apply _ _ ⟨q, hker⟩ σ
  have hfc : Continuous f := (continuous_res K F).comp continuous_subtype_val
  have : CompactSpace D :=
    isCompact_iff_compactSpace.mp (isClosed_decompositionSubgroup W).isCompact
  have hquot : Topology.IsQuotientMap f := hfc.isClosedMap.isQuotientMap hfc hf
  have hsc : Continuous s := by
    rw [hquot.continuous_iff]
    have : (s ∘ f) = q := funext hs
    rw [this]
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  refine ⟨⟨⟨s, hsc⟩, fun g σ hσ => ?_⟩, W, hW, fun g => ?_⟩
  · obtain ⟨τ, rfl⟩ := hf g
    have h : (σ : Pi1 K F) = (τ : Gal(Ω F / F)) := by
      rw [hσ]
      exact hs τ
    have h' := inertiaKernel_le_ker_res (QuotientGroup.eq.mp h.symm)
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h'
    exact h'.symm
  · obtain ⟨τ, rfl⟩ := hf g
    exact ⟨τ, τ.2, (hs τ).symm⟩

variable (K F) in
/-- **Point sections exist.** Every rational place of `F/K` has a point section. -/
theorem exists_pointSection [NumberField K] {P : Place K F} (hP : P.IsRational) :
    ∃ s : GaloisSection K F, IsPointSection K F P s :=
  exists_pointSection_of_charZero K F hP

end SectionConjecture
