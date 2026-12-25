import SectionConjecture.PartI.NormalizerDescent
import SectionConjecture.PartI.CoverDescent
import SectionConjecture.PartI.PointedRestriction
import SectionConjecture.PartI.OuterGalS

/-!
# Descending the section along a descent of the curve

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.156–162) descends a geometrically abelian section
`f` over a number field `K` to a section `fE` over a subfield `E`, once the curve has descended.
The setting is that of `PartI.CurveDescent`: `FE/E` is the function field of a curve, and
`e : Ω_{FE} ≃ Ω_F` is an identification of algebraic closures that is the inclusion `E ⊆ K` on
constants and carries `FE` into `F`, with `F = K · e(FE)`.

* `constRes`: the inclusion `G_K → G_E` on constants, induced by conjugation `σ ↦ e⁻¹ σ e`
  (`constRes_res`). It is injective and continuous, and its image contains an open subgroup
  (`exists_isOpen_le_range`).
* `exists_pi1_descent`: through `e`, `π₁` over `K` is a subgroup of `π₁` over `E` lying over
  `G_K`, with the same geometric subgroup (`exists_pi1_restriction`).
* `exists_sectionDescent`: the normalizer argument (`exists_descended_section`) gives the section
  over `E`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IntermediateField

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K} {FE : Type} [Field FE] [Algebra E FE]
  {e : Ω FE ≃+* Ω F}
  (he : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y)
  (hc : ∀ a : E, e (algebraMap FE (Ω FE) (algebraMap E FE a)) = algebraMap K (Ω F) a)

section Constants

include hc in
/-- `e` carries elements algebraic over `E` to elements algebraic over `K`. -/
theorem isAlgebraic_apply_of_descent {z : Ω FE} (hz : IsAlgebraic E z) : IsAlgebraic K (e z) :=
  isAlgebraic_apply_of_constants e (algebraMap E K) hc hz

omit [Algebra K F] in
/-- `e⁻¹` carries elements algebraic over `ℚ` to elements algebraic over `E`. -/
theorem isAlgebraic_symm_apply_of_rat [CharZero F] [CharZero FE] (e : Ω FE ≃+* Ω F) {z : Ω F}
    (hz : IsAlgebraic ℚ z) :
    IsAlgebraic E (e.symm z) :=
  (hz.algHom (RingHom.toRatAlgHom (e.symm : Ω F →+* Ω FE))).tower_top E

/-- The constants `K̄` of `Ω_F` are carried by `e⁻¹` into the constants of `Ω_{FE}`. -/
theorem symm_apply_mem_kbar [NumberField K] [CharZero F] [CharZero FE] (e : Ω FE ≃+* Ω F)
    (c : Kbar K F) : e.symm (c : Ω F) ∈ Kbar E FE :=
  mem_algebraicClosure_iff.mpr (isAlgebraic_symm_apply_of_rat e
    ((mem_algebraicClosure_iff.mp c.2).restrictScalars ℚ))

end Constants

section Conj

variable (hgen : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x)))

omit [CharZero K] in
include hgen in
/-- An automorphism of `Ω_{FE}` over `FE` whose conjugate by `e` fixes `K` is conjugate to an
automorphism of `Ω_F` over `F`, since `F = K · e(FE)`. -/
theorem exists_conjGal_eq_of_fixes (σE : Gal(Ω FE / FE))
    (hK : ∀ k : K, σE (e.symm (algebraMap K (Ω F) k)) = e.symm (algebraMap K (Ω F) k)) :
    ∃ σ : Gal(Ω F / F), conjGal e he σ = σE := by
  let ρ : Ω F ≃+* Ω F := e.symm.trans (σE.toRingEquiv.trans e)
  have hρ (x : Ω F) : ρ x = e (σE (e.symm x)) := rfl
  have hle : (IntermediateField.adjoin K
      (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x))).toSubfield ≤
      (ρ : Ω F →+* Ω F).eqLocusField (RingHom.id _) := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨k, rfl⟩
      change ρ _ = _
      rw [hρ, hK, e.apply_symm_apply]
      rfl
    · rintro _ ⟨x, rfl⟩
      change ρ _ = _
      rw [hρ, e.symm_apply_apply, σE.commutes]
      rfl
  let σ : Gal(Ω F / F) := AlgEquiv.ofRingEquiv (f := ρ) fun y ↦ hle (hgen y)
  refine ⟨σ, AlgEquiv.ext fun x ↦ ?_⟩
  rw [conjGal_apply]
  change e.symm (ρ (e x)) = σE x
  rw [hρ, e.symm_apply_apply, e.symm_apply_apply]

end Conj

section Res

variable (hF : IsCurveFunctionField K F)

include hc in
/-- Conjugation by `e` preserves the geometric part. -/
theorem res_conjGal_eq_one_of_descent {σ : Gal(Ω F / F)} (hσ : res K F σ = 1) :
    res E FE (conjGal e he σ) = 1 :=
  res_conjGal_eq_one e he (fun _ hz ↦ isAlgebraic_apply_of_descent hc hz) hσ

/-- The inclusion `G_K → G_E` on constants, induced by conjugation with `e`: the restriction of
`e⁻¹ σ e` to the constants of `Ω_{FE}` depends only on the restriction of `σ` to `K̄`. -/
def constRes : GK K F →* GK E FE :=
  (res K F).liftOfRightInverse (Function.surjInv (surjective_res_of_curve hF))
    (Function.rightInverse_surjInv _)
    ⟨(res E FE).comp (conjGal e he), fun _ hσ ↦
      MonoidHom.mem_ker.mpr (res_conjGal_eq_one_of_descent he hc (MonoidHom.mem_ker.mp hσ))⟩

/-- `constRes` is defined by restricting the conjugate `e⁻¹ σ e` to the constants. -/
theorem constRes_res (σ : Gal(Ω F / F)) :
    constRes he hc hF (res K F σ) = res E FE (conjGal e he σ) :=
  (res K F).liftOfRightInverse_comp_apply _ _ _ σ

/-- The inclusion on constants is injective. -/
theorem constRes_injective [NumberField K] [CharZero FE] :
    Function.Injective (constRes he hc hF) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  refine (injective_iff_map_eq_one _).mpr fun g hg ↦ ?_
  obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
  rw [constRes_res] at hg
  refine AlgEquiv.ext fun c ↦ Subtype.ext ?_
  have h := res_apply_coe E FE (conjGal e he σ) ⟨_, symm_apply_mem_kbar e c⟩
  rw [hg, AlgEquiv.one_apply, conjGal_apply, e.apply_symm_apply] at h
  rw [res_apply_coe, AlgEquiv.one_apply]
  exact (e.symm.injective h).symm

/-- The inclusion on constants is continuous. -/
theorem continuous_constRes : Continuous (constRes he hc hF) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have hres := continuous_res K F
  have hquot := hres.isClosedMap.isQuotientMap hres (surjective_res_of_curve hF)
  refine hquot.continuous_iff.mpr ?_
  have heq : ⇑(constRes he hc hF) ∘ ⇑(res K F) = ⇑(res E FE) ∘ ⇑(conjGal e he) :=
    funext fun σ ↦ constRes_res he hc hF σ
  rw [heq]
  exact (continuous_res E FE).comp (continuous_conjGal e he)

variable (hgen : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x)))

include hgen in
/-- An automorphism of `Ω_{FE}` over `FE` whose restriction to the constants comes from `G_K` is
conjugate by `e` to an automorphism of `Ω_F` over `F`. -/
theorem exists_conjGal_eq_of_mem_range [NumberField K] [CharZero FE] (σE : Gal(Ω FE / FE))
    (h : res E FE σE ∈ (constRes he hc hF).range) : ∃ σ, conjGal e he σ = σE := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨g, hg⟩ := h
  obtain ⟨σ₀, rfl⟩ := surjective_res_of_curve hF g
  rw [constRes_res] at hg
  refine exists_conjGal_eq_of_fixes he hgen σE fun k ↦ ?_
  have h1 := res_apply_coe E FE σE ⟨_, symm_apply_mem_kbar e ⟨_, (Kbar K F).algebraMap_mem k⟩⟩
  rw [← hg, res_apply_coe, conjGal_apply, e.apply_symm_apply] at h1
  have hσ₀ : σ₀ (algebraMap K (Ω F) k) = algebraMap K (Ω F) k := by
    rw [IsScalarTower.algebraMap_apply K F (Ω F), σ₀.commutes]
  calc σE (e.symm (algebraMap K (Ω F) k)) = e.symm (σ₀ (algebraMap K (Ω F) k)) := h1.symm
    _ = e.symm (algebraMap K (Ω F) k) := by rw [hσ₀]

include hgen in
/-- The image of `G_K` in `G_E` contains an open subgroup: the subgroup fixing `e⁻¹(α)`, for a
primitive element `α` of `K/ℚ`. -/
theorem exists_isOpen_le_range [NumberField K] [CharZero FE] (hFE : IsCurveFunctionField E FE) :
    ∃ H : Subgroup (GK E FE), IsOpen (H : Set (GK E FE)) ∧ H ≤ (constRes he hc hF).range := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  let a : Kbar E FE :=
    ⟨e.symm (algebraMap K (Ω F) α), symm_apply_mem_kbar e ⟨_, (Kbar K F).algebraMap_mem α⟩⟩
  have : FiniteDimensional E E⟮a⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine ⟨E⟮a⟯.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen _, fun g hg ↦ ?_⟩
  obtain ⟨σE, rfl⟩ := surjective_res_of_curve hFE g
  have hfix : σE (e.symm (algebraMap K (Ω F) α)) = e.symm (algebraMap K (Ω F) α) := by
    have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg a
      (IntermediateField.mem_adjoin_simple_self E a)
    have h2 := congrArg Subtype.val h1
    rwa [res_apply_coe] at h2
  let φ₁ : K →+* Ω FE :=
    (σE : Ω FE →+* Ω FE).comp ((e.symm : Ω F →+* Ω FE).comp (algebraMap K (Ω F)))
  let φ₂ : K →+* Ω FE := (e.symm : Ω F →+* Ω FE).comp (algebraMap K (Ω F))
  have hle : (ℚ⟮α⟯).toSubfield ≤ φ₁.eqLocusField φ₂ := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨q, rfl⟩
      exact DFunLike.congr_fun (RingHom.ext_rat (φ₁.comp (algebraMap ℚ K))
        (φ₂.comp (algebraMap ℚ K))) q
    · rintro _ rfl
      exact hfix
  have hK (k : K) : σE (e.symm (algebraMap K (Ω F) k)) = e.symm (algebraMap K (Ω F) k) :=
    hle (show k ∈ ℚ⟮α⟯ by rw [hα]; exact IntermediateField.mem_top)
  obtain ⟨σ, hσ⟩ := exists_conjGal_eq_of_fixes he hgen σE hK
  exact ⟨res K F σ, by rw [constRes_res, hσ]⟩

end Res

section Pi1

variable (hF : IsCurveFunctionField K F)
  (hgen : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x)))

include hc in
/-- `e` is the inclusion `E ⊆ K` on constants, as ring homomorphisms. -/
theorem algebraMap_comp_eq_of_descent :
    (algebraMap K (Ω F)).comp (algebraMap E K) =
      (e : Ω FE →+* Ω F).comp (algebraMap E (Ω FE)) := by
  ext a
  rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply E FE (Ω FE)]
  exact (hc a).symm

include he hgen in
/-- `F = K · e(FE)`, as subfields of `Ω_F`. -/
theorem fieldRange_eq_of_descent [CharZero FE] :
    (algebraMap F (Ω F)).fieldRange = (algebraMap K (Ω F)).fieldRange ⊔
      (IntermediateField.fixedField ((⊤ : OpenSubgroup (Pi1 E FE)).toSubgroup.comap
        (QuotientGroup.mk' (inertiaKernel E FE)))).toSubfield.map (e : Ω FE →+* Ω F) := by
  have htop : (IntermediateField.fixedField ((⊤ : OpenSubgroup (Pi1 E FE)).toSubgroup.comap
      (QuotientGroup.mk' (inertiaKernel E FE)))).toSubfield =
        (algebraMap FE (Ω FE)).fieldRange := by
    rw [show (⊤ : OpenSubgroup (Pi1 E FE)).toSubgroup = ⊤ from rfl, Subgroup.comap_top]
    ext x
    change x ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(Ω FE / FE)) ↔
      x ∈ Set.range (algebraMap FE (Ω FE))
    rw [IntermediateField.mem_fixedField_iff, InfiniteGalois.mem_range_algebraMap_iff_fixed]
    exact ⟨fun h σ ↦ h σ (Subgroup.mem_top _), fun h σ _ ↦ h σ⟩
  rw [htop]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨y, rfl⟩
    have h := hgen y
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at h
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_) h
    · rintro _ ⟨k, rfl⟩
      exact le_sup_left (a := (algebraMap K (Ω F)).fieldRange) ⟨k, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact le_sup_right (b := (algebraMap FE (Ω FE)).fieldRange.map (e : Ω FE →+* Ω F))
        ⟨_, ⟨x, rfl⟩, rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨algebraMap K F k, (IsScalarTower.algebraMap_apply K F (Ω F) k).symm⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, hy⟩ := he x
    exact ⟨y, hy.symm⟩

include hgen in
/-- **Comparison of fundamental groups** (draft Lemma 8.2, `lem:graph`). Through `e`, `π₁` over
`K` is a subgroup of `π₁` over `E` lying over `G_K ⊆ G_E`, with the same geometric subgroup. The
inclusion is induced by conjugation `σ ↦ e⁻¹ σ e` (`exists_pi1_restriction`). -/
theorem exists_pi1_descent [NumberField K] [CharZero FE] (hFE : IsCurveFunctionField E FE) :
    ∃ ι : Pi1 K F →ₜ* Pi1 E FE, Function.Injective ι ∧
      (pi1Res K F).ker.map ι.toMonoidHom = (pi1Res E FE).ker ∧
      (∀ x, pi1Res E FE (ι x) = constRes he hc hF (pi1Res K F x)) ∧
      ∀ σ, (conjGal e he σ : Pi1 E FE) = ι (σ : Pi1 K F) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hi := algebraMap_comp_eq_of_descent (e := e) hc
  have hH : (⊤ : OpenSubgroup (Pi1 E FE)).toSubgroup.map (pi1Res E FE) = ⊤ := by
    rw [show (⊤ : OpenSubgroup (Pi1 E FE)).toSubgroup = ⊤ from rfl, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (surjective_pi1Res hFE)
  have hker : (inertiaKernel E FE).comap (conjGal e he) = inertiaKernel K F := by
    refine le_antisymm (fun σ hσ ↦ ?_) (inertiaKernel_le_comap_restriction hFE (algebraMap E K)
      (e : Ω FE →+* Ω F) hi (conjGal e he) (continuous_conjGal e he) (apply_conjGal e he))
    have hr : res K F σ = 1 := by
      apply constRes_injective he hc hF
      rw [constRes_res, map_one]
      exact inertiaKernel_le_ker_res hσ
    exact mem_inertiaKernel_of_geometric_restriction hFE ⊤ hH hF (algebraMap E K)
      (e : Ω FE →+* Ω F) hi (fieldRange_eq_of_descent he hgen) σ hr (conjGal e he σ) hσ
      (apply_conjGal e he σ)
  have hgeom (σE : Gal(Ω FE / FE)) (hσE : σE ∈ (res E FE).ker) :
      ∃ σ ∈ (res K F).ker, conjGal e he σ = σE := by
    have h1 : res E FE σE ∈ (constRes he hc hF).range := by
      rw [MonoidHom.mem_ker.mp hσE]
      exact Subgroup.one_mem _
    obtain ⟨σ, rfl⟩ := exists_conjGal_eq_of_mem_range he hc hF hgen _ h1
    refine ⟨σ, MonoidHom.mem_ker.mpr (constRes_injective he hc hF ?_), rfl⟩
    rw [constRes_res, map_one]
    exact MonoidHom.mem_ker.mp hσE
  obtain ⟨ι, hιi, hιg, hιcomm, -, hιj⟩ := exists_pi1_restriction ⊤ (constRes he hc hF)
    (conjGal e he) (continuous_conjGal e he) (fun σ ↦ (constRes_res he hc hF σ).symm)
    (surjective_res_of_curve hF) (fun _ ↦ Subgroup.mem_top _) hker (fun σ hσ _ ↦ hgeom σ hσ)
  rw [show (⊤ : OpenSubgroup (Pi1 E FE)).toSubgroup = ⊤ from rfl, inf_top_eq] at hιg
  exact ⟨ι, hιi, hιg, hιcomm, hιj⟩

end Pi1

/-- **`Δ'` along the comparison of fundamental groups.** Let `ι : π₁(K) → π₁(E)` be an injective
continuous homomorphism carrying the geometric subgroup onto the geometric subgroup, as given by
`exists_pi1_descent`. Then `Δ'` over `K`, the closure of the commutator subgroup of the
geometric fundamental group, is the preimage of `Δ'` over `E`. The image of `Δ'` over `K` is
compact, hence closed, and contains the commutator subgroup over `E`. -/
theorem mem_closure_commutator_iff_of_pi1_descent [CharZero F] (ι : Pi1 K F →ₜ* Pi1 E FE)
    (hιi : Function.Injective ι)
    (hιker : (pi1Res K F).ker.map ι.toMonoidHom = (pi1Res E FE).ker) (x : Pi1 K F) :
    ι x ∈ (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure ↔
      x ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have := compactSpace_pi1 K F
  have := t2Space_pi1 E FE
  set DK := (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure
  set DE := (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure
  have hDKc : IsClosed (DK : Set (Pi1 K F)) := Subgroup.isClosed_topologicalClosure _
  have hDEc : IsClosed (DE : Set (Pi1 E FE)) := Subgroup.isClosed_topologicalClosure _
  have hcomm_map : ⁅(pi1Res K F).ker, (pi1Res K F).ker⁆.map ι.toMonoidHom =
      ⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ := by
    rw [Subgroup.map_commutator, hιker]
  constructor
  · intro hx
    have hle : DE ≤ DK.map ι.toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ ?_ ?_
      · rw [← hcomm_map]
        exact Subgroup.map_mono (Subgroup.le_topologicalClosure _)
      · rw [Subgroup.coe_map]
        exact (hDKc.isCompact.image ι.continuous).isClosed
    obtain ⟨y, hy, hyx⟩ := hle hx
    rwa [← hιi hyx]
  · intro hx
    have hle : DK ≤ DE.comap ι.toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ ?_ (hDEc.preimage ι.continuous)
      rw [← Subgroup.map_le_iff_le_comap, hcomm_map]
      exact Subgroup.le_topologicalClosure _
    exact hle hx

section Section

variable (hF : IsCurveFunctionField K F)
  (hgen : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x)))

include he hc hF hgen in
/-- **The section descends along a descent of the curve** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.156–162: "In the geometrically abelian arithmetic fundamental group over `F`, the
normalizer of `s_L(G_L)` maps onto `G_F` … Thus the normalizer itself is the image of a section
over `F`, recovering our section up to conjugacy over `K`"). Write `Δ'` for the closure of the
commutator subgroup of the geometric fundamental group, over `K` and over `E`. Let `f` be a
continuous section over `K`, a homomorphism modulo `Δ'`. Suppose that no geometric element
outside `Δ'` commutes with `f` modulo `Δ'` over an open subgroup of `G_K`, and that conjugation by
each `τ ∈ Gal(Ω_{FE}/FE)`, transported by `e`, carries `f` to a geometric conjugate of `f` modulo
`Δ'`. Then there is a continuous section `fE` over `E`, a homomorphism modulo `Δ'`, whose base
change to `K` is `f` modulo `Δ'`.

The proof. Through `e`, `π₁` over `K` is a subgroup of `π₁` over `E` with the same geometric part
(`exists_pi1_descent`), so `Δ'` over `K` is the preimage of `Δ'` over `E`. Take an open normal
subgroup `H` of `G_E` inside `G_K` (`exists_isOpen_le_range`) and apply the normalizer argument
(`exists_descended_section`). -/
theorem exists_sectionDescent [NumberField K] (hFE : IsCurveFunctionField E FE)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hcent : ∀ (U : OpenSubgroup (GK K F)) (a : Pi1 K F), a ∈ (pi1Res K F).ker →
      (∀ g ∈ U, a * f g * a⁻¹ * (f g)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) →
      a ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hconj : ∀ τ : Gal(Ω FE / FE), ∃ δ ∈ (pi1Res K F).ker, ∀ σ σ' : Gal(Ω F / F),
      (∀ x, σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x)))) →
      (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure →
      (σ' : Pi1 K F) * (δ * f (res K F σ') * δ⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ fE : GK E FE → Pi1 E FE, Continuous fE ∧ (∀ g, pi1Res E FE (fE g) = g) ∧
      (∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure) ∧
      ∀ (σ : Gal(Ω F / F)) (τ : Gal(Ω FE / FE)), (∀ x, e (τ x) = σ (e x)) →
        ((σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
            (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ↔
          (τ : Pi1 E FE) * (fE (res E FE τ))⁻¹ ∈
            (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero FE := charZero_of_injective_algebraMap (algebraMap E FE).injective
  have := compactSpace_pi1 E FE
  have := compactSpace_pi1 K F
  have := totallyDisconnectedSpace_pi1 E FE
  have := t2Space_pi1 E FE
  have : T2Space (GK E FE) := krullTopology_t2
  set γ := constRes he hc hF with hγ
  have hγi := constRes_injective he hc hF
  have hγc := continuous_constRes he hc hF
  obtain ⟨ι, hιi, hιker, hιcomm, hιj⟩ := exists_pi1_descent he hc hF hgen hFE
  set DK := (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure
    with hDK
  set DE := (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure
    with hDE
  have : DE.Normal := Subgroup.is_normal_topologicalClosure _
  have hDEc : IsClosed (DE : Set (Pi1 E FE)) := Subgroup.isClosed_topologicalClosure _
  have hDEle : DE ≤ (pi1Res E FE).ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _)
      (isClosed_ker_pi1Res E FE)
  -- `Δ'` over `K` is the preimage of `Δ'` over `E`.
  have hιD := mem_closure_commutator_iff_of_pi1_descent ι hιi hιker
  -- An open normal subgroup of `G_E` inside `G_K`.
  obtain ⟨H₀, hH₀o, hH₀le⟩ := exists_isOpen_le_range he hc hF hgen hFE
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hH₀o H₀.one_mem
  have hNle : N.toSubgroup ≤ γ.range := fun x hx ↦ hH₀le (hN hx)
  -- The normalizer argument.
  obtain ⟨fE, hfEc, hfEres, hfEab, hfE⟩ := exists_descended_section (pi1Res E FE)
    continuous_pi1Res (surjective_pi1Res hFE) DE hDEc hDEle γ hγi hγc (fun g ↦ ι (f g))
    (ι.continuous.comp hcont) (fun g ↦ by rw [hιcomm, hres]) (fun g h ↦ by
      rw [← map_mul, ← map_inv, ← map_mul, hιD]
      exact hab g h) N.toSubgroup N.toOpenSubgroup.isClosed hNle (fun a ha hca ↦ by
      have ha' : a ∈ (pi1Res K F).ker.map ι.toMonoidHom := hιker ▸ ha
      obtain ⟨b, hb, rfl⟩ := ha'
      refine (hιD b).mpr (hcent (N.toOpenSubgroup.comap γ hγc) b hb fun g hg ↦ ?_)
      have h := hca g hg
      change ι b * ι (f g) * (ι b)⁻¹ * (ι (f g))⁻¹ ∈ DE at h
      rwa [← hιD, map_mul, map_mul, map_mul, map_inv, map_inv])
    (fun y ↦ by
      obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨δ, hδ, hδc⟩ := hconj τ
      refine ⟨ι δ, ?_, fun g g' hg hg' ↦ ?_⟩
      · rw [MonoidHom.mem_ker, hιcomm, MonoidHom.mem_ker.mp hδ, map_one]
      obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (f g)
      have hσres : res K F σ = g := by
        have h1 := congrArg (pi1Res K F) hσ
        rwa [hres] at h1
      have hrange : res E FE (τ * conjGal e he σ * τ⁻¹) ∈ γ.range := by
        rw [map_mul, map_mul, map_inv, ← constRes_res he hc hF, hσres]
        exact ⟨g', hg'⟩
      obtain ⟨σ', hσ'⟩ := exists_conjGal_eq_of_mem_range he hc hF hgen _ hrange
      have hσ'res : res K F σ' = g' := by
        apply hγi
        rw [hg', constRes_res, hσ', map_mul, map_mul, map_inv, ← constRes_res he hc hF, hσres]
        rfl
      have hrel (x : Ω F) : σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x))) := by
        have h1 := congrArg (fun φ : Gal(Ω FE / FE) ↦ φ (τ (e.symm x))) hσ'
        simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply,
          conjGal_apply, e.apply_symm_apply] at h1
        rw [← h1, e.apply_symm_apply]
      have h1 := hδc σ σ' hrel (by
        rw [hσres, hσ, mul_inv_cancel]
        exact Subgroup.one_mem _)
      rw [hσ'res] at h1
      have h2 := (hιD _).mpr h1
      rw [map_mul, map_inv, ← hιj, hσ', QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, hιj, hσ] at h2
      simpa only [map_mul, map_inv] using h2)
  refine ⟨fE, hfEc, hfEres, hfEab, fun σ τ hστ ↦ ?_⟩
  have hτ : τ = conjGal e he σ :=
    AlgEquiv.ext fun x ↦ by rw [conjGal_apply, ← hστ, e.symm_apply_apply]
  subst hτ
  rw [← constRes_res he hc hF σ, hιj σ,
    show ι σ * (fE (γ (res K F σ)))⁻¹ = ι ((σ : Pi1 K F) * (f (res K F σ))⁻¹) *
      (ι (f (res K F σ)) * (fE (γ (res K F σ)))⁻¹) by rw [map_mul, map_inv]; group,
    DE.mul_mem_cancel_right (hfE _), hιD]

end Section

end SectionConjecture.PartI
