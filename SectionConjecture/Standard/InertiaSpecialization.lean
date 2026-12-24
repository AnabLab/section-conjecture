import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.PartI.CurveRestriction
import SectionConjecture.PartI.InertiaProlongation
import SectionConjecture.PartI.InertiaModel
import SectionConjecture.Standard.MultiplicativeTate
import SectionConjecture.Standard.EtaleInertia

/-!
# Specialization of the geometric pro-`p` fundamental group over inertia

For `outerGK_inertia` (draft §5, splitglobal.tex l.103–108, "Outside `S` this outer action is
unramified by prime-to-residue-characteristic specialization [SGA 1, Exp. X]").

Let `W` be a place of `K̄` with residue characteristic `ℓ ≠ p`, at which the curve `X` with
function field `F` has a smooth proper model `𝒳`. The preimage in `π₁(X)` of the inertia group
`I_W ≤ G_K` (`inertiaPreimage`) is `π₁(X_{K^{sh}})`, where `K^{sh} = K̄^{I_W}` is the fraction
field of the strict henselization of `W ∩ K`. Specialization maps it to `π₁(𝒳_{s̄})`, and on
maximal pro-`p` quotients the specialization map `Δ_X = π₁(X_{K̄}) → π₁(𝒳_{s̄})` is an
isomorphism. The composite is a retraction of `inertiaPreimage` onto `Δ`.

Searched Mathlib, TauCeti and openai/math: none has étale fundamental groups of schemes, the
specialization map, or the Galois description of `π₁` of a model.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti AlgebraicGeometry CategoryTheory
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable (K F) in
/-- The preimage in `π₁(X)` of the inertia group of the place `W` of `K̄`: the arithmetic
fundamental group of `X` over the fixed field of the inertia group. -/
def inertiaPreimage (W : ValuationSubring (Kbar K F)) : Subgroup (Pi1 K F) :=
  ((ValuationSubring.inertiaSubgroup K W).map (W.decompositionSubgroup K).subtype).comap
    (pi1Res K F)

theorem ker_pi1Res_le_inertiaPreimage (W : ValuationSubring (Kbar K F)) :
    (pi1Res K F).ker ≤ inertiaPreimage K F W := fun x hx => by
  rw [inertiaPreimage, Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
  exact one_mem _

variable (K F) in
/-- The inertia elements over the place `W` of `K̄`: the images in `π₁(X)` of the inertia groups
in `Gal(Ω/F)` of the places `w` of `Ω` with `w ∩ K̄ = W`. -/
def inertiaOverSet (W : ValuationSubring (Kbar K F)) : Set (Pi1 K F) :=
  {x | ∃ w : ValuationSubring (Ω F), w.comap (algebraMap (Kbar K F) (Ω F)) = W ∧
    ∃ τ ∈ ValuationSubring.inertiaSubgroup F w, ((τ : Gal(Ω F / F)) : Pi1 K F) = x}

private theorem mem_nonunits_iff_inv_notMem {L : Type*} [Field L] (A : ValuationSubring L)
    (a : L) : a ∈ A.nonunits ↔ a = 0 ∨ a⁻¹ ∉ A := by
  rw [ValuationSubring.mem_nonunits_iff]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.mpr (by simpa using ha)),
    not_le]
  simp [ha]

private theorem mem_nonunits_comap {L L' : Type*} [Field L] [Field L'] (f : L →+* L')
    (A : ValuationSubring L') (a : L) : a ∈ (A.comap f).nonunits ↔ f a ∈ A.nonunits := by
  rw [mem_nonunits_iff_inv_notMem, mem_nonunits_iff_inv_notMem, ValuationSubring.mem_comap,
    map_inv₀, map_eq_zero]

/-- Inertia restricts to inertia: the inertia group of a place `w` of `Ω` over `W` maps into
`I_W` under `π₁(X) → G_K`. -/
theorem inertiaOverSet_subset (W : ValuationSubring (Kbar K F)) :
    inertiaOverSet K F W ⊆ inertiaPreimage K F W := by
  rintro _ ⟨w, rfl, τ, hτ, rfl⟩
  set ι := algebraMap (Kbar K F) (Ω F)
  set σ : Gal(Kbar K F / K) := res K F τ
  have hσ (c : Kbar K F) : ι (σ c) = (τ : Gal(Ω F / F)) (ι c) := res_apply_coe K F τ c
  have hmem (x : Ω F) : (τ : Gal(Ω F / F)) x ∈ w ↔ x ∈ w := by
    have h := ValuationSubring.smul_mem_pointwise_smul_iff (g := (τ : Gal(Ω F / F))) (S := w)
      (x := x)
    rwa [show (τ : Gal(Ω F / F)) • w = w from τ.2] at h
  have hd : σ ∈ (w.comap ι).decompositionSubgroup K := by
    rw [MulAction.mem_stabilizer_iff]
    ext c
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
      ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hmem, ← hσ, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply]
  refine ⟨⟨σ, hd⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  ext y
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective y
  change (⟨σ, hd⟩ : (w.comap ι).decompositionSubgroup K) • IsLocalRing.residue _ y =
    IsLocalRing.residue _ y
  rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff,
    mem_nonunits_comap]
  have hy : ι y ∈ w := y.2
  have h := congrArg (fun e : RingAut (IsLocalRing.ResidueField w) =>
    e (IsLocalRing.residue w ⟨ι y, hy⟩)) (MonoidHom.mem_ker.mp hτ)
  change τ • IsLocalRing.residue w ⟨ι y, hy⟩ = IsLocalRing.residue w ⟨ι y, hy⟩ at h
  rw [← IsLocalRing.ResidueField.residue_smul, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff] at h
  convert h using 1
  change ι (σ y - y) = _
  rw [map_sub, hσ]
  rfl

variable (K F) in
/-- The closed normal subgroup of `π₁(X_{K^{sh}}) = inertiaPreimage K F W` generated by the
inertia groups of the places of `Ω` over `W` (all of `inertiaOverSet` lies in `inertiaPreimage`,
`inertiaOverSet_subset`). For a smooth proper model `𝒳` of `X` over `W ∩ K`, it is the kernel of
`π₁(X_{K^{sh}}) → π₁(𝒳_{O^{sh}})`. -/
def specialInertia (W : ValuationSubring (Kbar K F)) : Subgroup (inertiaPreimage K F W) :=
  (Subgroup.normalClosure (Subtype.val ⁻¹' inertiaOverSet K F W)).topologicalClosure

instance (W : ValuationSubring (Kbar K F)) : (specialInertia K F W).Normal :=
  Subgroup.is_normal_topologicalClosure _

section

open IsLocalRing
open scoped SectionConjecture.Standard.GeometricTower

private theorem sup_of_lift (W : ValuationSubring (Kbar K F))
    (hlift : ∀ σ ∈ (W.inertiaSubgroup K).map (W.decompositionSubgroup K).subtype,
      ∃ x ∈ inertiaOverSet K F W, pi1Res K F x = σ) :
    (pi1Res K F).ker.subgroupOf (inertiaPreimage K F W) ⊔ specialInertia K F W = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨x, hx, h⟩ := hlift (pi1Res K F g.val) g.property
  let y : inertiaPreimage K F W := ⟨x, inertiaOverSet_subset W hx⟩
  have hy : y ∈ specialInertia K F W :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hx)
  have he : g * y⁻¹ ∈ (pi1Res K F).ker.subgroupOf (inertiaPreimage K F W) := by
    change pi1Res K F (g.val * x⁻¹) = 1
    rw [map_mul, map_inv, h, mul_inv_cancel]
  simpa only [inv_mul_cancel_right] using Subgroup.mul_mem_sup he hy

private theorem inertia_of_restrict {E : Type} [Field E] (V : ValuationSubring E)
    (σ : E →+* E) (t : V →+* V)
    (ht : (algebraMap V E).comp t = σ.comp (algebraMap V E))
    (hr : (residue V).comp t = residue V) :
    (∀ x : E, σ x ∈ V ↔ x ∈ V) ∧ ∀ x : V, V.valuation (σ x.val - x.val) < 1 := by
  have he (x : V) : (t x : E) = σ x := DFunLike.congr_fun ht x
  have hs (x : V) : residue V (t x) = residue V x := DFunLike.congr_fun hr x
  constructor
  · intro x
    refine ⟨fun hx ↦ ?_, fun h ↦ (he ⟨x, h⟩) ▸ (t ⟨x, h⟩).property⟩
    by_contra hn
    have hx0 : x ≠ 0 := fun h ↦ hn (h ▸ V.zero_mem)
    let y : V := ⟨x⁻¹, (V.mem_or_inv_mem x).resolve_left hn⟩
    have hy : residue V y = 0 := by
      rw [residue_eq_zero_iff, V.valuation_lt_one_iff]
      change V.valuation x⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_not_ge ((V.valuation_le_one_iff x).not.mpr hn))
    have hprod : t y * (⟨σ x, hx⟩ : V) = 1 := by
      apply Subtype.ext
      change (t y : E) * σ x = 1
      rw [he, ← map_mul, show y.val * x = 1 from inv_mul_cancel₀ hx0, map_one]
    have heq := congrArg (residue V) hprod
    rw [map_mul, hs, hy, zero_mul, map_one] at heq
    exact zero_ne_one heq
  · intro x
    rw [← he]
    apply (V.valuation_lt_one_iff (t x - x)).mp
    rw [← residue_eq_zero_iff, map_sub, hs, sub_self]

section
variable {X : SmoothProjCurve K} (W : ValuationSubring (Kbar K F))
  (𝒳 : X.GoodModel (W.comap (algebraMap K (Kbar K F))))
local notation "E" => GeometricTower.base K F

private theorem fixed_residue_point
    (V : ValuationSubring E) (hV : V.comap (algebraMap (Kbar K F) E) = W)
    [IsLocalHom (integralMap hV)] (φ : Spec (.of V) ⟶ (inertiaModel W 𝒳).left)
    (hφ : φ ≫ (inertiaModel W 𝒳).hom = Spec.map (CommRingCat.ofHom (integralMap hV)))
    (r : W →+* W) (h : r.comp (inertiaModelRingMap W) = inertiaModelRingMap W)
    (hr : ∀ x : W, residue W (r x) = residue W x) :
    Spec.map (CommRingCat.ofHom (residue V)) ≫ φ ≫ inertiaModelMap W 𝒳 r h =
      Spec.map (CommRingCat.ofHom (residue V)) ≫ φ := by
  have hv : ((residue V).comp (integralMap hV)).comp r = (residue V).comp (integralMap hV) := by
    ext x
    change residue V (integralMap hV (r x)) = residue V (integralMap hV x)
    rw [← ResidueField.map_residue (integralMap hV),
      ← ResidueField.map_residue (integralMap hV), hr]
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Category.assoc, inertiaModelMap_fst, Category.assoc]
  · change (_ ≫ φ ≫ _) ≫ (inertiaModel W 𝒳).hom = (_ ≫ φ) ≫ (inertiaModel W 𝒳).hom
    rw [Category.assoc, Category.assoc, inertiaModelMap_snd, Category.assoc, ← Category.assoc φ,
      hφ, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hv

private theorem lift_from_model [CharZero K] (hF : IsCurveFunctionField K F)
    (η : SAV.spec K F ⟶ X.toOver)
    (V : ValuationSubring E) (hV : V.comap (algebraMap (Kbar K F) E) = W)
    [IsLocalHom (integralMap hV)] (φ : Spec (.of V) ⟶ (inertiaModel W 𝒳).left)
    [IsIso (φ.stalkMap (closedPoint V))]
    (hgen : Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ φ =
      inertiaModelGenericPoint W 𝒳 η)
    (hφ : φ ≫ (inertiaModel W 𝒳).hom = Spec.map (CommRingCat.ofHom (integralMap hV)))
    (σ : GK K F) (hσ : ∀ x, σ x ∈ W ↔ x ∈ W) (hI : ∀ x ∈ W, W.valuation (σ x - x) < 1) :
    ∃ x ∈ inertiaOverSet K F W, pi1Res K F x = σ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨τ, hτ⟩ := surjective_res_of_curve hF σ
  have : IsGalois F E := by
    rw [← InfiniteGalois.normal_iff_isGalois, GeometricTower.fixing_base]
    infer_instance
  let e := τ.restrictNormal E
  have he (x : E) : τ (algebraMap E (Ω F) x) = algebraMap E (Ω F) (e x) :=
    (AlgEquiv.restrictNormal_apply E τ x).symm
  have hec (x : Kbar K F) : e (algebraMap (Kbar K F) E x) = algebraMap (Kbar K F) E (σ x) := by
    apply (algebraMap E (Ω F)).injective
    rw [← he, ← hτ]
    exact (res_apply_coe K F τ x).symm
  let r := (restrictValuationSubring σ hσ).toRingHom
  have hr : r.comp (inertiaModelRingMap W) = inertiaModelRingMap W :=
    restrictValuationSubring_comp_integralMap rfl σ hσ
  let f := inertiaModelMap W 𝒳 r hr
  have hcomm : Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ φ =
      Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ φ ≫ f := by
    rw [← Category.assoc _ φ, hgen]
    exact inertiaModelGenericPoint_comm W 𝒳 η r hr _ (RingHom.ext e.commutes)
      (RingHom.ext fun x ↦ hec x.val)
  have hres (x : W) : residue W (r x) = residue W x := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff]
    exact hI x x.property
  obtain ⟨t, ht, ht'⟩ := exists_restrict_of_fixed_specialization V φ f _ hcomm
    (fixed_residue_point W 𝒳 V hV φ hφ r hr hres)
  obtain ⟨heV, heI⟩ := inertia_of_restrict V _ t ht ht'
  have : IsAlgClosure E (Ω F) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  obtain ⟨w, g, hw, hg, hge⟩ := PartI.exists_inertia_lift_of_valuation τ e he V heV heI
  refine ⟨(g.val : Pi1 K F), ⟨w, ?_, g, hg, rfl⟩, ?_⟩
  · rw [IsScalarTower.algebraMap_eq (Kbar K F) E (Ω F), ← ValuationSubring.comap_comap, hw, hV]
  · change res K F g.val = σ
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rw [res_apply_coe]
    exact (hge (algebraMap (Kbar K F) E x)).trans (congrArg (algebraMap E (Ω F)) (hec x))

end

end

/-- In the specialization argument of draft §5 (`splitglobal.tex` l.103–108), suppose the
preimage of inertia fixes the point of the proper model under `y`. Then every element of
`specialInertia` has a Galois representative fixing `y` on the proper étale cover. -/
theorem exists_lift_fixing_of_mem_specialInertia [CharZero F]
    (W : ValuationSubring (Kbar K F)) {R : Type} [CommRing R] (b : R →+* W)
    {X Y : Scheme.{0}} (π : X ⟶ Spec (.of R)) [IsProper π] (q : Y ⟶ X) [IsProper q] [Etale q]
    (y : Spec (.of (Ω F)) ⟶ Y)
    (hbase : y ≫ q ≫ π = Spec.map (CommRingCat.ofHom
      ((algebraMap (Kbar K F) (Ω F)).comp (W.subtype.comp b))))
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ inertiaPreimage K F W →
      galSpec σ ≫ y ≫ q = y ≫ q)
    (d : inertiaPreimage K F W) (hd : d ∈ specialInertia K F W) :
    ∃ σ : Gal(Ω F / F), (σ : Pi1 K F) = d.val ∧ galSpec σ ≫ y = y := by
  let φ := QuotientGroup.mk' (inertiaKernel K F)
  let H := (geometricPointStabilizer F y).map φ
  have := t2Space_pi1 K F
  have hφ : Continuous φ := QuotientGroup.continuous_mk
  have hH : IsClosed (H : Set (Pi1 K F)) :=
    ((isClosed_geometricPointStabilizer F y).isCompact.image hφ).isClosed
  have hle : specialInertia K F W ≤ H.comap (inertiaPreimage K F W).subtype := by
    refine Subgroup.topologicalClosure_minimal _ ?_ (hH.preimage continuous_subtype_val)
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro x hx
    obtain ⟨a, ha, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
    obtain ⟨w, hw, τ, hτ, hτa⟩ := ha
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective c.val
    -- Apply the valuative lemma to the translate of y lying over the same point of X.
    let z := galSpec σ⁻¹ ≫ y
    have hz : z ≫ q = y ≫ q := by
      dsimp only [z]
      rw [Category.assoc]
      apply hfix
      rw [QuotientGroup.mk_inv, hσ]
      exact inv_mem c.property
    have hτz : galSpec τ.val ≫ z = z := by
      refine inertia_fixes_of_finite_etale w τ hτ π q z ((integralMap hw).comp b) ?_ ?_
      · rw [← Category.assoc, hz, Category.assoc, hbase, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc b (integralMap hw),
          algebraMap_comp_integralMap hw]
        rfl
      · rw [hz]
        apply hfix
        rw [hτa]
        exact a.property
    refine ⟨σ * τ.val * σ⁻¹, ?_, ?_⟩
    · dsimp only [z] at hτz
      rw [SetLike.mem_coe, mem_geometricPointStabilizer, galSpec_mul, galSpec_mul,
        Category.assoc, Category.assoc, hτz, ← Category.assoc, ← galSpec_mul,
        mul_inv_cancel, galSpec_one, Category.id_comp]
    · rw [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, hσ, hτa]
      rfl
  obtain ⟨σ, hσ, he⟩ := hle hd
  exact ⟨σ, he, (mem_geometricPointStabilizer F y σ).mp hσ⟩

section InertiaModel

open CategoryTheory.Limits
open scoped GeometricTower

variable {X : SmoothProjCurve K} (W : ValuationSubring (Kbar K F))
  (𝒳 : X.GoodModel (W.comap (algebraMap K (Kbar K F))))

local notation "E" => GeometricTower.base K F
local notation "O₀" => W.comap (algebraMap K (Kbar K F))
local notation "I" => Subgroup.map (Subgroup.subtype (ValuationSubring.decompositionSubgroup K W))
  (ValuationSubring.inertiaSubgroup K W)

/-- The valuation ring of the inertia field in draft §5 (`splitglobal.tex` l.103–108),
viewed as the subring of `W` fixed by inertia. -/
def inertiaRing : Subring W :=
  (IntermediateField.fixedField I).toSubalgebra.toSubring.comap W.subtype

/-- The map from the valuation ring of `K` to the inertia ring in draft §5
(`splitglobal.tex` l.103–108). Inertia fixes the constants in `K`. -/
def inertiaRingMap : O₀ →+* inertiaRing W :=
  (inertiaModelRingMap W).codRestrict (inertiaRing W) fun a =>
    (IntermediateField.fixedField I).algebraMap_mem (a : K)

/-- The map of spectra for the base change in draft §5 (`splitglobal.tex` l.103–108). -/
abbrev inertiaBaseMap : Spec (.of (inertiaRing W)) ⟶ Spec (.of O₀) :=
  Spec.map (CommRingCat.ofHom (inertiaRingMap W))

/-- The good model after base change to the inertia ring in draft §5
(`splitglobal.tex` l.103–108). -/
abbrev strictInertiaModel (𝒳 : X.GoodModel (W.comap (algebraMap K (Kbar K F)))) : Scheme.{0} :=
  pullback 𝒳.sch.hom (inertiaBaseMap W)

/-- The structure morphism of the model over the inertia ring in draft §5
(`splitglobal.tex` l.103–108). -/
abbrev strictInertiaModelProj : strictInertiaModel W 𝒳 ⟶ Spec (.of (inertiaRing W)) :=
  pullback.snd 𝒳.sch.hom (inertiaBaseMap W)

/-- Properness of the model in draft §5 (`splitglobal.tex` l.103–108) survives base change. -/
theorem isProper_strictInertiaModelProj : IsProper (strictInertiaModelProj W 𝒳) := inferInstance

/-- The inclusion of the inertia ring into `W` induces the projection from the model
over the geometric constants in draft §5 (`splitglobal.tex` l.103–108). -/
def inertiaModelToStrict : (inertiaModel W 𝒳).left ⟶ strictInertiaModel W 𝒳 :=
  pullback.lift (pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (inertiaModelRingMap W))))
    ((inertiaModel W 𝒳).hom ≫ Spec.map (CommRingCat.ofHom (inertiaRing W).subtype)) (by
      rw [Category.assoc, inertiaBaseMap, ← Spec.map_comp]
      exact pullback.condition)

variable (ηX : SAV.spec K F ⟶ X.toOver)

/-- The geometric point of the model over the inertia ring induced by the generic point
`ηX` in draft §5 (`splitglobal.tex` l.103–108). -/
def strictInertiaModelPoint : Spec (.of (Ω F)) ⟶ strictInertiaModel W 𝒳 :=
  Spec.map (CommRingCat.ofHom (algebraMap E (Ω F))) ≫
    inertiaModelGenericPoint W 𝒳 ηX ≫ inertiaModelToStrict W 𝒳

/-- The point in draft §5 (`splitglobal.tex` l.103–108) lies over the inclusion of the
inertia ring into `Ω F` through `W`. -/
theorem strictInertiaModelPoint_proj :
    strictInertiaModelPoint W 𝒳 ηX ≫ strictInertiaModelProj W 𝒳 = Spec.map (CommRingCat.ofHom
      ((algebraMap (Kbar K F) (Ω F)).comp (W.subtype.comp (inertiaRing W).subtype))) := by
  rw [strictInertiaModelPoint, strictInertiaModelProj, Category.assoc, Category.assoc,
    inertiaModelToStrict, pullback.lift_snd, inertiaModelGenericPoint_snd_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- The preimage of inertia fixes the geometric point of the model in draft §5
(`splitglobal.tex` l.103–108). -/
theorem galSpec_strictInertiaModelPoint (σ : Gal(Ω F / F))
    (hσ : (σ : Pi1 K F) ∈ inertiaPreimage K F W) :
    galSpec σ ≫ strictInertiaModelPoint W 𝒳 ηX = strictInertiaModelPoint W 𝒳 ηX := by
  apply pullback.hom_ext
  · have hF : galSpec σ ≫ Spec.map (CommRingCat.ofHom (algebraMap F (Ω F))) =
        Spec.map (CommRingCat.ofHom (algebraMap F (Ω F))) := spec_map_galois_comp σ
    rw [Category.assoc, strictInertiaModelPoint, Category.assoc, Category.assoc,
      inertiaModelToStrict, pullback.lift_fst, inertiaModelGenericPoint_fst,
      ← Spec.map_comp_assoc (CommRingCat.ofHom (algebraMap F E)), ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq F E (Ω F), ← Category.assoc, hF]
  · change (_ ≫ _) ≫ strictInertiaModelProj W 𝒳 = _ ≫ strictInertiaModelProj W 𝒳
    rw [Category.assoc, strictInertiaModelPoint_proj, galSpec, ← Spec.map_comp, Spec.map_inj]
    refine ConcreteCategory.hom_ext _ _ fun (a : inertiaRing W) => ?_
    let c := W.subtype ((inertiaRing W).subtype a)
    have hc : res K F σ c = c :=
      (IntermediateField.mem_fixedField_iff I c).mp a.property (res K F σ) hσ
    exact (res_apply_coe K F σ c).symm.trans (congrArg (algebraMap (Kbar K F) (Ω F)) hc)

end InertiaModel

/-- **Standard result.** Surjectivity of specialization: at a place `W` of good reduction,
`π₁(X_{K^{sh}}) = inertiaPreimage K F W` is generated by the geometric fundamental group `Δ_X`
and `specialInertia`. With `𝒳` a smooth proper model of `X` over `O = W ∩ K`:
* A. Grothendieck, *SGA 1*, Exp. X, Cor. 2.4 (and Thm 3.8): for `𝒳` proper and smooth with
  geometrically connected fibres, the specialization map `π₁(X_{K̄}) → π₁(𝒳_{s̄})` is surjective;
* *SGA 1*, Exp. X, Thm 2.1 and Cor. 2.2: it factors through `π₁(𝒳_{O^{sh}}) ≅ π₁(𝒳_{s̄})` (pass
  from `O^{sh}` to its completion, which has the same Galois theory), so
  `π₁(X_{K̄}) → π₁(𝒳_{O^{sh}})` is surjective;
* *SGA 1*, Exp. V, Prop. 8.2 and Exp. X, Thm 3.1 (purity of the branch locus; `𝒳_{O^{sh}}` is
  regular): the kernel of `π₁(X_{K^{sh}}) → π₁(𝒳_{O^{sh}})` is the closed normal subgroup
  generated by the inertia groups at the generic point of the special fibre. These are inertia
  groups of places of `Ω` over `W`, so the kernel lies in `specialInertia`.

Searched Mathlib, TauCeti and openai/math: none has étale fundamental groups of schemes or the
specialization map. -/
theorem geomPi1_sup_specialInertia [NumberField K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) (hflat : Flat ηX.left)
    (hmono : Mono ηX.left) (W : ValuationSubring (Kbar K F))
    (hgood : X.HasGoodReduction (W.comap (algebraMap K (Kbar K F)))) :
    (pi1Res K F).ker.subgroupOf (inertiaPreimage K F W) ⊔ specialInertia K F W = ⊤ := by
  obtain ⟨𝒳⟩ := hgood
  obtain ⟨V, hV, φ, hgen, hφ, -, hst, hloc⟩ :=
    exists_inertiaModelValuation W 𝒳 hF ηX hflat hmono
  refine sup_of_lift W fun σ hσ ↦ ?_
  obtain ⟨hσW, hI⟩ := mem_inertiaSubgroup_map_iff.mp hσ
  exact lift_from_model W 𝒳 hF ηX V hV φ hgen hφ σ hσW hI

/-- **Standard result.** Injectivity of specialization on pro-`p` quotients: at a place `W` of
good reduction of residue characteristic `ℓ ≠ p`, an element of the geometric fundamental group
`Δ_X` that lies in `specialInertia` maps to `1` in its maximal pro-`p` quotient `Δ`. With `𝒳` a
smooth proper model of `X` over `O = W ∩ K`, the group `specialInertia` acts trivially on every
étale cover of `𝒳_{O^{sh}}`, and its intersection with `Δ_X` lies in the kernel of the
specialization map `π₁(X_{K̄}) → π₁(𝒳_{s̄})`:
* A. Grothendieck, *SGA 1*, Exp. V, Cor. 2.4: in a Galois étale cover the inertia group of every
  point is trivial; every place of `Ω` over `W` has a centre on the proper `O^{sh}`-scheme `𝒳`;
* *SGA 1*, Exp. X, Thm 2.1: `π₁(𝒳_{s̄}) ≅ π₁(𝒳_{O'})` for the strictly henselian local rings
  `O'` between `O^{sh}` and its normalization in `K̄`;
* *SGA 1*, Exp. X, Thm 3.8 and Cor. 3.9: for `𝒳` proper and smooth with geometrically connected
  fibres, the specialization map is an isomorphism on maximal prime-to-`ℓ` quotients, hence on
  maximal pro-`p` quotients.

Searched Mathlib, TauCeti and openai/math: none has étale fundamental groups of schemes or the
specialization map. -/
theorem geomProPMk_eq_one_of_mem_specialInertia [NumberField K]
    (hF : IsCurveFunctionField K F) (p : ℕ) [Fact p.Prime] (X : SmoothProjCurve K)
    (ηX : SAV.spec K F ⟶ X.toOver) (hflat : Flat ηX.left) (hmono : Mono ηX.left)
    (W : ValuationSubring (Kbar K F)) (hW : ringChar (IsLocalRing.ResidueField W) ≠ p)
    (hgood : X.HasGoodReduction (W.comap (algebraMap K (Kbar K F)))) (d : (pi1Res K F).ker)
    (hd : Subgroup.inclusion (ker_pi1Res_le_inertiaPreimage W) d ∈ specialInertia K F W) :
    geomProPMk K F p d = 1 := by
  sorry

/-- **Standard result.** The geometric pro-`p` fundamental group retracts from the
fundamental group over the strict henselization, at a place of good reduction of residue
characteristic `ℓ ≠ p`. With `𝒳` a smooth proper model of `X` over `O = W ∩ K` and
`K^{sh} = K̄^{I_W}`, the retraction is the composite
`π₁(X_{K^{sh}}) → π₁(𝒳_{O^{sh}}) ≅ π₁(𝒳_{s̄}) → π₁(𝒳_{s̄})^{(p)} ≅ Δ`:
* A. Grothendieck, *SGA 1*, Exp. X, Thm 2.1 and Cor 2.2: for `𝒳` proper over a complete
  local ring with algebraically closed residue field, `π₁(𝒳_{s̄}) → π₁(𝒳)` is an isomorphism
  (pass from `O^{sh}` to its completion, which has the same Galois theory);
* *SGA 1*, Exp. X, Thm 3.8 and Cor 3.9: for `𝒳` proper and smooth with geometrically connected
  fibres, the specialization map `π₁(X_{K̄}) → π₁(𝒳_{s̄})` is surjective and an isomorphism on
  maximal prime-to-`ℓ` quotients, hence on maximal pro-`p` quotients;
* *SGA 1*, Exp. V, Prop. 8.2: `π₁` of the normal scheme `X_{K^{sh}}` is the Galois group of
  the maximal unramified extension of its function field `F K^{sh}`, here `inertiaPreimage`.

On `Δ_X` the retraction is the quotient map `Δ_X → Δ`. Here `X` is a model of `F`, with `ηX`
the inclusion of its generic point. When `W` is the trivial valuation the inertia group is
trivial and the retraction is `geomProPMk`. -/
theorem exists_retraction_inertiaPreimage [NumberField K] (hF : IsCurveFunctionField K F)
    (p : ℕ) [Fact p.Prime] (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat ηX.left) (hmono : Mono ηX.left) (W : ValuationSubring (Kbar K F))
    (hW : ringChar (IsLocalRing.ResidueField W) ≠ p)
    (hgood : X.HasGoodReduction (W.comap (algebraMap K (Kbar K F)))) :
    ∃ r : inertiaPreimage K F W →* GeomProP K F p, Continuous r ∧
      ∀ d : (pi1Res K F).ker,
        r (Subgroup.inclusion (ker_pi1Res_le_inertiaPreimage W) d) = geomProPMk K F p d := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := compactSpace_ker_pi1Res K F
  set J := specialInertia K F W
  have : IsClosed (J : Set (inertiaPreimage K F W)) := Subgroup.isClosed_topologicalClosure _
  let ι := Subgroup.inclusion (ker_pi1Res_le_inertiaPreimage (K := K) (F := F) W)
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let φ := (QuotientGroup.mk' J).comp ι
  have hφc : Continuous φ := continuous_quotient_mk'.comp hι
  have hφs : Function.Surjective φ := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective J q
    have hx : x ∈ (pi1Res K F).ker.subgroupOf (inertiaPreimage K F W) ⊔ J := by
      rw [geomPi1_sup_specialInertia hF X ηX hflat hmono W hgood]
      exact Subgroup.mem_top x
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hx
    obtain ⟨a, ha, j, hj, rfl⟩ := hx
    exact ⟨⟨a, ha⟩, (QuotientGroup.mk_mul_of_mem a hj).symm⟩
  have hker : φ.ker ≤ (geomProPMk K F p).ker := fun d hd =>
    geomProPMk_eq_one_of_mem_specialInertia hF p X ηX hflat hmono W hW hgood d
      ((QuotientGroup.eq_one_iff _).mp hd)
  let ψ := φ.liftOfRightInverse _ (Function.rightInverse_surjInv hφs) ⟨geomProPMk K F p, hker⟩
  have hψφ (d : (pi1Res K F).ker) : ψ (φ d) = geomProPMk K F p d :=
    φ.liftOfRightInverse_comp_apply _ _ _ d
  have hψ : Continuous ψ := by
    refine (Topology.IsQuotientMap.of_surjective_continuous hφs hφc).continuous_iff.mpr ?_
    convert continuous_geomProPMk K F p using 1
    exact funext hψφ
  exact ⟨ψ.comp (QuotientGroup.mk' J), hψ.comp continuous_quotient_mk', hψφ⟩

end SectionConjecture.Standard
