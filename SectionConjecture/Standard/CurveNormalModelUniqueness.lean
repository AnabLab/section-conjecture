import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Curves.Places
import SectionConjecture.PartI.SpecialFibrePoints

/-!
# A normal model is determined by its component valuations (N5u of the split of S1)

Let `O ⊆ K` be a discrete valuation ring and `X` a smooth projective curve over `K` with function
field `F`. This file states that two normal models of `X` over `O` with the same set of component
valuations are isomorphic, compatibly with their generic fibres
(`NormalModel.exists_iso_of_isComponentValuation_iff`, J. Rüth, *Models of curves and
valuations*, PhD thesis, Ulm, 2014, Chapter 3, Proposition 3.9), and proves what N5a
(`NormalModel.exists_extend_aut`) needs besides it:

* `NormalModel.IsComponentValuation.eq`: a point of the special fibre is the centre of at most one
  component valuation;
* `NormalModel.finite_setOf_isComponentValuation`: there are finitely many component valuations;
* `NormalModel.twist`: the model `𝒳` with its generic fibre identified with `X` through an
  automorphism `τ⁻¹` of `X`, and `NormalModel.isComponentValuation_twist_iff`, its component
  valuations.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Topology

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

/-- **Standard result.** (N5u of the split of S1, #1977.) Let `O` be a discrete valuation ring,
`X` a smooth projective curve over its fraction field `K` with function field `F`, and `𝒳`, `𝒴`
normal models of `X` over `O` with the same valuations of the components of their special fibres.
Then the identity of `X` extends to an isomorphism `𝒳 ≅ 𝒴` over `O`.

Proof in the literature: J. Rüth, *Models of curves and valuations*, PhD thesis, Ulm, 2014,
Chapter 3, Proposition 3.9; Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002,
§4.4, Corollary 4.3, and §8.3, Proposition 3.4. Let `𝒵` be the closure of the graph of the
identity of `X` in `𝒳 ×_O 𝒴`; the projections `p : 𝒵 → 𝒳`, `q : 𝒵 → 𝒴` are proper and
birational. If `p` contracted a component `E` of `𝒵_s` to a closed point `x`, then `q` would not
contract `E` (`𝒵 → 𝒳 ×_O 𝒴` is a closed immersion), so `q(E)` is a component of `𝒴_s` with
valuation `w`. The local ring of `𝒵` at the generic point of `E` dominates `w`, hence is `w`, and it
dominates `𝒪_{𝒳,x}`: the centre of `w` on `𝒳` is `x`, not the generic point of a component, against
the hypothesis. So `p` is quasi-finite, hence finite, and finite and birational onto the normal
`𝒳`, hence an isomorphism; likewise `q`.

Searched Mathlib, TauCeti and openai/math for comparisons of models with valuations, finite
birational morphisms onto normal schemes and closures of graphs: none. -/
theorem NormalModel.exists_iso_of_isComponentValuation_iff [IsDiscreteValuationRing O]
    (𝒳 𝒴 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hF : IsCurveFunctionField K F)
    (h : ∀ v, (∃ ξ, 𝒳.IsComponentValuation η v ξ) ↔ ∃ ζ, 𝒴.IsComponentValuation η v ζ) :
    ∃ e : 𝒳.sch ≅ 𝒴.sch, (genericFibre O).map e.hom ≫ 𝒴.generic.hom = 𝒳.generic.hom := by
  sorry

namespace NormalModel

variable (𝒳 : X.NormalModel O)

/-! ### Valuations and points -/

omit [Algebra K F] in
/-- `𝒪_{𝒳,ξ} → v` is bijective, for the map `φ` of `IsComponentValuation`. -/
theorem bijective_stalkClosedPointTo {v : ValuationSubring F} (φ : Spec (.of v) ⟶ 𝒳.sch.left)
    (hφ : IsIso (φ.stalkMap (closedPoint v))) :
    Function.Bijective (Scheme.stalkClosedPointTo φ).hom := by
  have : IsIso (Scheme.stalkClosedPointTo φ) := by
    unfold Scheme.stalkClosedPointTo
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

/-- **A point is the centre of at most one component valuation**: a valuation ring of `F` that
dominates the valuation ring `𝒪_{𝒳,ξ} = v` is `v`. -/
theorem IsComponentValuation.eq {η : SAV.spec K F ⟶ X.toOver} {v w : ValuationSubring F}
    {ξ : 𝒳.sch.left} (hv : 𝒳.IsComponentValuation η v ξ) (hw : 𝒳.IsComponentValuation η w ξ) :
    w = v := by
  obtain ⟨-, φ, hφ, hφξ, hφi⟩ := hv
  obtain ⟨-, l, hl, hlξ, -⟩ := hw
  have h : l (closedPoint w) = φ (closedPoint v) := hlξ.trans hφξ.symm
  let b := Scheme.stalkTo l (specializes_of_eq h)
  have hb : IsLocalHom b.hom := Scheme.isLocalHom_stalkTo l h
  have key (g : v) :
      ∃ t, (Scheme.stalkClosedPointTo φ).hom t = g ∧ ((b.hom t : w) : F) = g := by
    obtain ⟨t, rfl⟩ := (bijective_stalkClosedPointTo 𝒳 φ hφi).2 g
    have e := Scheme.stalkTo_comp_eq_of_comp_eq (hl.trans hφ.symm) (specializes_of_eq h)
      specializes_rfl
    rw [Scheme.stalkTo_rfl] at e
    exact ⟨t, rfl, congrArg (fun g => g.hom t) e⟩
  have hle : v.toSubring ≤ w.toSubring := fun g hg => by
    obtain ⟨t, -, ht⟩ := key ⟨g, hg⟩
    have h1 : ((b.hom t : w) : F) = g := ht
    exact h1 ▸ (b.hom t).2
  have hdom : v.toLocalSubring ≤ w.toLocalSubring := by
    refine ⟨hle, ⟨fun g hg => ?_⟩⟩
    obtain ⟨t, rfl, ht⟩ := key g
    have hg' : IsUnit (b.hom t) := (Subtype.ext ht : b.hom t = Subring.inclusion hle _) ▸ hg
    exact (isUnit_of_map_unit b.hom t hg').map _
  exact ValuationSubring.toLocalSubring_injective
    ((ValuationSubring.isMax_toLocalSubring v).eq_of_le hdom).symm

/-- The generic points of the components of the special fibre form a finite set: they are the
generic points of the irreducible components of a closed subset of the noetherian space `𝒳`. -/
theorem finite_setOf_isComponentPoint [IsDiscreteValuationRing O] :
    {ξ | 𝒳.IsComponentPoint ξ}.Finite := by
  have : CompactSpace 𝒳.sch.left := QuasiCompact.compactSpace_of_compactSpace 𝒳.sch.hom
  have : IsNoetherian 𝒳.sch.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian 𝒳.sch.hom }
  let Z : Set 𝒳.sch.left := 𝒳.sch.hom.base ⁻¹' {closedPoint O}
  have hZ : IsClosed Z :=
    (isClosed_singleton_closedPoint O).preimage 𝒳.sch.hom.base.hom.continuous
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine (hSf.biUnion fun T _ => (show {x | IsGenericPoint x T}.Subsingleton from
    fun x hx y hy => hx.eq hy).finite).subset fun ξ hξ => ?_
  have hξZ : ξ ∈ Z := hξ.1
  have hcl : closure {ξ} ⊆ ⋃₀ S :=
    hSU ▸ hZ.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hξZ)
  obtain ⟨T, hTS, hT⟩ := (isIrreducible_iff_sUnion_isClosed.mp isIrreducible_singleton.closure)
    hSf.toFinset (fun T hT => hSc T (hSf.mem_toFinset.mp hT)) (by simpa using hcl)
  rw [Set.Finite.mem_toFinset] at hTS
  have hgen := (hSi T hTS).isGenericPoint_genericPoint_closure
  rw [(hSc T hTS).closure_eq] at hgen
  have hTZ : T ⊆ Z := hSU ▸ Set.subset_sUnion_of_mem hTS
  have heq : (hSi T hTS).genericPoint = ξ :=
    hξ.2 _ (hTZ hgen.mem) (hgen.specializes (hT (subset_closure rfl)))
  exact Set.mem_biUnion hTS (heq ▸ hgen)

/-- There are finitely many component valuations. -/
theorem finite_setOf_isComponentValuation [IsDiscreteValuationRing O]
    (η : SAV.spec K F ⟶ X.toOver) :
    {v : ValuationSubring F | ∃ ξ, 𝒳.IsComponentValuation η v ξ}.Finite :=
  (𝒳.finite_setOf_isComponentPoint.biUnion fun ξ _ =>
    (show {v | 𝒳.IsComponentValuation η v ξ}.Subsingleton from
      fun _ hv _ hw => hw.eq 𝒳 hv).finite).subset
    fun _ ⟨_, hξ⟩ => Set.mem_biUnion hξ.1 hξ

/-! ### Transport along an automorphism of `F` -/

/-- Let `σ` be an automorphism of `F` and `g : Spec F → Y`. A morphism `Spec v → Y` that extends
`Spec σ ≫ g` gives one from `Spec σ⁻¹(v)` that extends `g`, with the same image of the closed
point and isomorphic stalks. -/
theorem exists_comap_of_extends {Y : Scheme} (σ : F ≃+* F) {g : Spec (.of F) ⟶ Y}
    {v : ValuationSubring F} {ξ : Y}
    (h : ∃ φ : Spec (.of v) ⟶ Y, Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ φ =
      Spec.map (CommRingCat.ofHom (σ : F →+* F)) ≫ g ∧ φ.base (closedPoint v) = ξ ∧
      IsIso (φ.stalkMap (closedPoint v))) :
    ∃ ψ : Spec (.of (v.comap (σ : F →+* F))) ⟶ Y,
      Spec.map (CommRingCat.ofHom (algebraMap (v.comap (σ : F →+* F)) F)) ≫ ψ = g ∧
      ψ.base (closedPoint _) = ξ ∧ IsIso (ψ.stalkMap (closedPoint _)) := by
  obtain ⟨φ, hφ, hφξ, hφi⟩ := h
  let w := v.comap (σ : F →+* F)
  let ρ : v ≃+* w :=
    { toFun := fun y => ⟨σ.symm y, by simp [w, ValuationSubring.mem_comap]⟩
      invFun := fun y => ⟨σ y, y.2⟩
      left_inv := fun y => by ext; simp
      right_inv := fun y => by ext; simp
      map_mul' := fun y z => by ext; simp
      map_add' := fun y z => by ext; simp }
  let r : Spec (.of w) ⟶ Spec (.of v) := Spec.map (CommRingCat.ofHom (ρ : v →+* w))
  have : IsIso r := by
    have : IsIso (CommRingCat.ofHom (ρ : v →+* w)) :=
      ⟨CommRingCat.ofHom (ρ.symm : w →+* v), by ext; simp, by ext; simp⟩
    infer_instance
  have hr : r.base (closedPoint w) = closedPoint v := by
    have : IsLocalHom (ρ : v →+* w) :=
      ⟨fun a ha => by simpa using ha.map (ρ.symm : w →+* v)⟩
    exact IsLocalRing.comap_closedPoint (ρ : v →+* w)
  refine ⟨r ≫ φ, ?_, ?_, ?_⟩
  · have e : Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ r =
        Spec.map (CommRingCat.ofHom (σ.symm : F →+* F)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap v F)) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    rw [← Category.assoc, e, Category.assoc, hφ, ← Category.assoc, ← Spec.map_comp]
    convert Category.id_comp g
    rw [← Spec.map_id]
    congr 1
    ext y
    simp
  · change φ (r (closedPoint w)) = ξ
    rw [hr, hφξ]
  · have key : ∀ y, y = closedPoint v → IsIso (φ.stalkMap y) := by
      rintro y rfl
      exact hφi
    have e := Scheme.Hom.stalkMap_comp r φ (closedPoint w)
    have : IsOpenImmersion r := inferInstance
    have h1 : IsIso (φ.stalkMap (r (closedPoint w))) := key _ hr
    have h2 : ∀ x, IsIso (r.stalkMap x) := fun x => inferInstance
    have : IsIso ((r ≫ φ).stalkMap (closedPoint w)) := by
      rw [e]
      exact IsIso.comp_isIso' h1 (h2 _)
    exact this

/-! ### The twisted model -/

/-- **The model `𝒳` with its generic fibre identified with `X` through `τ⁻¹`**, for an automorphism
`τ` of `X`. -/
def twist (τ : X.toOver ≅ X.toOver) : X.NormalModel O :=
  { 𝒳 with generic := 𝒳.generic ≪≫ τ.symm }

/-- The generic point of the twisted model is that of `𝒳` after `Spec τ_F`. -/
theorem genericPoint_twist (η : SAV.spec K F ⟶ X.toOver) (τ : X.toOver ≅ X.toOver)
    (τF : F ≃ₐ[K] F) (hτ : η ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ η) :
    (𝒳.twist τ).genericPoint η =
      Spec.map (CommRingCat.ofHom (τF : F →+* F)) ≫ 𝒳.genericPoint η := by
  have h := congrArg CommaMorphism.left hτ
  simp only [Over.comp_left] at h
  simp only [genericPoint, twist, Iso.trans_inv, Iso.symm_inv, Over.comp_left]
  rw [← Category.assoc, ← Category.assoc, h]
  rfl

/-- **The component valuations of the twisted model** are the `τ_F`-images of those of `𝒳`. -/
theorem isComponentValuation_twist_iff (η : SAV.spec K F ⟶ X.toOver) (τ : X.toOver ≅ X.toOver)
    (τF : F ≃ₐ[K] F) (hτ : η ≫ τ.hom = SAV.specMap τF.toAlgHom ≫ η) (v : ValuationSubring F)
    (ξ : 𝒳.sch.left) :
    (𝒳.twist τ).IsComponentValuation η v ξ ↔
      𝒳.IsComponentValuation η (v.comap (τF : F →+* F)) ξ := by
  let σ : F ≃+* F := τF.toRingEquiv
  have hg := 𝒳.genericPoint_twist η τ τF hτ
  constructor
  · rintro ⟨hξ, h⟩
    refine ⟨hξ, ?_⟩
    rw [hg] at h
    exact exists_comap_of_extends σ h
  · rintro ⟨hξ, h⟩
    refine ⟨hξ, ?_⟩
    obtain ⟨φ, h1, h2, h3⟩ := h
    have h' : ∃ φ : Spec (.of (v.comap (σ : F →+* F))) ⟶ 𝒳.sch.left,
        Spec.map (CommRingCat.ofHom (algebraMap _ F)) ≫ φ =
          Spec.map (CommRingCat.ofHom (σ.symm : F →+* F)) ≫
            (Spec.map (CommRingCat.ofHom (σ : F →+* F)) ≫ 𝒳.genericPoint η) ∧
        φ.base (closedPoint _) = ξ ∧ IsIso (φ.stalkMap (closedPoint _)) := by
      refine ⟨φ, h1.trans ?_, h2, h3⟩
      have e : CommRingCat.ofHom (σ : F →+* F) ≫ CommRingCat.ofHom (σ.symm : F →+* F) = 𝟙 _ := by
        ext y
        simp
      rw [← Category.assoc, ← Spec.map_comp, e, Spec.map_id, Category.id_comp]
    have hv : (v.comap (σ : F →+* F)).comap (σ.symm : F →+* F) = v := by
      ext y
      simp [ValuationSubring.mem_comap]
    have := exists_comap_of_extends σ.symm h'
    rw [hv] at this
    rw [hg]
    exact this

end NormalModel

end SectionConjecture.SmoothProjCurve
