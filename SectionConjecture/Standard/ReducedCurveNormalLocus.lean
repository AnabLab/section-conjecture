import OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.BirationalCharts
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.NormalSectionsIn

/-!
# Finite birational morphisms over the normal points of a scheme (for N6.3b)

Lemmas for `ReducedCurve.isOpenImmersion_restrict_of_normal` (N6.3b of the split of S1, #1977),
following Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §4.1.2 and §4.4,
Corollary 4.6.

* `isOpen_inter_closure_singleton`: if the local rings of a locally noetherian scheme at the points
  of an open subset `U` are domains, then `U ∩ closure {ξ}` is open for every generic point `ξ`:
  the irreducible components of `U` are open.
* `isIso_stalkMap_genericPoint`: let `C` be integral, `Spec L → C` flat and `Spec L → C → Y` a
  monomorphism whose image `ξ` has a field as local ring. Then `C → Y` gives `𝒪_{Y,ξ} ≅ K(C)`.
* `isIso_morphismRestrict_of_isIntegral`: a finite birational morphism onto an integral open
  subscheme whose local rings are integrally closed is an isomorphism over it (openai/math's
  `finiteBirational_isIso_of_normal_cover`).
-/

noncomputable section

namespace SectionConjecture.ReducedCurve

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Topology

universe u

/-- If `𝒪_{Y,x}` is a domain, then only one generic point of `Y` specializes to `x`. -/
theorem eq_of_specializes_of_isDomain {Y : Scheme.{0}} {x a b : Y} [IsDomain (Y.presheaf.stalk x)]
    (ha : a ⤳ x) (hb : b ⤳ x) (hga : ∀ z, z ⤳ a → z = a) (hgb : ∀ z, z ⤳ b → z = b) : a = b := by
  have key (c) (hc : c ⤳ x) (hgc : ∀ z, z ⤳ c → z = c) :
      (Y.fromSpecStalk x).base (genericPoint (Spec (Y.presheaf.stalk x))) = c := by
    obtain ⟨p, rfl⟩ : c ∈ Set.range (Y.fromSpecStalk x) := Y.range_fromSpecStalk ▸ hc
    exact hgc _ ((genericPoint_specializes p).map (Y.fromSpecStalk x).continuous)
  exact (key a ha hga).symm.trans (key b hb hgb)

/-- Let `X` be a quasi-sober `T0` space, `V ⊆ X` an open subset that is noetherian, and `y ∈ V`.
If `ξ` is the only generic point of `X` that specializes to `y`, then `closure {ξ}` is a
neighbourhood of `y`. Indeed, `V` has finitely many irreducible components; those that miss `y`
have a closed union, and the other ones lie in `closure {ξ}`. -/
theorem closure_singleton_mem_nhds {X : Type*} [TopologicalSpace X] [T0Space X] [QuasiSober X]
    {V : Set X} (hV : IsOpen V) [NoetherianSpace V] {y ξ : X} (hyV : y ∈ V)
    (huniq : ∀ a, a ⤳ y → (∀ z, z ⤳ a → z = a) → a = ξ) : closure {ξ} ∈ 𝓝 y := by
  have : QuasiSober V := hV.isOpenEmbedding_subtypeVal.quasiSober
  let y' : V := ⟨y, hyV⟩
  -- the irreducible components of `V` that do not contain `y`
  let S : Set (Set V) := {Z | Z ∈ irreducibleComponents V ∧ y' ∉ Z}
  have hS : IsClosed (⋃₀ S) := by
    rw [Set.sUnion_eq_biUnion]
    exact (NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ => hZ.1).isClosed_biUnion
      fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
  have hsub (o : V) (ho : o ∉ ⋃₀ S) : (o : X) ∈ closure {ξ} := by
    have hZ := irreducibleComponent_mem_irreducibleComponents o
    have hyZ : y' ∈ irreducibleComponent o := by
      by_contra h
      exact ho ⟨_, ⟨hZ, h⟩, mem_irreducibleComponent⟩
    obtain ⟨t, ht⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents _ hZ)
    -- the generic point `t` of the component is a generic point of `X`
    have hgen (z : X) (hz : z ⤳ (t : X)) : z = t := by
      have hzV : z ∈ V := hz.mem_open hV t.2
      have hz' : (⟨z, hzV⟩ : V) ⤳ t := (subtype_specializes_iff _ _).mpr hz
      have hle : irreducibleComponent o ⊆ closure {(⟨z, hzV⟩ : V)} :=
        ht.def ▸ specializes_iff_closure_subset.mp hz'
      have htz : t ⤳ (⟨z, hzV⟩ : V) :=
        ht.specializes (hZ.2 isIrreducible_singleton.closure hle (subset_closure rfl))
      exact congrArg Subtype.val (hz'.antisymm htz).eq
    rw [← huniq t ((ht.specializes hyZ).map continuous_subtype_val) hgen]
    exact specializes_iff_mem_closure.mp
      ((ht.specializes mem_irreducibleComponent).map continuous_subtype_val)
  refine mem_nhds_iff.mpr ⟨Subtype.val '' (⋃₀ S)ᶜ, ?_, hV.isOpenMap_subtype_val _ hS.isOpen_compl,
    ⟨y', ?_, rfl⟩⟩
  · rintro _ ⟨o, ho, rfl⟩
    exact hsub o ho
  · rintro ⟨Z, ⟨-, hyZ⟩, hyZ'⟩
    exact hyZ hyZ'

/-- Let `Y` be a locally noetherian scheme, `U ⊆ Y` an open subset whose local rings are domains,
and `ξ` a generic point of `Y`. Then `U ∩ closure {ξ}` is open: it is the irreducible component of
`U` through `ξ` if `ξ ∈ U`, and a point of `U` lies on one component only
(`eq_of_specializes_of_isDomain`), while the components are locally finite. -/
theorem isOpen_inter_closure_singleton {Y : Scheme.{0}} [IsLocallyNoetherian Y] (U : Y.Opens)
    (hU : ∀ x ∈ U, IsDomain (Y.presheaf.stalk x)) {ξ : Y} (hξ : ∀ z, z ⤳ ξ → z = ξ) :
    IsOpen ((U : Set Y) ∩ closure {ξ}) := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨hyU, hy⟩ => Filter.inter_mem (U.isOpen.mem_nhds hyU) ?_
  obtain ⟨V, hV, hyV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.Opens) from trivial)
  have : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : NoetherianSpace (V : Set Y) := noetherianSpace_of_isAffineOpen V hV
  have := hU y hyU
  exact closure_singleton_mem_nhds V.isOpen hyV fun a ha hga =>
    eq_of_specializes_of_isDomain ha (specializes_iff_mem_closure.mpr hy) hga hξ

/-- A flat morphism from the spectrum of a field to an irreducible scheme maps the point to the
generic point. -/
theorem apply_closedPoint_eq_genericPoint {C : Scheme.{0}} [IrreducibleSpace C] {L : Type}
    [Field L] (ηC : Spec (.of L) ⟶ C) [Flat ηC] : ηC.base (closedPoint L) = genericPoint C := by
  have : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
  have := ηC.isDominant_of_flat
  rw [← ηC.apply_genericPoint]
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum L) _ _)

/-- Let `C` be an integral scheme, `ηC : Spec L → C` flat and `ν : C → Y` such that `ηC ≫ ν` is a
monomorphism. If the local ring of `Y` at the image of `Spec L` is a field, then `ν` induces an
isomorphism from it to the function field of `C`. Indeed, `ηC ≫ ν` is then flat, and the flat
monomorphisms `ηC ≫ ν` and `ηC` induce isomorphisms of local rings. -/
theorem isIso_stalkMap_genericPoint {C Y : Scheme.{0}} [IsIntegral C] (ν : C ⟶ Y) {L : Type}
    [Field L] (ηC : Spec (.of L) ⟶ C) [Flat ηC] [Mono (ηC ≫ ν)]
    (hfield : IsField (Y.presheaf.stalk ((ηC ≫ ν).base (closedPoint L)))) :
    IsIso (ν.stalkMap (genericPoint C)) := by
  have : Mono ηC := mono_of_mono ηC ν
  have : Flat (ηC ≫ ν) := by
    rw [Flat.iff_flat_stalkMap]
    intro x
    obtain rfl : x = closedPoint L := Subsingleton.elim (α := PrimeSpectrum L) _ _
    let := hfield.toField
    algebraize [((ηC ≫ ν).stalkMap (closedPoint L)).hom]
    exact Module.Flat.of_free
  have h1 := (ηC ≫ ν).isIso_stalkMap_of_flat_mono (closedPoint L)
  have h2 := ηC.isIso_stalkMap_of_flat_mono (closedPoint L)
  rw [Scheme.Hom.stalkMap_comp ηC ν (closedPoint L)] at h1
  have h3 : IsIso (ν.stalkMap (ηC.base (closedPoint L))) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ (ηC.stalkMap (closedPoint L)) h2 h1
  rwa [apply_closedPoint_eq_genericPoint ηC] at h3

open OAI.AlgebraicGeometry.Divisors.LineBundles.Finite.BirationalCharts.BundleCycles
  OAI.AlgebraicGeometry.Cycles.Functoriality.FunctionFields.Construction
  OAI.AlgebraicGeometry.Quotients.FiniteDescent.NormalSectionsIn.Construction in
/-- Let `ν : C → Y` be a finite morphism from an integral scheme, and `W ⊆ Y` an open subset that
is an integral scheme whose local rings are integrally closed. Suppose that `ν` maps the generic
point of `C` to that of `W` and induces an isomorphism from the local ring of `Y` there to the
function field of `C`. Then `ν` is an isomorphism over `W`. This is openai/math's
`finiteBirational_isIso_of_normal_cover`, for the cover of `W` by affine open subsets, whose rings
of sections are integrally closed (`NormalSections.affine`). -/
theorem isIso_morphismRestrict_of_isIntegral {C Y : Scheme.{u}} [IsIntegral C] (ν : C ⟶ Y)
    [IsFinite ν] (W : Y.Opens) [IsIntegral W.toScheme]
    (hξ : ν.base (genericPoint C) = W.ι.base (genericPoint W.toScheme))
    [IsIso (ν.stalkMap (genericPoint C))]
    (hW : ∀ x ∈ W, IsIntegrallyClosed (Y.presheaf.stalk x)) : IsIso (ν ∣_ W) := by
  have : Nonempty (ν ⁻¹ᵁ W) :=
    ⟨⟨genericPoint C, show ν.base _ ∈ W from hξ ▸ (genericPoint W.toScheme).2⟩⟩
  have hg : (ν ⁻¹ᵁ W).ι.base (genericPoint (ν ⁻¹ᵁ W).toScheme) = genericPoint C :=
    genericPoint_eq_of_isOpenImmersion (ν ⁻¹ᵁ W).ι
  have hη : (ν ∣_ W).base (genericPoint (ν ⁻¹ᵁ W).toScheme) = genericPoint W.toScheme :=
    Subtype.ext ((morphismRestrict_base_coe ν W _).trans ((congrArg ν.base hg).trans hξ))
  have key (p : C) (hp : p = genericPoint C) : IsIso (ν.stalkMap p) := by
    subst hp
    infer_instance
  have : IsIso ((ν ∣_ W).stalkMap (genericPoint (ν ⁻¹ᵁ W).toScheme)) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (morphismRestrictStalkMap ν W _)).mpr
      (key _ hg)
  have : IsIso (genericFieldMap (ν ∣_ W) hη) := by
    unfold genericFieldMap
    infer_instance
  choose V hV hxV _ using fun x : W.toScheme =>
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : W.toScheme.Opens) from trivial)
  have (x : W.toScheme) : Nonempty (V x) := ⟨⟨x, hxV x⟩⟩
  have hN (x : W.toScheme) : IsIntegrallyClosed (W.toScheme.presheaf.stalk x) := by
    have := hW x.1 x.2
    exact .of_equiv (W.stalkIso x).symm.commRingCatIsoToRingEquiv
  exact finiteBirational_isIso_of_normal_cover (ν ∣_ W) hη (fun x => ⟨V x, hV x⟩)
    (eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hxV x⟩)
    fun x => NormalSections.affine hN (V x) (hV x)

end SectionConjecture.ReducedCurve
