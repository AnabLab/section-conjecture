import OAI.AlgebraicGeometry.IdealSheaf.Cartier
import SectionConjecture.Standard.NormalModelComponents

/-!
# Extending the local branches of a principal divisor

Keep only the branches through the chosen point. When their union is closed on
the entire scheme, the local equation gives a global effective Cartier divisor.
-/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.IdealSheaf

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}

/-- Keep the components of a closed set through `x` when their generic points
specialize only to themselves and `x`. Shrinking the ambient open this way leaves
a globally closed set. -/
theorem exists_closed_inter_of_specializes {Y : Scheme.{0}} [TopologicalSpace.NoetherianSpace Y]
    {x : Y} {U : Y.Opens} (hx : x ∈ U) {Z : Set Y} (hZ : IsClosed Z)
    (hs : ∀ y ∈ Z, y ⤳ x → ∀ z, y ⤳ z → z = y ∨ z = x) :
    ∃ V : Y.Opens, V ≤ U ∧ x ∈ V ∧ IsClosed ((V : Set Y) ∩ Z) ∧
      ∀ y ∈ (V : Set Y) ∩ Z, y ⤳ x := by
  obtain ⟨S, hSf, hSc, hSi, hSZ⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  let A := {T ∈ S | x ∈ T}
  let B := {T ∈ S | x ∉ T}
  have hB : IsClosed (⋃₀ B) := (hSf.subset (Set.sep_subset _ _)).isClosed_sUnion
    fun T hT ↦ hSc T hT.1
  let V : Y.Opens := U ⊓ ⟨_, hB.isOpen_compl⟩
  have hxV : x ∈ V := ⟨hx, fun ⟨_, hT, h⟩ ↦ hT.2 h⟩
  refine ⟨V, inf_le_left, hxV, ?_⟩
  have he : (V : Set Y) ∩ Z = ⋃₀ A := by
    ext z
    constructor
    · rintro ⟨hz, hzZ⟩
      obtain ⟨T, hT, h⟩ : z ∈ ⋃₀ S := hSZ ▸ hzZ
      have hxT : x ∈ T := by
        by_contra hn
        exact hz.2 ⟨T, ⟨hT, hn⟩, h⟩
      exact ⟨T, ⟨hT, hxT⟩, h⟩
    · rintro ⟨T, ⟨hT, hxT⟩, hz⟩
      have hTZ : T ⊆ Z := hSZ ▸ Set.subset_sUnion_of_mem hT
      obtain ⟨y, hy⟩ := QuasiSober.sober (hSi T hT) (hSc T hT)
      refine ⟨?_, hTZ hz⟩
      rcases hs y (hTZ hy.mem) (hy.specializes hxT) z (hy.specializes hz) with rfl | rfl
      · exact (hy.specializes hxT).mem_open V.isOpen hxV
      · exact hxV
  rw [he]
  refine ⟨(hSf.subset (Set.sep_subset _ _)).isClosed_sUnion fun T hT ↦ hSc T hT.1, ?_⟩
  rintro z ⟨T, ⟨hT, hxT⟩, hz⟩
  have hTZ : T ⊆ Z := hSZ ▸ Set.subset_sUnion_of_mem hT
  obtain ⟨y, hy⟩ := QuasiSober.sober (hSi T hT) (hSc T hT)
  rcases hs y (hTZ hy.mem) (hy.specializes hxT) z (hy.specializes hz) with rfl | rfl
  · exact hy.specializes hxT
  · exact specializes_refl _

/-- Choose an equation through `x` avoiding `ζ` and shrink its domain to keep
exactly the branches through `x`. The resulting zero set is globally closed. -/
theorem exists_equation_of_specializes {Y : Scheme.{0}} [TopologicalSpace.NoetherianSpace Y]
    [IrreducibleSpace Y] {x ζ : Y} (hx : IsClosed {x}) (hζx : ζ ⤳ x) (hne : x ≠ ζ)
    (hs : ∀ y : Y, y ≠ _root_.genericPoint Y → y ≠ ζ → y ⤳ x →
      ∀ z, y ⤳ z → z = y ∨ z = x) :
    ∃ (V : Y.Opens) (g : Γ(Y, V)), g ≠ 0 ∧
      IsClosed {y : Y | ∃ hy : y ∈ V, ¬ IsUnit (Y.presheaf.germ V y hy g)} ∧
      (∃ h : x ∈ V, ¬ IsUnit (Y.presheaf.germ V x h g)) ∧
      ∀ y : Y, (∃ hy : y ∈ V, ¬ IsUnit (Y.presheaf.germ V y hy g)) → y ≠ ζ ∧ y ⤳ x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : Y.Opens := ⟨_, hx.isOpen_compl⟩
  have hζW : ζ ∈ W := Ne.symm hne
  obtain ⟨f, hf, hζ⟩ := hU.exists_basicOpen_le (⟨ζ, hζW⟩ : W) (hζx.mem_open U.isOpen hxU)
  change ζ ∈ Y.basicOpen f at hζ
  let Z := (Y.basicOpen f : Set Y)ᶜ
  have hZ : IsClosed Z := (Y.basicOpen f).isOpen.isClosed_compl
  have hxZ : x ∈ Z := fun h ↦ (show x ∉ W from Set.notMem_compl_iff.mpr rfl) (hf h)
  have ht (y : Y) (hy : y ∈ Z) : y ≠ _root_.genericPoint Y ∧ y ≠ ζ :=
    ⟨fun h ↦ hy (h.symm ▸ ((genericPoint_spec Y).specializes (Set.mem_univ ζ)).mem_open
      (Y.basicOpen f).isOpen hζ), fun h ↦ hy (h.symm ▸ hζ)⟩
  obtain ⟨V, hVU, hxV, hc, hspecial⟩ := exists_closed_inter_of_specializes hxU hZ
    (fun y hy ↦ hs y (ht y hy).1 (ht y hy).2)
  let g := Y.presheaf.map (homOfLE hVU).op f
  have hg : Y.basicOpen g = V ⊓ Y.basicOpen f := Y.basicOpen_res _ _
  have he : {y : Y | ∃ hy : y ∈ V, ¬ IsUnit (Y.presheaf.germ V y hy g)} =
      (V : Set Y) ∩ Z := by
    ext y
    constructor
    · rintro ⟨hy, h⟩
      exact ⟨hy, fun h' ↦ h ((Y.mem_basicOpen g y hy).mp (hg.symm ▸ ⟨hy, h'⟩))⟩
    · rintro ⟨hy, h⟩
      exact ⟨hy, fun h' ↦ h (show y ∈ V ⊓ Y.basicOpen f from
        hg ▸ (Y.mem_basicOpen g y hy).mpr h').2⟩
  refine ⟨V, g, ?_, he.symm ▸ hc, ?_, ?_⟩
  · intro h
    have hz : ζ ∈ Y.basicOpen g := hg.symm ▸ ⟨hζx.mem_open V.isOpen hxV, hζ⟩
    rw [h, Y.basicOpen_zero] at hz
    exact hz
  · exact show x ∈ {y : Y | ∃ hy : y ∈ V, ¬ IsUnit (Y.presheaf.germ V y hy g)} from
      he.symm ▸ ⟨hxV, hxZ⟩
  · intro y hy
    have hm : y ∈ (V : Set Y) ∩ Z := he ▸ hy
    exact ⟨(ht y hm.2).2, hspecial y hm⟩

end SectionConjecture.SmoothProjCurve

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.IdealSheaf

set_option maxHeartbeats 400000 in
/-- The extension of a principal effective Cartier divisor used for N1b.1
(Liu, *Algebraic Geometry and Arithmetic Curves*, §8.3). If the zero locus of
a nonzero section on an open is closed in the ambient integral scheme, its
principal ideal extends by the unit ideal off that zero locus. -/
theorem exists_cartier_of_isClosed_zeroLocus {Y : Scheme.{0}} [IsIntegral Y]
    (U : Y.Opens) (f : Γ(Y, U)) (hf : f ≠ 0)
    (hc : IsClosed {y : Y | ∃ hy : y ∈ U, ¬ IsUnit (Y.presheaf.germ U y hy f)}) :
    ∃ I : Y.IdealSheafData, IsCartier I ∧
      (I.support : Set Y) = {y : Y | ∃ hy : y ∈ U, ¬ IsUnit (Y.presheaf.germ U y hy f)} := by
  let s : Γ(U.toScheme, ⊤) := U.topIso.inv f
  let J : U.toScheme.IdealSheafData := principal s
  have hs : s ≠ 0 :=
    (map_ne_zero_iff U.topIso.inv.hom (ConcreteCategory.bijective_of_isIso _).injective).mpr hf
  have hJ : IsCartier J := by
    refine isCartier_principal_iff.mpr fun x ↦ ?_
    let : Nonempty U := ⟨x⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (germ_injective_of_isIntegral U.toScheme (U := ⊤) x trivial)).mpr hs)
  have hopen : U.ι ''ᵁ U.toScheme.basicOpen s = Y.basicOpen f := by
    rw [U.ι_image_basicOpen']
    change Y.basicOpen (U.topIso.hom s) = Y.basicOpen f
    exact congrArg (fun r : Γ(Y, U) ↦ Y.basicOpen r) (Iso.inv_hom_id_apply U.topIso f)
  have hmem (x : U) : x ∈ J.support ↔
      ¬ IsUnit (Y.presheaf.germ U x.val x.prop f) := by
    change x ∈ (principal s).support ↔ _
    rw [support_principal]
    change x ∉ U.toScheme.basicOpen s ↔ _
    rw [← U.mem_ι_image_iff, hopen, Y.mem_basicOpen f x.val x.prop]
  let g := J.subschemeι ≫ U.ι
  have hrange : Set.range g = {y : Y | ∃ hy : y ∈ U, ¬ IsUnit (Y.presheaf.germ U y hy f)} := by
    change Set.range (J.subschemeι ≫ U.ι) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, J.range_subschemeι]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.prop, (hmem x).mp hx⟩
    · rintro ⟨hy, h⟩
      exact ⟨⟨y, hy⟩, (hmem ⟨y, hy⟩).mpr h, rfl⟩
  let : IsClosedImmersion g := IsClosedImmersion.of_isPreimmersion g (hrange ▸ hc)
  let I := g.ker
  have hsupport : (I.support : Set Y) =
      {y : Y | ∃ hy : y ∈ U, ¬ IsUnit (Y.presheaf.germ U y hy f)} := by
    change (g.ker.support : Set Y) = _
    rw [g.support_ker, hrange, hc.closure_eq]
  have hrestrict : I.comap U.ι = J := by
    have hfst : pullback.fst U.ι g = pullback.snd U.ι g ≫ J.subschemeι := by
      apply (cancel_mono U.ι).mp
      exact pullback.condition.trans (Category.assoc _ _ _).symm
    let : IsIso (pullback.snd U.ι g) :=
      inferInstanceAs (IsIso (pullback.snd U.ι (J.subschemeι ≫ U.ι)))
    change g.ker.comap U.ι = J
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion g U.ι, hfst,
      Scheme.Hom.ker_comp_of_isIso, J.ker_subschemeι]
  refine ⟨I, fun y ↦ ?_, hsupport⟩
  by_cases hy : y ∈ U
  · have hloc : IsCartierAt (I.comap U.ι) (⟨y, hy⟩ : U.toScheme) := by
      rw [hrestrict]
      exact hJ.isCartierAt _
    exact (isCartierAt_comap_of_isOpenImmersion U.ι).mp hloc
  · let W : Y.Opens := I.support.compl
    have hyW : y ∈ W := by
      change y ∉ (I.support : Set Y)
      rw [hsupport]
      rintro ⟨hy', _⟩
      exact hy hy'
    have htop : I.comap W.ι = ⊤ := by
      apply (Scheme.IdealSheafData.support_eq_bot_iff (I.comap W.ι)).mp
      rw [Scheme.IdealSheafData.support_comap]
      ext x
      exact ⟨fun hx ↦ x.prop hx, False.elim⟩
    have hloc : IsCartierAt (I.comap W.ι) (⟨y, hyW⟩ : W.toScheme) := by
      rw [htop]
      exact isCartier_top.isCartierAt _
    exact (isCartierAt_comap_of_isOpenImmersion W.ι).mp hloc

end SectionConjecture.SmoothProjCurve
