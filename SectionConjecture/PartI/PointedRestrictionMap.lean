import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.PartI.GeometricBaseChange
import SectionConjecture.PartI.CurveRestriction
import SectionConjecture.PartI.GeometricRestriction
import SectionConjecture.PartI.InertiaLift
import SectionConjecture.PartI.FreeEtale
import SectionConjecture.PartI.LocalConstants
import SectionConjecture.PartI.Restriction
import SectionConjecture.PartI.MarkedTests

/-!
# Arithmetic fundamental groups under extension of constants

Restrictions of automorphisms, the geometric subgroup and the comparison of
inertia for the base changes in §8 and Corollary 9.4 of the draft.
-/

namespace SectionConjecture

open _root_.ValuationSubring
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The inverse image of an open subgroup fixes exactly the associated cover. -/
theorem fixingSubgroup_fixedField_open_preimage {K F : Type}
    [Field K] [Field F] [Algebra K F] [CharZero F] (H : OpenSubgroup (Pi1 K F)) :
    (IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).fixingSubgroup =
      H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)) :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, H.isClosed.preimage QuotientGroup.continuous_mk⟩

/-- Restrictions of local automorphisms lie in the pointed cover subgroup because
they fix its embedded function field. Draft Corollary 9.4 (`cor:full`). -/
theorem image_geometric_restriction {K F L : Type}
    [Field K] [Field F] [Algebra K F] [Field L] [CharZero K]
    (H : OpenSubgroup (Pi1 K F)) (e : Ω F →+* Ω L)
    (j : Gal(Ω L / L) →* Gal(Ω F / F)) (hj : ∀ σ x, e (j σ x) = σ (e x))
    (h : (IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).toSubfield.map e ≤
      (algebraMap L (Ω L)).fieldRange) :
    ∀ σ, (j σ : Pi1 K F) ∈ H := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  intro σ
  change j σ ∈ H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F))
  rw [← fixingSubgroup_fixedField_open_preimage H]
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  apply e.injective
  rw [hj σ x]
  obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.mp (h (Subfield.mem_map.mpr ⟨x, hx, rfl⟩))
  rw [← hz, AlgEquiv.commutes]

/-- An open subgroup of the arithmetic group cuts out a finite extension of the
function field. Draft Corollary 9.4 (`cor:full`). -/
theorem finiteDimensional_fixedField_open_preimage {K F : Type}
    [Field K] [Field F] [Algebra K F] [CharZero K] (H : OpenSubgroup (Pi1 K F)) :
    FiniteDimensional F (IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [fixingSubgroup_fixedField_open_preimage H]
  exact H.isOpen.preimage QuotientGroup.continuous_mk

/-- If the pointed cover subgroup surjects onto the constants, its function field has
constant field `K`. Draft Corollary 9.4 (`cor:full`). -/
theorem algebraic_mem_range_pointed_fixedField {K F : Type}
    [Field K] [Field F] [Algebra K F] [CharZero K] (H : OpenSubgroup (Pi1 K F))
    (hH : H.toSubgroup.map (pi1Res K F) = ⊤) :
    let E := IntermediateField.fixedField (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
    ∀ x : E, IsAlgebraic K x → x ∈ (algebraMap K E).range := by
  let N := H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F))
  let E := IntermediateField.fixedField N
  change ∀ x : E, IsAlgebraic K x → x ∈ (algebraMap K E).range
  let : IsScalarTower K E (Ω F) := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply K F (Ω F), IsScalarTower.algebraMap_apply K F E]
    rfl
  intro x hx
  have hxbar : (x : Ω F) ∈ Kbar K F := mem_algebraicClosure_iff.mpr
    ((isAlgebraic_algebraMap_iff (algebraMap E (Ω F)).injective).mpr hx)
  let y : Kbar K F := ⟨x, hxbar⟩
  have hy : y ∈ (⊥ : IntermediateField K (Kbar K F)) := by
    apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
    intro g
    have hg : g ∈ H.toSubgroup.map (pi1Res K F) := by
      rw [hH]
      exact Subgroup.mem_top _
    obtain ⟨p, hp, hpg⟩ := hg
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective p
    have hgσ : res K F σ = g := hpg
    have hxE : (x : Ω F) ∈ IntermediateField.fixedField N := x.2
    rw [IntermediateField.mem_fixedField_iff] at hxE
    apply Subtype.ext
    rw [← hgσ, res_apply_coe]
    exact hxE σ hp
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hy
  refine ⟨a, Subtype.ext ?_⟩
  change algebraMap E (Ω F) (algebraMap K E a) = (x : Ω F)
  rw [← IsScalarTower.algebraMap_apply K E (Ω F)]
  exact congrArg (fun z : Kbar K F ↦ (z : Ω F)) ha

/-- The extension of the geometric function field is still of transcendence degree one,
and the image of the global field contains an element transcendental over the new
constants. Otherwise the compositum would be algebraic over the local base. -/
theorem trdeg_one_of_pointed_baseChange {k L : Type} [Field k] [Field L] [Algebra k L]
    (hF : IsCurveFunctionField K F) (hL : IsCurveFunctionField k L)
    (E : IntermediateField F (Ω F)) (e : Ω F →+* Ω L)
    (hbase : (algebraMap L (Ω L)).fieldRange =
      (algebraMap k (Ω L)).fieldRange ⊔ E.toSubfield.map e) :
    Algebra.trdeg (Kbar K F) (Ω F) = 1 ∧ ∃ z, Transcendental (Kbar k L) (e z) := by
  obtain ⟨z, hz⟩ : ∃ z : Ω F, e z ∉ Kbar k L := by
    by_contra! h
    have hle : (algebraMap L (Ω L)).fieldRange ≤ (Kbar k L).toSubfield := by
      rw [hbase]
      refine sup_le ?_ ?_
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.algebraMap_mem (Kbar k L) a
      · intro x hx
        obtain ⟨y, -, rfl⟩ := Subfield.mem_map.mp hx
        exact h y
    have halg : Algebra.IsAlgebraic k L := ⟨fun l =>
      (isAlgebraic_algebraMap_iff (algebraMap L (Ω L)).injective).mp
        (mem_algebraicClosure_iff.mp (hle ⟨l, rfl⟩))⟩
    have h0 := (trdeg_eq_zero_iff (R := k) (A := L)).mpr halg
    rw [hL.trdeg_eq_one] at h0
    exact one_ne_zero h0
  have hz' : Transcendental (Kbar k L) (e z) := fun h =>
    hz (mem_algebraicClosure_iff.mpr (h.restrictScalars k))
  have htr : Algebra.trdeg (Kbar K F) (Ω F) = 1 := by
    have h := trdeg_add_eq K (Kbar K F) (A := Ω F)
    have h' := trdeg_add_eq K F (A := Ω F)
    rw [trdeg_eq_zero (R := F) (A := Ω F), hF.trdeg_eq_one, add_zero] at h'
    rw [trdeg_eq_zero (R := K) (A := Kbar K F), zero_add, ← h'] at h
    exact h
  exact ⟨htr, z, hz'⟩

/-- Passing to the quotients by inertia in draft Corollary 9.4 (`cor:full`).
The identification on geometric groups and the inclusion of the decomposition
group on constants determine the image of the whole arithmetic group. -/
theorem exists_pi1_restriction {k L : Type} [Field k] [Field L] [Algebra k L]
    (H : OpenSubgroup (Pi1 K F)) (γ : GK k L →* GK K F)
    (j : Gal(Ω L / L) →* Gal(Ω F / F)) (hc : Continuous j)
    (hr : ∀ σ, res K F (j σ) = γ (res k L σ))
    (hs : Function.Surjective (res k L))
    (hH : ∀ σ, (j σ : Pi1 K F) ∈ H)
    (hker : (inertiaKernel K F).comap j = inertiaKernel k L)
    (hgeom : ∀ σ ∈ (res K F).ker, (σ : Pi1 K F) ∈ H →
      ∃ τ ∈ (res k L).ker, j τ = σ) :
    ∃ ι : Pi1 k L →ₜ* Pi1 K F, Function.Injective ι ∧
      (pi1Res k L).ker.map ι.toMonoidHom = (pi1Res K F).ker ⊓ H.toSubgroup ∧
      (∀ x, pi1Res K F (ι x) = γ (pi1Res k L x)) ∧
      ι.toMonoidHom.range = H.toSubgroup ⊓ γ.range.comap (pi1Res K F) ∧
      ∀ σ, (j σ : Pi1 K F) = ι (σ : Pi1 k L) := by
  let f := (QuotientGroup.mk' (inertiaKernel K F)).comp j
  have hf : f.ker = inertiaKernel k L := by
    rw [← hker]
    exact Subgroup.ext fun σ ↦ QuotientGroup.eq_one_iff (j σ)
  let ι : Pi1 k L →ₜ* Pi1 K F :=
    { toMonoidHom := QuotientGroup.lift (inertiaKernel k L) f hf.ge
      continuous_toFun := (QuotientGroup.isQuotientMap_mk (inertiaKernel k L)).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp hc) }
  have hι (σ : Gal(Ω L / L)) : (j σ : Pi1 K F) = ι (σ : Pi1 k L) := rfl
  have hcomm (x : Pi1 k L) : pi1Res K F (ι x) = γ (pi1Res k L x) := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    exact hr σ
  have hmem (x : Pi1 k L) : ι x ∈ H.toSubgroup := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    exact hH σ
  have hmap : (pi1Res k L).ker.map ι.toMonoidHom = (pi1Res K F).ker ⊓ H.toSubgroup := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨MonoidHom.mem_ker.mpr ?_, hmem x⟩
      change pi1Res K F (ι x) = 1
      rw [hcomm, MonoidHom.mem_ker.mp hx, map_one]
    · intro x hx
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨τ, hτ, rfl⟩ := hgeom σ hx.1 hx.2
      exact ⟨(τ : Pi1 k L), hτ, rfl⟩
  refine ⟨ι, ?_, hmap, hcomm, ?_, hι⟩
  · apply (injective_iff_map_eq_one ι.toMonoidHom).mpr
    intro x hx
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff σ).mpr (hf.le (MonoidHom.mem_ker.mpr hx))
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨hmem x, pi1Res k L x, (hcomm x).symm⟩
    · intro x hx
      obtain ⟨g, hg⟩ : ∃ g, γ g = pi1Res K F x := hx.2
      obtain ⟨σ, rfl⟩ := hs g
      let y : Pi1 k L := σ
      have hy : pi1Res K F (ι y) = pi1Res K F x := (hcomm y).trans hg
      have hd : x / ι y ∈ (pi1Res k L).ker.map ι.toMonoidHom := by
        rw [hmap]
        refine ⟨?_, H.toSubgroup.div_mem hx.1 (hmem y)⟩
        change x / ι y ∈ (pi1Res K F).ker
        rw [MonoidHom.div_mem_ker_iff, hy]
      obtain ⟨z, _, hz⟩ := hd
      exact ⟨z * y, by rw [map_mul, hz]; exact div_mul_cancel _ _⟩

open IsLocalRing in
/-- Under the restriction used in the local cover comparison of Corollary 9.4 (`cor:full`),
an inertia element restricts to inertia for the restricted place or to the identity
if the restricted valuation is trivial. -/
theorem inertiaKernel_le_comap_restriction {K F k L : Type} [Field K] [Field F] [Algebra K F]
    [Field k] [Field L] [Algebra k L] [CharZero K] [CharZero k]
    (hF : IsCurveFunctionField K F) (i : K →+* k) (e : Ω F →+* Ω L)
    (hi : (algebraMap k (Ω L)).comp i = e.comp (algebraMap K (Ω F)))
    (j : Gal(Ω L / L) →* Gal(Ω F / F)) (hc : Continuous j)
    (hj : ∀ σ x, e (j σ x) = σ (e x)) :
    inertiaKernel k L ≤ (inertiaKernel K F).comap j := by
  let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  have hclosed : IsClosed ((inertiaKernel K F).comap j : Set Gal(Ω L / L)) :=
    (Subgroup.isClosed_topologicalClosure _).preimage hc
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) hclosed
  rintro _ ⟨W, P, hW, τ, hτ, rfl⟩
  let V := W.comap e
  have hcomap (σ : Gal(Ω L / L)) : (σ • W).comap e = j σ • V := by
    ext x
    simp only [V, ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, ← hj, map_inv]
  have hstab : j τ.val ∈ decompositionSubgroup F V :=
    MulAction.mem_stabilizer_iff.mpr ((hcomap τ.val).symm.trans
      (congrArg (fun U : ValuationSubring (Ω L) ↦ U.comap e)
        (MulAction.mem_stabilizer_iff.mp τ.property)))
  let τ' : decompositionSubgroup F V := ⟨j τ.val, hstab⟩
  let f : V →+* W := (e.comp V.subtype).codRestrict W.toSubring fun x ↦ x.property
  have hnonunits (x : Ω F) : e x ∈ W.nonunits ↔ x ∈ V.nonunits := by
    rw [mem_nonunits_iff_or, mem_nonunits_iff_or, ← map_inv₀, map_eq_zero_iff e e.injective]
    rfl
  have hres (a : V) : residue V (τ' • a) = residue V a := by
    have hfa : f (τ' • a) = τ • f a := Subtype.ext (hj τ.val (a : Ω F))
    have ha : residue W (τ • f a) = residue W (f a) := by
      rw [ResidueField.residue_smul]
      exact congrArg (fun g ↦ g (residue W (f a))) (MonoidHom.mem_ker.mp hτ)
    rw [← hfa, ← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff,
      ← coe_mem_nonunits_iff] at ha
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← coe_mem_nonunits_iff]
    exact (hnonunits _).mp ha
  change j τ.val ∈ inertiaKernel K F
  by_cases htop : V.comap (algebraMap F (Ω F)) = ⊤
  · have hFmem (a : F) : algebraMap F (Ω F) a ∈ V := by
      change a ∈ V.comap (algebraMap F (Ω F))
      rw [htop]
      trivial
    have hall (x : Ω F) : x ∈ V := by
      let g := (algebraMap F (Ω F)).codRestrict V.toSubring hFmem
      exact LocalSubring.mem_of_isMax_of_isIntegral V.isMax_toLocalSubring
        (IsIntegral.map_of_comp_eq g (RingHom.id (Ω F)) (RingHom.ext fun _ ↦ rfl)
          (Algebra.IsIntegral.isIntegral x))
    have hfix : j τ.val = 1 := by
      refine AlgEquiv.ext fun x ↦ ?_
      have hx := hres ⟨x, hall x⟩
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
        ← coe_mem_nonunits_iff, mem_nonunits_iff_or] at hx
      exact sub_eq_zero.mp (hx.resolve_right fun h ↦ h (hall _))
    rw [hfix]
    exact one_mem _
  · let Q : WeilCurves.FunctionField.Place K F :=
      ⟨V.comap (algebraMap F (Ω F)), htop, fun a ↦ by
        change e (algebraMap F (Ω F) (algebraMap K F a)) ∈ W
        rw [← IsScalarTower.algebraMap_apply K F (Ω F)]
        have hea : algebraMap k (Ω L) (i a) = e (algebraMap K (Ω F) a) :=
          DFunLike.congr_fun hi a
        rw [← hea]
        exact algebraMap_mem_of_liesOver hW (i a)⟩
    have hQ : LiesOver K F V (Place.ofWC Q) := fun x ↦ Q.mem_iff_ord_nonneg (f := x)
    have hI : τ' ∈ inertiaSubgroup F V := by
      refine MonoidHom.mem_ker.mpr (RingEquiv.ext fun r ↦ ?_)
      obtain ⟨a, rfl⟩ := residue_surjective r
      change τ' • residue V a = residue V a
      rw [← ResidueField.residue_smul]
      exact hres a
    apply Subgroup.le_topologicalClosure
    apply Subgroup.subset_normalClosure
    exact ⟨V, Place.ofWC Q, hQ, τ', hI, rfl⟩

/-- **Extension of the constants of a curve**, for the pointed cover in draft
Corollary 9.4 (`cor:full`) and Lemma 9.3 (`lem:fibre`). Given a finite extension
`E/F` with full field of constants `K`, base change its smooth projective model
along `i`. It remains geometrically connected and its genus does not change.
Realize the function field as the compositum, compatibly with the prescribed
embedding `t` of the algebraic constants. -/
theorem exists_curve_constant_extension [CharZero K] (E : IntermediateField F (Ω F))
    [FiniteDimensional F E] (hE : IsCurveFunctionField K E) (hg : 2 ≤ genus K E)
    {k A : Type} [Field k] [CharZero k] [Field A] [Algebra k A] [IsAlgClosure k A]
    (i : K →+* k) (t : Kbar K F →+* A)
    (ht : (algebraMap k A).comp i = t.comp (algebraMap K (Kbar K F))) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L), IsCurveFunctionField k L ∧ 2 ≤ genus k L ∧
      ∃ (e : Ω F →+* Ω L) (w : A ≃ₐ[k] Kbar k L),
        (∀ x : Kbar K F, e x = (w (t x) : Ω L)) ∧
        (algebraMap L (Ω L)).fieldRange =
          (algebraMap k (Ω L)).fieldRange ⊔ E.toSubfield.map e := by
  let : Algebra K k := i.toAlgebra
  have := ConstantExtension.tensor_domain k hE
  let L := FractionRing (TensorProduct K k E)
  have hL : IsCurveFunctionField k L := ConstantExtension.curve hE L
  refine ⟨L, inferInstance, inferInstance, hL, ?_, ConstantExtension.realize E hE t ht L⟩
  rwa [ConstantExtension.genus_eq hE hL]

/-- **Geometric descent for an everywhere free Galois cover**, in the local
comparison in Corollary 9.4 (`cor:full`). Extend the constants of the curve
field `E/K` to an algebraically closed field `C`. Suppose that a finite Galois
cover of the resulting curve has trivial stabilizers at all closed points.
Its function field is generated over `C` by elements algebraic over `E`.

Normalize the smooth proper model in the extension. The free action gives
a finite étale cover. The theorem `geometric_integral_of_etale_charts` proves
the required function-field descent using derivations on both charts
(compare Stacks Project, Tag 0A49). -/
theorem geometric_cover_le_of_free_action {K E C T : Type}
    [Field K] [CharZero K] [Field E] [Algebra K E] [Field C] [CharZero C]
    [IsAlgClosed C] [Field T] [IsAlgClosed T] [Algebra C T] [Algebra E T]
    (hE : IsCurveFunctionField K E) (i : K →+* C)
    (hi : (algebraMap C T).comp i = (algebraMap E T).comp (algebraMap K E))
    (B : IntermediateField C T)
    (hb : B = IntermediateField.adjoin C (Set.range (algebraMap E T)))
    (hB : IsCurveFunctionField C B)
    (N : IntermediateField B T) [FiniteDimensional B N] [IsGalois B N]
    (hfree : ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : C, algebraMap C N c ∈ V) →
      ∀ g : Gal(N/B), g • V = V → g = 1) :
    N.toSubfield ≤ (algebraicClosure E T).toSubfield ⊔ (algebraMap C T).fieldRange := by
  obtain ⟨t, ht, htE⟩ := exists_parameter_of_adjoin B hb hB
  have he := etale_charts_of_free_action B hB N hfree
  exact cover_le_of_integral_elements B hB N ht _
    (geometric_integral_of_etale_charts hE i hi B hb hB N t ht htE
      (he t ht) (he t⁻¹ (WeilCurves.FunctionField.transcendental_inv ht)))

/-- **Descent of finite unramified covers after extending geometric constants**,
the geometric input to the pointed-cover comparison in Corollary 9.4 (`cor:full`).
Let `E` be the function field of the pointed cover and `L` its extension of constants.
A finite Galois extension of `L` on which all the inertia groups act trivially is
contained in the compositum of the old algebraic closure and the new geometric constants.

Trivial inertia makes the normalization of each chart finite étale. The
coefficient derivations preserve both normalized charts, hence every place.
The horizontal functions generate the covering field over the new constants
and are algebraic over the original function field. -/
theorem finite_unramified_cover_le_geometric_compositum [CharZero K]
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] (hE : IsCurveFunctionField K E)
    {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero k]
    (hL : IsCurveFunctionField k L) (i : K →+* k) (e : Ω F →+* Ω L)
    (hi : (algebraMap k (Ω L)).comp i = e.comp (algebraMap K (Ω F)))
    (hbase : (algebraMap L (Ω L)).fieldRange =
      (algebraMap k (Ω L)).fieldRange ⊔ E.toSubfield.map e)
    (M : IntermediateField L (Ω L)) (hfin : FiniteDimensional L M) (hgal : IsGalois L M)
    (hfix : ∀ g ∈ inertiaSet k L, ∀ x ∈ M, g x = x) :
    M.toSubfield ≤ e.fieldRange ⊔ (Kbar k L).toSubfield := by
  let C := Kbar k L
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap k C).injective
  let : Algebra E (Ω L) := (e.comp (algebraMap E (Ω F))).toAlgebra
  have him : (algebraMap E (Ω L)).fieldRange = E.toSubfield.map e := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  let B := IntermediateField.adjoin C (Set.range (algebraMap E (Ω L)))
  have : Module.IsTorsionFree B (Ω L) := by
    exact Module.isTorsionFree_iff_algebraMap_injective.mpr B.val.injective
  have hb : B.toSubfield = (algebraMap L (Ω L)).fieldRange ⊔ C.toSubfield :=
    geometric_adjoin_eq (k := k) (E := E) (by rw [him, hbase])
  have : IsAlgClosure B (Ω L) := isAlgClosure_geometric_compositum B hb
  let N := IntermediateField.adjoin B (M : Set (Ω L))
  obtain ⟨hN, hgalN⟩ := finite_galois_of_geometric_compositum B hb M
  have hfree := eq_one_of_valuation_stabilizer_of_closure (C := C) N
    (geometric_stabilizer_fixes_compositum hL B hb M hfix)
  let j := (algebraMap k C).comp i
  have hj : (algebraMap C (Ω L)).comp j =
      (algebraMap E (Ω L)).comp (algebraMap K E) := by
    ext x
    change algebraMap C (Ω L) (algebraMap k C (i x)) =
      e (algebraMap F (Ω F) (algebraMap K F x))
    rw [← IsScalarTower.algebraMap_apply k C, ← IsScalarTower.algebraMap_apply K F]
    exact DFunLike.congr_fun hi x
  have hd := geometric_cover_le_of_free_action hE j hj B rfl
    (isCurve_geometric_compositum hL B hb) N hfree
  refine le_trans (show M.toSubfield ≤ N.toSubfield from IntermediateField.subset_adjoin B _)
    (hd.trans (sup_le_sup (algebraicClosure_le_fieldRange (E := E) e rfl) ?_))
  rintro _ ⟨x, rfl⟩
  exact x.property

/-- **Invariance of geometric covers under extension of constants**, for the pointed cover
in draft Corollary 9.4 (`cor:full`). An automorphism over the new function field acting
trivially on the original maximal unramified extension acts trivially on every finite
étale cover after base change. Here triviality on the local constants is expressed by
`hσ`. The open subgroup defines a finite étale cover of the original curve, and every
geometric cover of it descends under extension of algebraically closed fields
(Stacks Project, Tag 0A49). Lift inertia elements and compare the two actions on the
compositum, which contains all finite unramified extensions by descent. -/
theorem mem_inertiaKernel_of_geometric_restriction [CharZero K]
    (hF : IsCurveFunctionField K F) (H : OpenSubgroup (Pi1 K F))
    (hH : H.toSubgroup.map (pi1Res K F) = ⊤)
    {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero k]
    (hL : IsCurveFunctionField k L) (i : K →+* k) (e : Ω F →+* Ω L)
    (hi : (algebraMap k (Ω L)).comp i = e.comp (algebraMap K (Ω F)))
    (hbase : (algebraMap L (Ω L)).fieldRange = (algebraMap k (Ω L)).fieldRange ⊔
      (IntermediateField.fixedField
        (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).toSubfield.map e)
    (σ : Gal(Ω L / L)) (hσ : res k L σ = 1)
    (τ : Gal(Ω F / F)) (hτ : τ ∈ inertiaKernel K F)
    (h : ∀ x, e (τ x) = σ (e x)) : σ ∈ inertiaKernel k L := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let E := IntermediateField.fixedField (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  have he : (algebraMap F (Ω F)).fieldRange.map e ≤ (algebraMap L (Ω L)).fieldRange := by
    rw [hbase]
    apply le_sup_of_le_right
    intro y hy
    obtain ⟨x, ⟨a, rfl⟩, rfl⟩ := Subfield.mem_map.mp hy
    exact Subfield.mem_map.mpr ⟨_, E.algebraMap_mem a, rfl⟩
  let C := e.fieldRange ⊔ (Kbar k L).toSubfield
  have hC : (algebraMap L (Ω L)).fieldRange ≤ C := by
    rw [hbase]
    refine sup_le (le_sup_of_le_right ?_) (le_sup_of_le_left ?_)
    · rintro _ ⟨a, rfl⟩
      exact (Kbar k L).algebraMap_mem a
    · rintro _ ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
  have hconst (x : Kbar K F) : e x ∈ Kbar k L :=
    mem_algebraicClosure_iff.mpr
      ((mem_algebraicClosure_iff.mp x.2).ringHom_of_comp_eq i e i.injective hi)
  obtain ⟨j, hc, hj⟩ := exists_continuous_restriction e he
  obtain ⟨htr, hz⟩ := trdeg_one_of_pointed_baseChange hF hL E e hbase
  have hgeom := geometric_restriction_surjective H e j hj hbase hconst htr hz
  have hlift : inertiaKernel K F ≤ (inertiaKernel k L).map j := by
    apply inertiaKernel_le_map_of_inertiaSet_subset_map j hc
    rintro _ ⟨W, P, hW, a, ha, rfl⟩
    have haI : a.val ∈ inertiaKernel K F :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
        (show a.val ∈ inertiaSet K F from ⟨W, P, hW, a, ha, rfl⟩))
    have haH : (a.val : Pi1 K F) ∈ H := by
      rw [(QuotientGroup.eq_one_iff _).mpr haI]
      exact H.one_mem
    obtain ⟨g, hg, hga⟩ := hgeom a.val (inertiaKernel_le_ker_res haI) haH
    rw [← hga]
    exact exists_geometric_inertia_lift hF hL e hconst he hC htr hz j hj hW g hg
      (hga ▸ MulAction.mem_stabilizer_iff.mp a.property)
  obtain ⟨g, hg, hgj⟩ := hlift hτ
  have hgr : res k L g = 1 := inertiaKernel_le_ker_res hg
  have hagree : C ≤ σ.toRingHom.eqLocusField g.toRingHom := by
    refine sup_le ?_ ?_
    · rintro _ ⟨y, rfl⟩
      change σ (e y) = g (e y)
      rw [← hj g y, hgj, h]
    · intro y hy
      let c : Kbar k L := ⟨y, hy⟩
      change σ (c : Ω L) = g (c : Ω L)
      rw [← res_apply_coe k L σ c, ← res_apply_coe k L g c, hσ, hgr]
  have hfix : (IntermediateField.fixedField (inertiaKernel k L)).toSubfield ≤ C :=
    fixedField_inertiaKernel_le_of_finite_galois C
      (finite_unramified_cover_le_geometric_compositum E hE hL i e hi hbase)
  have hclosed : (IntermediateField.fixedField (inertiaKernel k L)).fixingSubgroup =
      inertiaKernel k L :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_topologicalClosure _⟩
  rw [← hclosed]
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ ?_
  exact (show σ x = g x from hagree (hfix hx)).trans
    ((IntermediateField.mem_fixedField_iff _ _).mp hx g hg)

end SectionConjecture
