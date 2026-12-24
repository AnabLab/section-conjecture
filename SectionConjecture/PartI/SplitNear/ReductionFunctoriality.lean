import SectionConjecture.AbelianVarieties.GoodReductionSpecialHom
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.PartI.GoodModelClosed
import SectionConjecture.PartI.UnramifiedReduction

/-!
# Reduction kernels under homomorphisms and scalar extension

Draft §4, `splitlocal.tex`, lines 344–356. To compare a point with its conjugate, first
transport the point along an embedding of valued fields. After extending the field of
definition, a homomorphism of generic fibres over a discretely valued field extends to
the good models and so preserves congruence to zero. The last lemma identifies the
points obtained by two successive base changes with those obtained directly.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.AbelianScheme.HomExtension
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.SplitLocal

/-- Homomorphisms between abelian varieties with good reduction over a discrete valuation ring
carry the kernel of reduction modulo an ideal into the corresponding kernel on the target.
This is the functoriality of the formal ball used in draft §4, `splitlocal.tex` l.344–356. -/
theorem reductionMod_eq_zero_of_hom {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {O : ValuationSubring K} {W : ValuationSubring Ω} [IsDiscreteValuationRing O]
    {A B : SAV.AbVar K} (𝒜 : A.GoodModel O) (ℬ : B.GoodModel O)
    (hW : W.comap (algebraMap K Ω) = O) (I : Ideal W) (f : A.sch ⟶ B.sch) [IsMonHom f]
    (x : A.Point Ω) (y : B.Point Ω) (hxy : Additive.toMul x ≫ f = Additive.toMul y)
    (hx : 𝒜.reductionMod hW I x = 0) : ℬ.reductionMod hW I y = 0 := by
  obtain ⟨F, ⟨hF, hgen⟩, -⟩ := neron_extension_of_abelian_hom (R := O) (K := K) 𝒜.sch ℬ.sch
    (𝒜.generic.hom ≫ f ≫ ℬ.generic.inv) inferInstance
  have hcomm : 𝒜.generic.inv ≫ (genericFibre O).map F = f ≫ ℬ.generic.inv := by
    rw [hgen, Iso.inv_hom_id_assoc]
  let s := Spec.map (CommRingCat.ofHom (algebraMap O K))
  have hproj : ((genericFibre O).map F).left ≫ pullback.fst ℬ.sch.hom s =
      pullback.fst 𝒜.sch.hom s ≫ F.left := pullback_map_fst s F
  have hleft : 𝒜.generic.inv.left ≫ ((genericFibre O).map F).left =
      f.left ≫ ℬ.generic.inv.left := congrArg CommaMorphism.left hcomm
  have hcomp : 𝒜.genericInclusion ≫ F.left = f.left ≫ ℬ.genericInclusion := by
    change (𝒜.generic.inv.left ≫ pullback.fst 𝒜.sch.hom s) ≫ F.left =
      f.left ≫ ℬ.generic.inv.left ≫ pullback.fst ℬ.sch.hom s
    rw [Category.assoc, ← hproj, ← Category.assoc, hleft, Category.assoc]
  let u := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x)
  let v := (ℬ.integralPointEquiv hW).symm (ℬ.genericPoint y)
  have huv : 𝒜.pointHom ℬ (integralMap hW) F u = v := by
    apply (ℬ.bijective_restrictGeneric hW).injective
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫ ((Additive.toMul u).left ≫ F.left) =
      Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫ (Additive.toMul v).left
    dsimp only [u, v]
    rw [← Category.assoc, 𝒜.extend_spec hW x, ℬ.extend_spec hW y, Category.assoc, hcomp,
      ← Category.assoc]
    exact congrArg (fun z : SAV.spec K Ω ⟶ B.sch => z.left ≫ ℬ.genericInclusion) hxy
  let q := Ideal.Quotient.mk I
  have hred : 𝒜.pointHom ℬ (q.comp (integralMap hW)) F (𝒜.reductionMod hW I x) =
      ℬ.reductionMod hW I y := by
    apply Additive.toMul.injective
    change (specOverMap q rfl ≫ Additive.toMul u) ≫ F = specOverMap q rfl ≫ Additive.toMul v
    rw [Category.assoc, ← 𝒜.toMul_pointHom ℬ (integralMap hW) F u, huv]
  rw [← hred, hx, map_zero]

/-- Congruence to zero modulo `p ^ n` is preserved by a field embedding that maps the
valuation subring into the target valuation subring (draft §4, `splitlocal.tex` l.344–356). -/
theorem reductionMod_eq_zero_of_map {K Ω Ω' : Type} [Field K] [Field Ω] [Field Ω']
    [Algebra K Ω] [Algebra K Ω'] {O : ValuationSubring K} {W : ValuationSubring Ω}
    {W' : ValuationSubring Ω'} {A : SAV.AbVar K} (𝒜 : A.GoodModel O)
    (hW : W.comap (algebraMap K Ω) = O) (hW' : W'.comap (algebraMap K Ω') = O)
    (p n : ℕ) (σ : Ω →ₐ[K] Ω') (hσ : ∀ x, x ∈ W → σ x ∈ W') (x : A.Point Ω)
    (hx : 𝒜.reductionMod hW (Ideal.span {(p : W) ^ n}) x = 0) :
    𝒜.reductionMod hW' (Ideal.span {(p : W') ^ n}) (A.map σ x) = 0 := by
  let τ : W →+* W' := ((σ : Ω →+* Ω').comp W.subtype).codRestrict W'.toSubring
    fun w => hσ w w.property
  have hτ (w : W) : (τ w : Ω') = σ w := rfl
  let I : Ideal W := Ideal.span {(p : W) ^ n}
  let J : Ideal W' := Ideal.span {(p : W') ^ n}
  let j := Ideal.Quotient.mk I
  let j' := Ideal.Quotient.mk J
  have hI : I ≤ J.comap τ := by
    refine Ideal.span_le.mpr ?_
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    change τ ((p : W) ^ n) ∈ J
    rw [map_pow, map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  let ψ := Ideal.quotientMap J τ hI
  have hψ : ψ.comp j = j'.comp τ := Ideal.quotientMap_comp_mk hI
  have hψ' : ψ.comp (j.comp (integralMap hW)) = j'.comp (integralMap hW') := by
    rw [← RingHom.comp_assoc, hψ, RingHom.comp_assoc, comp_integralMap hW hW' σ τ hτ]
  change 𝒜.pointMap j rfl ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x)) = 0 at hx
  change 𝒜.pointMap j' rfl
    ((𝒜.integralPointEquiv hW').symm (𝒜.genericPoint (A.map σ x))) = 0
  rw [𝒜.integralPoint_map hW hW' σ τ hτ, pointMap_pointMap, 𝒜.pointMap_congr' hψ.symm,
    ← pointMap_pointMap 𝒜 j ψ rfl hψ', hx, map_zero]

/-- Iterated base change of an abelian variety agrees with direct base change, with the
corresponding identification on points used for the trace in the proof of Theorem 4.3
(`splitnorm`). -/
theorem exists_towerIso_point {k : Type} [Field k] (B : SAV.AbVar k) (E L Ω : Type)
    [Field E] [Field L] [Field Ω] [Algebra k E] [Algebra k L] [Algebra k Ω]
    [Algebra E L] [Algebra E Ω] [Algebra L Ω]
    [IsScalarTower k E L] [IsScalarTower k E Ω] [IsScalarTower E L Ω]
    [IsScalarTower k L Ω] :
    ∃ e : ((B.baseChange E).baseChange L).sch ≅ (B.baseChange L).sch,
      IsMonHom e.hom ∧ ∀ x : (B.baseChange E).Point Ω,
        Additive.toMul ((AV.baseChangePointEquiv (k := L) (B.baseChange E) Ω).symm x) ≫ e.hom =
          Additive.toMul ((AV.baseChangePointEquiv (k := L) B Ω).symm
            (AV.baseChangePointEquiv (k := E) B Ω x)) := by
  let e : ((B.baseChange E).baseChange L).sch ≅ (B.baseChange L).sch :=
    avTowerOver E L B.toTC
  refine ⟨e, ?_, ?_⟩
  · change IsMonHom (avTowerOver E L B.toTC).hom
    rw [← toOverHom_avTowerIso_hom]
    infer_instance
  · intro x
    let y := (AV.baseChangePointEquiv (k := L) (B.baseChange E) Ω).symm x
    let z := (AV.baseChangePointEquiv (k := L) B Ω).symm
      (AV.baseChangePointEquiv (k := E) B Ω x)
    change Additive.toMul y ≫ e.hom = Additive.toMul z
    apply Over.OverMorphism.ext
    apply bc_ext (L := L) (W := B.sch)
    · have he : e.hom.left ≫ bcFst L B.sch =
          bcFst L (B.baseChange E).sch ≫ bcFst E B.sch := by
        exact towerIso_hom_fst B.sch
      have hy : (Additive.toMul y).left ≫ bcFst L (B.baseChange E).sch =
          (Additive.toMul x).left := by
        simpa only [y, AddEquiv.apply_symm_apply] using!
          (AV.baseChangePointEquiv_left (k := L) (B.baseChange E) Ω y).symm
      have hz : (Additive.toMul z).left ≫ bcFst L B.sch =
          (Additive.toMul x).left ≫ bcFst E B.sch := by
        simpa only [z, AddEquiv.apply_symm_apply, AV.baseChangePointEquiv_left] using!
          (AV.baseChangePointEquiv_left (k := L) B Ω z).symm
      calc
        (Additive.toMul y ≫ e.hom).left ≫ bcFst L B.sch =
            (Additive.toMul y).left ≫ (e.hom.left ≫ bcFst L B.sch) := Category.assoc _ _ _
        _ = (Additive.toMul y).left ≫ (bcFst L (B.baseChange E).sch ≫ bcFst E B.sch) :=
          congrArg ((Additive.toMul y).left ≫ ·) he
        _ = ((Additive.toMul y).left ≫ bcFst L (B.baseChange E).sch) ≫ bcFst E B.sch :=
          (Category.assoc _ _ _).symm
        _ = (Additive.toMul x).left ≫ bcFst E B.sch := congrArg (· ≫ bcFst E B.sch) hy
        _ = (Additive.toMul z).left ≫ bcFst L B.sch := hz.symm
    · exact (Over.w (Additive.toMul y ≫ e.hom)).trans (Over.w (Additive.toMul z)).symm

end SectionConjecture.SplitLocal
