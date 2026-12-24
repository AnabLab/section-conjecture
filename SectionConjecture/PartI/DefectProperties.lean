import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import OAI.NumberTheory.ShaAV.Finiteness
import SectionConjecture.AbelianVarieties.Product
import SectionConjecture.AbelianVarieties.ProductField
import SectionConjecture.AbelianVarieties.Subvariety.ProductDimension
import SectionConjecture.Foundations.LogHom
import SectionConjecture.LogBound.Extension.Models
import SectionConjecture.PartI.Defect
import SectionConjecture.PartI.DefectTangent
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny

/-!
# Properties of the logarithmic defect `δ_p(B/K)` (draft §5)

The draft defines `δ_p(B/K)` at the start of §5 (splitglobal.tex l.58–64) and states: "This is
isogeny invariant, nonnegative and additive in products." The proof of Lemma 5.3 (`lem:kcost`,
l.506) also uses "`δ_p(F^∨/K) = δ_p(F/K)` by polarization and additivity"; a polarization is an
isogeny `F → F^∨`, so this is a case of isogeny invariance.

`defect` is independent of the origin chart and the logarithms (`defect_eq_of_chart`), so the
statements below allow any of them.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open TauCeti.AlgebraicGeometry (AbelianVariety)
open scoped MonObj

namespace SectionConjecture

open AV

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- **`δ_p` is nonnegative** (draft §5, splitglobal.tex l.64). The logarithms of `B(K)` lie in
`∏_{v|p} Lie B(K_v)`, of `ℚ_p`-dimension `[K:ℚ] dim B`. -/
theorem defect_nonneg (A : SAV.AbVar K) (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :
    0 ≤ defect p A O u := by
  unfold defect
  exact sub_nonneg.mpr (by exact_mod_cast finrank_defectLogSpace_le p A O u)

section Isogeny

open LogBound.Vertical (base model model_abVar points)

omit [NumberField K] in
private theorem model_group (A : SAV.AbVar K) : (model A).overGrp = A.group := by
  have : IsSFT A.sch.hom := AGp.isSFT_of_over_field A.sch
  exact AGp.overGrp_fromCommOver A.sch

private def modelOverHom {A B : SAV.AbVar K} (f : model A ⟶ model B) : A.sch ⟶ B.sch :=
  f.asOver

private instance modelOverHom_isMonHom {A B : SAV.AbVar K} (f : model A ⟶ model B) :
    IsMonHom (modelOverHom f) := by
  have h : @IsMonHom _ _ _ A.sch B.sch (model A).overGrp.toMonObj
      (model B).overGrp.toMonObj f.asOver := inferInstanceAs (IsMonHom f.asOver)
  rw [model_group A, model_group B] at h
  exact h

omit [NumberField K] in
private theorem exists_modelHom {A B : SAV.AbVar K} (f : A.toTC ⟶ B.toTC) :
    ∃ g : model A ⟶ model B, g.asOver = AbelianVariety.Hom.toOverHom f := by
  let r := AbelianVariety.Hom.toOverHom f
  have hr : @IsMonHom _ _ _ A.sch B.sch (model A).overGrp.toMonObj
      (model B).overGrp.toMonObj r := by
    rw [model_group A, model_group B]
    change IsMonHom (AbelianVariety.Hom.toOverHom f)
    infer_instance
  exact @AGp.exists_asOver _ (model A) (model B) r hr

omit [NumberField K] in
private theorem homPoint_comp_model_nsmul {A B : SAV.AbVar K}
    (f : model A ⟶ model B) (g : model B ⟶ model A) (n : ℕ)
    (h : f ≫ g = n • 𝟙 (model A)) (x : A.Point K) :
    homPoint (modelOverHom g) K (homPoint (modelOverHom f) K x) = n • x := by
  have eval {X Y : SAV.AbVar K} (q : model X ⟶ model Y) (y : X.Point K) :
      points Y K (homPoint (modelOverHom q) K y) = q.pt (base K K) (points X K y) :=
    AGp.evalOver_asOver q (Additive.toMul y)
  apply (points A K).injective
  rw [map_nsmul, eval, eval]
  simpa only [AGp.comp_pt, AddMonoidHom.comp_apply, AGp.nsmul_pt, AGp.id_pt,
    AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply] using AGp.congr_pt h (points A K x)

/-- A homomorphism with torsion cokernel on rational points cannot increase the dimension
of the simultaneous logarithmic image (draft §5). -/
private theorem finrank_defectLogSpace_le_of_hom {A B : SAV.AbVar K} (h : A.sch ⟶ B.sch)
    [IsMonHom h] (C : OriginChart A) (D : OriginChart B)
    (u : ∀ σ : K →+* ℂ_[p], C.Logarithm (EmbCp p σ))
    (v : ∀ σ : K →+* ℂ_[p], D.Logarithm (EmbCp p σ))
    (hs : ∀ y : B.Point K, ∃ (m : ℕ) (x : A.Point K), m ≠ 0 ∧ homPoint h K x = m • y) :
    Module.finrank ℚ_[p] (defectLogSpace p B D v) ≤
      Module.finrank ℚ_[p] (defectLogSpace p A C u) := by
  classical
  let : ∀ σ : K →+* ℂ_[p], NormedField (EmbCp p σ) :=
    fun _ ↦ inferInstanceAs (NormedField ℂ_[p])
  choose a d hd hcoord using fun (σ : K →+* ℂ_[p]) (t : D.R) ↦
    OriginChart.exists_log_coordinate_of_hom h C D (L := EmbCp p σ) t
  let T : (∀ σ : K →+* ℂ_[p], C.R → EmbCp p σ) →ₗ[ℚ_[p]]
      (∀ σ : K →+* ℂ_[p], D.R → EmbCp p σ) :=
    { toFun := fun z σ t ↦ z σ (a σ t) * (d σ t)⁻¹
      map_add' := fun x y ↦ by
        funext σ t
        exact add_mul _ _ _
      map_smul' := fun c x ↦ by
        funext σ t
        exact smul_mul_assoc c (x σ (a σ t)) (d σ t)⁻¹ }
  let uLog := OriginChart.logTuple u
  let vLog := OriginChart.logTuple v
  have hT (x : A.Point K) : T (uLog x) = vLog (homPoint h K x) := by
    funext σ t
    let xσ := A.map (Algebra.ofId K (EmbCp p σ)) x
    change (u σ).log xσ (a σ t) * (d σ t)⁻¹ =
      (v σ).log (B.map (Algebra.ofId K (EmbCp p σ)) (homPoint h K x)) t
    rw [← homPoint_map h]
    have hq := hcoord σ t ((u σ).spec xσ) ((v σ).spec (homPoint h (EmbCp p σ) xσ))
    rw [hq, mul_assoc, mul_inv_cancel₀ (hd σ t), mul_one]
  have hmap : (defectLogSpace p A C u).map T = defectLogSpace p B D v := by
    change (LinearMap.range (MordellWeil.extend p uLog)).map T =
      LinearMap.range (MordellWeil.extend p vLog)
    rw [MordellWeil.range_extend, MordellWeil.range_extend, Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [hT]
      exact Submodule.subset_span ⟨homPoint h K x, rfl⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨m, x, hm, hx⟩ := hs y
      have hmul : T (uLog x) = (m : ℚ_[p]) • vLog y := by
        rw [hT, hx, map_nsmul, Nat.cast_smul_eq_nsmul]
      have hmy : (m : ℚ_[p]) • vLog y ∈ Submodule.span ℚ_[p] (T '' Set.range uLog) :=
        hmul ▸ Submodule.subset_span ⟨uLog x, ⟨x, rfl⟩, rfl⟩
      have hne : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm
      simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using!
        Submodule.smul_mem _ (m : ℚ_[p])⁻¹ hmy
  have : Module.Finite ℤ (A.Point K) := SAV.mordellWeil.fg A K
  let : FiniteDimensional ℚ_[p] (defectLogSpace p A C u) := finiteDimensional_defectLogSpace p A C u
  rw [← hmap]
  exact Submodule.finrank_map_le T _

/-- **`δ_p` is isogeny invariant** (draft §5, splitglobal.tex l.64). An isogeny induces an
isomorphism `A(K) ⊗ ℚ_p ≅ B(K) ⊗ ℚ_p` and an isomorphism on Lie algebras, compatible with the
logarithms. -/
theorem defect_eq_of_isIsogeny {A B : SAV.AbVar K} (f : A.toTC ⟶ B.toTC)
    (hf : TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny f)
    (C : OriginChart A) (D : OriginChart B)
    (u : ∀ σ : K →+* ℂ_[p], C.Logarithm (EmbCp p σ))
    (v : ∀ σ : K →+* ℂ_[p], D.Logarithm (EmbCp p σ)) :
    defect p A C u = defect p B D v := by
  obtain ⟨f', h⟩ := exists_modelHom f
  have hh : f'.alg.hom = AbelianVariety.Hom.toSchemeHom f := congrArg Over.Hom.left h
  have hf' : AGp.Isogeny f' := by
    have hsurj : Surjective f'.alg.hom := hh ▸ hf.surjective
    exact ⟨hh ▸ hf.isFinite,
      AGp.IsogenyTheory.flat (model_abVar A) (model_abVar B) f' hsurj, hsurj⟩
  obtain ⟨m, g, hm, hfg, hgf⟩ := hf'.quasiInv
  have h₁ := finrank_defectLogSpace_le_of_hom p (modelOverHom f') C D u v
    (fun y ↦ ⟨m, homPoint (modelOverHom g) K y, hm, homPoint_comp_model_nsmul g f' m hgf y⟩)
  have h₂ := finrank_defectLogSpace_le_of_hom p (modelOverHom g) D C v u
    (fun x ↦ ⟨m, homPoint (modelOverHom f') K x, hm, homPoint_comp_model_nsmul f' g m hfg x⟩)
  have hd : A.dim = B.dim := by
    change topologicalKrullDim (model A).alg.X = topologicalKrullDim (model B).alg.X
    rw [(model_abVar A).toGood.topologicalKrullDim, (model_abVar B).toGood.topologicalKrullDim,
      AGp.IsogenyTheory.dim (model_abVar A) (model_abVar B) hf']
  have hdNat : A.dimNat = B.dimNat := congrArg (fun d : WithBot ℕ∞ ↦ (d.unbotD 0).toNat) hd
  unfold defect
  rw [hdNat, h₂.antisymm h₁]

end Isogeny

open scoped TensorProduct
open SAV

section ProductLog

variable {K : Type} [Field K] {A B : AbVar K} {C : OriginChart A} {D : OriginChart B}
variable {L : Type} [Field L] [Algebra K L] [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]

private def productLogarithm (u : C.Logarithm L) (v : D.Logarithm L) :
    (C.prod D).Logarithm L := by
  let e := prodEquiv A B L
  let d (x : (A.prod B).Point L) : C.R ⊗[K] D.R →ₗ[K] L :=
    OriginChart.pairDeriv C D (u.spec (e x).1).linear (v.spec (e x).2).linear
  have hd (x : (A.prod B).Point L) (r : C.R) (s : D.R) :
      d x (r ⊗ₜ[K] s) = u.log (e x).1 r * D.atZero L s + C.atZero L r * v.log (e x).2 s := by
    simp [d]
  refine ⟨{ toFun := fun x ↦ d x, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · have h : d 0 = 0 := by
      apply TensorProduct.ext'
      intro r s
      simp [hd, map_zero]
    exact congrArg (fun q : C.R ⊗[K] D.R →ₗ[K] L ↦ (q : C.R ⊗[K] D.R → L)) h
  · intro x y
    have h : d (x + y) = d x + d y := by
      apply TensorProduct.ext'
      intro r s
      simp only [hd, map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add,
        LinearMap.add_apply]
      abel
    exact congrArg (fun q : C.R ⊗[K] D.R →ₗ[K] L ↦ (q : C.R ⊗[K] D.R → L)) h
  · intro x
    have hx := (u.spec (e x).1).prod (v.spec (e x).2)
    change (C.prod D).HasLog x (d x)
    change (C.prod D).HasLog (e.symm (e x)) (d x) at hx
    simpa only [e.symm_apply_apply] using hx

private theorem productLogarithm_tmul (u : C.Logarithm L) (v : D.Logarithm L)
    (x : (A.prod B).Point L) (r : C.R) (s : D.R) :
    (productLogarithm u v).log x (r ⊗ₜ[K] s) =
      u.log (prodEquiv A B L x).1 r * D.atZero L s +
        C.atZero L r * v.log (prodEquiv A B L x).2 s := by
  change OriginChart.pairDeriv C D _ _ (r ⊗ₜ[K] s) = _
  rw [OriginChart.pairDeriv_tmul, OriginChart.HasLog.linear_apply, OriginChart.HasLog.linear_apply]

private theorem productLogarithm_tmul_one (u : C.Logarithm L) (v : D.Logarithm L)
    (x : (A.prod B).Point L) (r : C.R) :
    (productLogarithm u v).log x (r ⊗ₜ[K] 1) = u.log (prodEquiv A B L x).1 r := by
  exact (u.spec (prodEquiv A B L x).1).tmul_one (v.spec (prodEquiv A B L x).2) r

private theorem productLogarithm_one_tmul (u : C.Logarithm L) (v : D.Logarithm L)
    (x : (A.prod B).Point L) (s : D.R) :
    (productLogarithm u v).log x (1 ⊗ₜ[K] s) = v.log (prodEquiv A B L x).2 s := by
  exact (u.spec (prodEquiv A B L x).1).one_tmul (v.spec (prodEquiv A B L x).2) s

end ProductLog

section Dimension

open AlgebraicGeometry

private theorem dimNat_prod {K : Type} [Field K] {A B : AbVar K}
    (C : OriginChart A) (D : OriginChart B) : (A.prod B).dimNat = A.dimNat + B.dimNat := by
  have : IsIntegral A.sch.left := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  have : IsIntegral B.sch.left := GeometricallyIntegral.isIntegral_of_subsingleton B.sch.hom
  have : IsIntegral (A.prod B).sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A.prod B).sch.hom
  have : Nontrivial C.R := C.origin.toRingHom.domain_nontrivial
  have : Nontrivial D.R := D.origin.toRingHom.domain_nontrivial
  have : Nontrivial (C.prod D).R := (C.prod D).origin.toRingHom.domain_nontrivial
  have : IsOpenImmersion C.inclusion.left := C.isOpen
  have : IsOpenImmersion D.inclusion.left := D.isOpen
  have : IsOpenImmersion (C.prod D).inclusion.left := (C.prod D).isOpen
  have := SAV.finiteType_patch C.inclusion
  have := SAV.finiteType_patch D.inclusion
  have := Algebra.FiniteType.isNoetherianRing K C.R
  have hdim : (A.prod B).dim = A.dim + B.dim := by
    change topologicalKrullDim (A.prod B).sch.left =
      topologicalKrullDim A.sch.left + topologicalKrullDim B.sch.left
    rw [AV.Subvariety.chart_dimension (C.prod D).inclusion, AV.Subvariety.chart_dimension C.inclusion,
      AV.Subvariety.chart_dimension D.inclusion]
    exact TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType C.R D.R
  let a := Module.finrank K A.toTC.TangentSpace
  let b := Module.finrank K B.toTC.TangentSpace
  have ha : A.dim = ((a : ℕ∞) : WithBot ℕ∞) :=
    (TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_eq_dim A.toTC).symm
  have hb : B.dim = ((b : ℕ∞) : WithBot ℕ∞) :=
    (TauCeti.AlgebraicGeometry.AbelianVariety.finrank_tangentSpace_eq_dim B.toTC).symm
  have hab : ((a : ℕ∞) : WithBot ℕ∞) + ((b : ℕ∞) : WithBot ℕ∞) =
      (((a + b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [← WithBot.coe_add, Nat.cast_add]
  unfold SAV.AbVar.dimNat
  rw [hdim, ha, hb, hab]
  simp only [WithBot.unbotD_coe, ENat.toNat_natCast]

end Dimension

local instance (σ : K →+* ℂ_[p]) : IsTopologicalRing (EmbCp p σ) :=
  inferInstanceAs (IsTopologicalRing ℂ_[p])

private theorem finrank_defectLogSpace_prod {A B : AbVar K} (C : OriginChart A) (D : OriginChart B)
    (u : ∀ σ : K →+* ℂ_[p], C.Logarithm (EmbCp p σ))
    (v : ∀ σ : K →+* ℂ_[p], D.Logarithm (EmbCp p σ)) :
    Module.finrank ℚ_[p] (defectLogSpace p (A.prod B) (C.prod D)
      (fun σ ↦ productLogarithm (u σ) (v σ))) =
      Module.finrank ℚ_[p] (defectLogSpace p A C u) + Module.finrank ℚ_[p] (defectLogSpace p B D v) := by
  let up (σ : K →+* ℂ_[p]) := productLogarithm (u σ) (v σ)
  let S := defectLogSpace p (A.prod B) (C.prod D) up
  let U := defectLogSpace p A C u
  let V := defectLogSpace p B D v
  let split : (∀ σ : K →+* ℂ_[p], (C.prod D).R → EmbCp p σ) →ₗ[ℚ_[p]]
      (∀ σ : K →+* ℂ_[p], C.R → EmbCp p σ) × (∀ σ : K →+* ℂ_[p], D.R → EmbCp p σ) :=
    { toFun := fun x ↦ (fun σ r ↦ x σ (r ⊗ₜ[K] 1), fun σ s ↦ x σ (1 ⊗ₜ[K] s))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htuple (x : A.Point K) (y : B.Point K) :
      split (OriginChart.logTuple up (prodPoint x y)) =
        (OriginChart.logTuple u x, OriginChart.logTuple v y) := by
    apply Prod.ext
    · funext σ r
      change (up σ).log ((A.prod B).map (Algebra.ofId K (EmbCp p σ)) (prodPoint x y)) (r ⊗ₜ[K] 1) =
        (u σ).log (A.map (Algebra.ofId K (EmbCp p σ)) x) r
      rw [map_prodPoint, productLogarithm_tmul_one, prodEquiv_prodPoint]
    · funext σ s
      change (up σ).log ((A.prod B).map (Algebra.ofId K (EmbCp p σ)) (prodPoint x y)) (1 ⊗ₜ[K] s) =
        (v σ).log (B.map (Algebra.ofId K (EmbCp p σ)) y) s
      rw [map_prodPoint, productLogarithm_one_tmul, prodEquiv_prodPoint]
  have himg : split '' Set.range (OriginChart.logTuple up) =
      Set.range (OriginChart.logTuple u) ×ˢ Set.range (OriginChart.logTuple v) := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨⟨x, y⟩, rfl⟩ := (prodEquiv A B K).symm.surjective z
      rw [prodEquiv_symm, htuple]
      exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · rintro ⟨_, _⟩ ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      exact ⟨_, ⟨prodPoint x y, rfl⟩, htuple x y⟩
  have hmap : S.map split = U.prod V := by
    change (LinearMap.range (MordellWeil.extend p (OriginChart.logTuple up))).map split =
      (LinearMap.range (MordellWeil.extend p (OriginChart.logTuple u))).prod
        (LinearMap.range (MordellWeil.extend p (OriginChart.logTuple v)))
    simp only [MordellWeil.range_extend, Submodule.map_span, himg]
    exact Submodule.span_prod_eq (R := ℚ_[p])
      (show 0 ∈ Set.range (OriginChart.logTuple u) from ⟨0, map_zero _⟩)
      (show 0 ∈ Set.range (OriginChart.logTuple v) from ⟨0, map_zero _⟩)
  -- Pure tensor values are determined by the two restrictions, and the formula is linear.
  have hform (ξ : ∀ σ : K →+* ℂ_[p], (C.R ⊗[K] D.R) → EmbCp p σ) (hξ : ξ ∈ S) :
      ∀ σ : K →+* ℂ_[p], (∀ t t', ξ σ (t + t') = ξ σ t + ξ σ t') ∧
        ∀ r s, ξ σ (r ⊗ₜ[K] s) =
          ξ σ (r ⊗ₜ[K] 1) * D.atZero (EmbCp p σ) s +
            C.atZero (EmbCp p σ) r * ξ σ (1 ⊗ₜ[K] s) := by
    change ξ ∈ LinearMap.range (MordellWeil.extend p (OriginChart.logTuple up)) at hξ
    rw [MordellWeil.range_extend] at hξ
    induction hξ using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨z, rfl⟩ := ht
      intro σ
      let x := (A.prod B).map (Algebra.ofId K (EmbCp p σ)) z
      change (∀ t t', (up σ).log x (t + t') = (up σ).log x t + (up σ).log x t') ∧ _
      refine ⟨fun t t' ↦ ((up σ).spec x).add t t', fun r s ↦ ?_⟩
      change (up σ).log x (r ⊗ₜ[K] s) =
        (up σ).log x (r ⊗ₜ[K] 1) * D.atZero (EmbCp p σ) s +
          C.atZero (EmbCp p σ) r * (up σ).log x (1 ⊗ₜ[K] s)
      rw [productLogarithm_tmul_one, productLogarithm_one_tmul, productLogarithm_tmul]
    | zero =>
      intro σ
      constructor
      · intro t t'
        change (0 : EmbCp p σ) = 0 + 0
        rw [add_zero]
      · intro r s
        change (0 : EmbCp p σ) = 0 * D.atZero (EmbCp p σ) s + C.atZero (EmbCp p σ) r * 0
        rw [zero_mul, mul_zero, add_zero]
    | add x y _ _ hx hy =>
      intro σ
      obtain ⟨hxa, hxm⟩ := hx σ
      obtain ⟨hya, hym⟩ := hy σ
      constructor
      · intro t t'
        change x σ (t + t') + y σ (t + t') = (x σ t + y σ t) + (x σ t' + y σ t')
        rw [hxa, hya]
        abel
      · intro r s
        change x σ (r ⊗ₜ[K] s) + y σ (r ⊗ₜ[K] s) =
          (x σ (r ⊗ₜ[K] 1) + y σ (r ⊗ₜ[K] 1)) * D.atZero (EmbCp p σ) s +
            C.atZero (EmbCp p σ) r * (x σ (1 ⊗ₜ[K] s) + y σ (1 ⊗ₜ[K] s))
        rw [hxm, hym, add_mul, mul_add]
        abel
    | smul a x _ hx =>
      intro σ
      obtain ⟨hxa, hxm⟩ := hx σ
      constructor
      · intro t t'
        change a • x σ (t + t') = a • x σ t + a • x σ t'
        rw [hxa, smul_add]
      · intro r s
        change a • x σ (r ⊗ₜ[K] s) =
          (a • x σ (r ⊗ₜ[K] 1)) * D.atZero (EmbCp p σ) s +
            C.atZero (EmbCp p σ) r * (a • x σ (1 ⊗ₜ[K] s))
        rw [hxm, smul_add, smul_mul_assoc, mul_smul_comm]
  let g : S →ₗ[ℚ_[p]] U.prod V :=
    (split.domRestrict S).codRestrict (U.prod V) fun x ↦ hmap ▸ ⟨x, x.property, rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro ξ hξ
      apply Subtype.ext
      funext σ t
      obtain ⟨ha, hp⟩ := hform ξ.val ξ.property σ
      have hl (r : C.R) : ξ.val σ (r ⊗ₜ[K] 1) = 0 :=
        congrArg (fun z : U.prod V ↦ z.val.1 σ r) hξ
      have hr (s : D.R) : ξ.val σ (1 ⊗ₜ[K] s) = 0 :=
        congrArg (fun z : U.prod V ↦ z.val.2 σ s) hξ
      change ξ.val σ (t : C.R ⊗[K] D.R) = 0
      induction t using TensorProduct.inductionOn with
      | tmul r s => rw [hp, hl, hr, zero_mul, mul_zero, add_zero]
      | add t t' ht ht' => rw [ha, ht, ht', add_zero]
    · intro z
      obtain ⟨x, hx, he⟩ : z.val ∈ S.map split := hmap.symm ▸ z.property
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have : Module.Finite ℤ (A.Point K) := SAV.mordellWeil.fg A K
  have : Module.Finite ℤ (B.Point K) := SAV.mordellWeil.fg B K
  have : FiniteDimensional ℚ_[p] U := finiteDimensional_defectLogSpace p A C u
  have : FiniteDimensional ℚ_[p] V := finiteDimensional_defectLogSpace p B D v
  calc
    Module.finrank ℚ_[p] S = Module.finrank ℚ_[p] (U.prod V) := (LinearEquiv.ofBijective g hg).finrank_eq
    _ = Module.finrank ℚ_[p] (U × V) := (Submodule.prodEquiv U V).finrank_eq
    _ = _ := Module.finrank_prod

/-- **`δ_p` is additive in products** (draft §5, splitglobal.tex l.64). The points, the Lie
algebras and the logarithms of `A × B` are the products of those of `A` and `B`. -/
theorem defect_prod (A B : SAV.AbVar K) (C : OriginChart A) (D : OriginChart B)
    (W : OriginChart (A.prod B))
    (u : ∀ σ : K →+* ℂ_[p], C.Logarithm (EmbCp p σ))
    (v : ∀ σ : K →+* ℂ_[p], D.Logarithm (EmbCp p σ))
    (w : ∀ σ : K →+* ℂ_[p], W.Logarithm (EmbCp p σ)) :
    defect p (A.prod B) W w = defect p A C u + defect p B D v := by
  rw [defect_eq_of_chart p (A.prod B) W (C.prod D) w (fun σ ↦ productLogarithm (u σ) (v σ))]
  unfold defect
  rw [dimNat_prod C D, finrank_defectLogSpace_prod p C D u v]
  push_cast
  ring

end SectionConjecture
