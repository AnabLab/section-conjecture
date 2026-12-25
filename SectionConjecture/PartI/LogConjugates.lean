import SectionConjecture.AbelianVarieties.ProductField
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.LogHom
import SectionConjecture.PartI.Defect

/-!
# Logarithms on the product of conjugates

For the Weil restriction formula (draft §7, layerfinite.tex, lines 114–118), it suffices to
compare finite linear relations among logarithms of rational points. Such relations persist
under homomorphisms, are detected factor by factor on a product, and can be tested before
extending scalars in the origin chart. We apply this to the product over embeddings into
`ℂ_p` in `AV.OriginChart.exists_hasLog_conjProd`.
-/

noncomputable section

open CategoryTheory SAV
open scoped MonObj TensorProduct

namespace SectionConjecture.AV.OriginChart

variable {k L M : Type} [Field k]

section Hom

variable [NormedField L] [Algebra k L] {A B : AbVar k}

/-- A linear relation between point logarithms remains valid after applying a homomorphism. -/
theorem sum_log_eq_zero_of_hom (h : A.sch ⟶ B.sch) [IsMonHom h]
    (C : OriginChart A) (D : OriginChart B) {x : M → A.Point L}
    {z : M → C.R → L} {w : M → D.R → L}
    (hz : ∀ a, C.HasLog (x a) (z a)) (hw : ∀ a, D.HasLog (homPoint h L (x a)) (w a))
    (s : Finset M) (c : M → L) (hzero : ∀ r, ∑ a ∈ s, c a * z a r = 0) :
    ∀ r, ∑ a ∈ s, c a * w a r = 0 := by
  intro t
  obtain ⟨r, d, hd, he⟩ := exists_log_coordinate_of_hom h C D t (L := L)
  have hrel (a : M) : w a t * d = z a r := (he (hz a) (hw a)).symm
  have hzero' : (∑ a ∈ s, c a * w a t) * d = 0 := by
    simp_rw [Finset.sum_mul, mul_assoc, hrel]
    exact hzero r
  exact (mul_eq_zero.mp hzero').resolve_right hd

end Hom

section Iso

/-- An isomorphism of abelian varieties preserves and reflects the linear relations among the
logarithms of corresponding points (`sum_log_eq_zero_of_hom` both ways). -/
theorem sum_log_eq_zero_iff_of_iso [NormedField L] {A B : AbVar L} (e : A.toTC ≅ B.toTC)
    (C : OriginChart A) (D : OriginChart B) {x : M → A.Point L} {y : M → B.Point L}
    (he : ∀ a, (x a).toMul ≫ TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom =
      (y a).toMul)
    {z : M → C.R → L} {w : M → D.R → L}
    (hz : ∀ a, C.HasLog (x a) (z a)) (hw : ∀ a, D.HasLog (y a) (w a))
    (s : Finset M) (c : M → L) :
    (∀ r, ∑ a ∈ s, c a * z a r = 0) ↔ ∀ r, ∑ a ∈ s, c a * w a r = 0 := by
  let f : A.sch ⟶ B.sch := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom
  let g : B.sch ⟶ A.sch := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.inv
  have hf : IsMonHom f :=
    inferInstanceAs (IsMonHom
      (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom))
  have hg : IsMonHom g :=
    inferInstanceAs (IsMonHom
      (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.inv))
  have hxy (a : M) : homPoint f L (x a) = y a :=
    congrArg Additive.ofMul (he a)
  have hyx (a : M) : homPoint g L (y a) = x a := by
    apply Additive.toMul.injective
    change (y a).toMul ≫ TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.inv =
      (x a).toMul
    rw [← he]
    let i : A.sch ≅ B.sch :=
      TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverFunctor.mapIso e
    change ((x a).toMul ≫ i.hom) ≫ i.inv = (x a).toMul
    exact (Category.assoc _ i.hom i.inv).trans
      ((congrArg ((x a).toMul ≫ ·) i.hom_inv_id).trans (Category.comp_id _))
  exact ⟨sum_log_eq_zero_of_hom f C D hz (fun a ↦ by rw [hxy]; exact hw a) s c,
    sum_log_eq_zero_of_hom g D C hw (fun a ↦ by rw [hyx]; exact hz a) s c⟩

end Iso

section BaseChange

variable {κ V : Type} [Field κ] [Field L] [Algebra k κ] [Algebra k L] [Algebra κ L]
  [IsScalarTower k κ L] [AddCommGroup V] [Module k V]

/-- Scalar extension preserves and reflects linear relations between the original maps. -/
theorem forall_sum_liftBaseChange_eq_zero_iff (z : M → V →ₗ[k] L)
    (s : Finset M) (c : M → L) :
    (∀ t : κ ⊗[k] V, ∑ a ∈ s, c a * (z a).liftBaseChange κ t = 0) ↔
      ∀ r, ∑ a ∈ s, c a * z a r = 0 := by
  constructor
  · intro h r
    simpa only [LinearMap.liftBaseChange_tmul, one_smul] using h (1 ⊗ₜ[k] r)
  · intro h t
    induction t using TensorProduct.inductionOn with
    | tmul b r =>
      simp only [LinearMap.liftBaseChange_tmul, Algebra.smul_def]
      simp_rw [mul_left_comm (c _) (algebraMap κ L b), ← Finset.mul_sum, h, mul_zero]
    | add r t hr ht =>
      simp only [map_add, mul_add, Finset.sum_add_distrib, hr, ht, add_zero]

end BaseChange

section Product

variable [Field L] [Algebra k L] [TopologicalSpace L] [T2Space L] [IsTopologicalRing L]

private theorem forall_sum_pairDeriv_eq_zero_iff {A B : AbVar k}
    (C : OriginChart A) (D : OriginChart B) {x : M → A.Point L} {y : M → B.Point L}
    {z : M → C.R → L} {w : M → D.R → L}
    (hz : ∀ a, C.HasLog (x a) (z a)) (hw : ∀ a, D.HasLog (y a) (w a))
    (s : Finset M) (c : M → L) :
    (∀ r : C.R ⊗[k] D.R, ∑ a ∈ s, c a * pairDeriv C D (hz a).linear (hw a).linear r = 0) ↔
      (∀ r, ∑ a ∈ s, c a * z a r = 0) ∧ (∀ r, ∑ a ∈ s, c a * w a r = 0) := by
  constructor
  · intro h
    constructor
    · intro r
      simpa only [HasLog.tmul_one] using h (r ⊗ₜ[k] 1)
    · intro r
      simpa only [HasLog.one_tmul] using h (1 ⊗ₜ[k] r)
  · rintro ⟨h₁, h₂⟩ r
    induction r using TensorProduct.inductionOn with
    | tmul r t =>
      simp only [pairDeriv_tmul, HasLog.linear_apply, mul_add, Finset.sum_add_distrib]
      simp_rw [← mul_assoc, mul_comm (c _) (C.atZero L r), mul_assoc (C.atZero L r),
        ← Finset.sum_mul, ← Finset.mul_sum, h₁, h₂, zero_mul, mul_zero, add_zero]
    | add r t hr ht =>
      simp only [map_add, mul_add, Finset.sum_add_distrib, hr, ht, add_zero]

private theorem exists_hasLog_piFin_iff (n : ℕ) (A : Fin n → AbVar k)
    (C : ∀ i, OriginChart (A i)) (x : M → (piFin n A).Point L) (z : ∀ i, M → (C i).R → L)
    (hz : ∀ i a, (C i).HasLog (piFinPointEquiv L n A (x a) i) (z i a)) :
    ∃ (D : OriginChart (piFin n A)) (w : M → D.R → L), (∀ a, D.HasLog (x a) (w a)) ∧
      ∀ (s : Finset M) (c : M → L),
        (∀ r, ∑ a ∈ s, c a * w a r = 0) ↔ ∀ i r, ∑ a ∈ s, c a * z i a r = 0 := by
  induction n with
  | zero =>
    obtain ⟨D⟩ := originChart_nonempty (unit k)
    refine ⟨D, 0, fun a ↦ ?_, fun s c ↦ ?_⟩
    · rw [@Subsingleton.elim _ (unit_point_subsingleton L) (x a) 0]
      exact D.hasLog_zero
    · simp
  | succ n ih =>
    let A' : Fin n → AbVar k := fun i ↦ A i.succ
    let b := prodEquiv (A 0) (piFin n A') L
    have h₀ (a) : (C 0).HasLog (b (x a)).1 (z 0 a) := hz 0 a
    have h₁ (i : Fin n) (a) : (C i.succ).HasLog
        (piFinPointEquiv L n A' (b (x a)).2 i) (z i.succ a) := hz i.succ a
    obtain ⟨D, w, hw, hD⟩ := ih A' (fun i ↦ C i.succ) (fun a ↦ (b (x a)).2)
      (fun i ↦ z i.succ) h₁
    refine ⟨(C 0).prod D, fun a ↦ pairDeriv (C 0) D (h₀ a).linear (hw a).linear, ?_, ?_⟩
    · intro a
      have hp := (h₀ a).prod (hw a)
      have hb : prodPoint (b (x a)).1 (b (x a)).2 = x a := by
        rw [← prodEquiv_symm]
        exact b.symm_apply_apply (x a)
      exact hb ▸ hp
    · intro s c
      change (∀ r : (C 0).R ⊗[k] D.R,
        ∑ a ∈ s, c a * pairDeriv (C 0) D (h₀ a).linear (hw a).linear r = 0) ↔ _
      rw [forall_sum_pairDeriv_eq_zero_iff (C 0) D h₀ hw s c, hD]
      constructor
      · intro h i
        exact Fin.cases h.1 h.2 i
      · intro h
        exact ⟨h 0, fun i ↦ h i.succ⟩

/-- A log on a product can be chosen to encode precisely the linear relations on its
coordinate logarithms. -/
theorem exists_hasLog_pi_iff {I : Type} [Fintype I] (A : I → AbVar k)
    (C : ∀ i, OriginChart (A i)) (x : M → (AbVar.pi A).Point L) (z : ∀ i, M → (C i).R → L)
    (hz : ∀ i a, (C i).HasLog (piPointEquiv A L (x a) i) (z i a)) :
    ∃ (D : OriginChart (AbVar.pi A)) (w : M → D.R → L), (∀ a, D.HasLog (x a) (w a)) ∧
      ∀ (s : Finset M) (c : M → L),
        (∀ r, ∑ a ∈ s, c a * w a r = 0) ↔ ∀ i r, ∑ a ∈ s, c a * z i a r = 0 := by
  let e := (Fintype.equivFin I).symm
  let A' : Fin (Fintype.card I) → AbVar k := fun i ↦ A (e i)
  have he (a : M) (i : Fin (Fintype.card I)) :
      piPointEquiv A L (x a) (e i) = piFinPointEquiv L _ A' (x a) i :=
    Equiv.piCongrLeft_apply_apply (fun j ↦ (A j).Point L) e _ i
  obtain ⟨D, w, hw, hD⟩ := exists_hasLog_piFin_iff (Fintype.card I) A'
    (fun i ↦ C (e i)) x (fun i ↦ z (e i)) (fun i a ↦ he a i ▸ hz (e i) a)
  refine ⟨D, w, hw, fun s c ↦ (hD s c).trans ?_⟩
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := e.surjective i
    exact h j
  · intro h i
    exact h (e i)

end Product

end SectionConjecture.AV.OriginChart

namespace SectionConjecture.AV

local instance normedFieldTwist {b E Ω : Type} [Field b] [Field E] [NormedField Ω]
    [Algebra b E] [Algebra b Ω] (σ : E →ₐ[b] Ω) : NormedField (Twist σ Ω) :=
  inferInstanceAs (NormedField Ω)

section Conjugate

variable {b E Ω : Type} [Field b] [Field E] [NormedField Ω]
  [Algebra b E] [Algebra b Ω] (σ : E →ₐ[b] Ω) {F : AbVar E}

/-- The conjugate origin chart is the base change along the chosen embedding. -/
abbrev OriginChart.conj (O : OriginChart F) : OriginChart (F.conj σ) :=
  let : Algebra E Ω := σ.toRingHom.toAlgebra
  O.baseChange

/-- A logarithm of a point with scalar embedding `σ` gives the scalar-extended logarithm
in the conjugate chart. -/
theorem OriginChart.HasLog.conj {O : OriginChart F} {y : F.Point (Twist σ Ω)}
    {z : O.R → Twist σ Ω} (hz : O.HasLog y z) :
    let : Algebra E Ω := σ.toRingHom.toAlgebra
    let : IsScalarTower E Ω (Twist σ Ω) := .of_algebraMap_eq fun _ ↦ rfl
    (O.conj σ).HasLog ((conjTwistEquiv σ Ω F).symm y)
      (LinearMap.liftBaseChange Ω hz.linear) := by
  let : Algebra E Ω := σ.toRingHom.toAlgebra
  let : IsScalarTower E Ω (Twist σ Ω) := .of_algebraMap_eq fun _ ↦ rfl
  have hy : (conjTwistEquiv σ Ω F).symm y = toBaseChange (k := Ω) F y :=
    (baseChangePointEquiv F (Twist σ Ω)).symm_apply_eq.mpr
      (baseChangePointEquiv_toBaseChange (k := Ω) F y).symm
  change (O.conj σ).HasLog ((conjTwistEquiv σ Ω F).symm y) _
  rw [hy]
  exact hz.baseChange (k := Ω)

end Conjugate

namespace OriginChart

section ConjugateProduct

variable {b E Ω M : Type} [Field b] [Field E] [NormedField Ω] [Algebra b E] [Algebra b Ω]
  [FiniteDimensional b E] {F : AbVar E}

private theorem exists_hasLog_conjProd_aux (O : OriginChart F)
    (x : M → (F.conjProd b Ω).Point Ω) (y : M → F.Point E)
    (hσ : ∀ (a : M) (σ : E →ₐ[b] Ω), conjProdPointEquiv F Ω (x a) σ =
      (conjTwistEquiv σ Ω F).symm (F.map (Algebra.ofId E (Twist σ Ω)) (y a)))
    (z : ∀ σ : E →ₐ[b] Ω, M → O.R → Twist σ Ω)
    (hz : ∀ (σ : E →ₐ[b] Ω) a,
      O.HasLog (F.map (Algebra.ofId E (Twist σ Ω)) (y a)) (z σ a)) :
    ∃ (D : OriginChart (F.conjProd b Ω)) (w : M → D.R → Ω),
      (∀ a, D.HasLog (x a) (w a)) ∧ ∀ (s : Finset M) (c : M → Ω),
        (∀ r, ∑ a ∈ s, c a * w a r = 0) ↔
          ∀ (σ : E →ₐ[b] Ω) r, ∑ a ∈ s, c a * (show Ω from z σ a r) = 0 := by
  let A (σ : E →ₐ[b] Ω) := F.conj σ
  let C (σ : E →ₐ[b] Ω) := O.conj σ
  let w (σ : E →ₐ[b] Ω) (a : M) : (C σ).R → Ω :=
    let : Algebra E Ω := σ.toRingHom.toAlgebra
    let : IsScalarTower E Ω (Twist σ Ω) := .of_algebraMap_eq fun _ ↦ rfl
    LinearMap.liftBaseChange Ω (hz σ a).linear
  have hw (σ : E →ₐ[b] Ω) (a : M) :
      (C σ).HasLog (piPointEquiv A Ω (x a) σ) (w σ a) := by
    change (C σ).HasLog (conjProdPointEquiv F Ω (x a) σ) (w σ a)
    rw [hσ]
    exact HasLog.conj σ (hz σ a)
  obtain ⟨D, v, hv, hD⟩ := exists_hasLog_pi_iff A C x w hw
  refine ⟨D, v, hv, fun s c ↦ (hD s c).trans ?_⟩
  have he (σ : E →ₐ[b] Ω) :
      (∀ r, ∑ a ∈ s, c a * w σ a r = 0) ↔
        ∀ r, ∑ a ∈ s, c a * (show Ω from z σ a r) = 0 := by
    let : Algebra E Ω := σ.toRingHom.toAlgebra
    let : IsScalarTower E Ω (Twist σ Ω) := .of_algebraMap_eq fun _ ↦ rfl
    exact forall_sum_liftBaseChange_eq_zero_iff (κ := Ω) (fun a ↦ (hz σ a).linear) s c
  exact forall_congr' he

end ConjugateProduct

variable (p : ℕ) [Fact p.Prime] {E M : Type} [Field E] [NumberField E] {F : AbVar E}

/-- The logarithms on the product of the conjugates have precisely the simultaneous logarithm
relations over all embeddings of the number field. -/
theorem exists_hasLog_conjProd (O : OriginChart F)
    (u : ∀ σ : E →+* ℂ_[p], O.Logarithm (EmbCp p σ))
    (x : M → (F.conjProd ℚ ℂ_[p]).Point ℂ_[p]) (y : M → F.Point E)
    (hσ : ∀ (a : M) (σ : E →ₐ[ℚ] ℂ_[p]), conjProdPointEquiv F ℂ_[p] (x a) σ =
      (conjTwistEquiv σ ℂ_[p] F).symm (F.map (Algebra.ofId E (Twist σ ℂ_[p])) (y a))) :
    ∃ (D : OriginChart (F.conjProd ℚ ℂ_[p])) (w : M → D.R → ℂ_[p]),
      (∀ a, D.HasLog (x a) (w a)) ∧ ∀ (s : Finset M) (c : M → ℂ_[p]),
        (∀ r, ∑ a ∈ s, c a * w a r = 0) ↔
          ∀ (σ : E →+* ℂ_[p]) r, ∑ a ∈ s,
            c a * (show ℂ_[p] from logTuple u (y a) σ r) = 0 := by
  let z (σ : E →ₐ[ℚ] ℂ_[p]) (a : M) : O.R → Twist σ ℂ_[p] := logTuple u (y a) σ.toRingHom
  have hz (σ : E →ₐ[ℚ] ℂ_[p]) (a : M) :
      O.HasLog (F.map (Algebra.ofId E (Twist σ ℂ_[p])) (y a)) (z σ a) := (u σ.toRingHom).spec _
  obtain ⟨D, w, hw, hD⟩ := exists_hasLog_conjProd_aux O x y hσ z hz
  refine ⟨D, w, hw, fun s c ↦ (hD s c).trans ?_⟩
  constructor
  · intro h σ
    exact h σ.toRatAlgHom
  · intro h σ
    exact h σ.toRingHom

end OriginChart

end SectionConjecture.AV
