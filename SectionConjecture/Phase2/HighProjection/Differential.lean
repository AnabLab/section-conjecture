import OAI.AlgebraicGeometry.Albanese.Construction.ClosedPoints
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.AbelianVarieties.Product
import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.AbelianVarieties.Subvariety.Relative
import SectionConjecture.Standard.Projective

/-!
# The action of homomorphisms on the complex Lie algebra

§2 of *The Abelian Zilber–Pink Conjecture* (24 September 2026) lets homomorphisms of abelian
varieties act on complex Lie algebras (`lemma:real-calculus`). For a homomorphism on
`k`-points represented by a morphism we take the differential at the origin of `G(ℂ)`.
It is functorial and additive, and its rank is the dimension of the image.
-/

open SAV CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace SectionConjecture.Phase2

open AV

noncomputable section

variable {k : Type} [Field k] {A B D : AbVar k}

/-- A morphism is determined by the homomorphism of rational points that it represents. -/
theorem represented_unique [IsAlgClosed k] {φ ψ : A.sch ⟶ B.sch} {f : A.Point k →+ B.Point k}
    (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ)
    (hψ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ ψ) : φ = ψ := by
  have : IsReduced A.sch.left := inferInstanceAs (IsReduced A.toTC.toScheme)
  apply OAI.AlgebraicGeometry.Albanese.Construction.ClosedPoints.hom_ext_of_points
  intro p
  let q : spec k k ⟶ A.sch := Over.homMk p.left ((Over.w p).trans (spec_self k).symm)
  have h : q ≫ φ = q ≫ ψ := (hφ (Additive.ofMul q)).symm.trans (hψ (Additive.ofMul q))
  have h2 : p.left ≫ φ.left = p.left ≫ ψ.left := congrArg Over.Hom.left h
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.comp_left]
  exact h2

/-- The complex Lie algebra: the tangent space at the origin of `G(ℂ)`. -/
abbrev LieC [Algebra k ℂ] (G : AbVar k) := G.sch.hom.Tangent (schemePt (0 : G.Point ℂ))

variable [Algebra k ℂ]

/-- A morphism representing a homomorphism preserves the complex origin. -/
theorem pt_schemePt_zero {f : A.Point k →+ B.Point k} {φ : A.sch ⟶ B.sch}
    (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ) :
    φ.left.pt (schemePt (0 : A.Point ℂ)) = schemePt (0 : B.Point ℂ) := by
  have h : Additive.toMul (0 : B.Point k) = Additive.toMul (0 : A.Point k) ≫ φ := by
    simpa only [map_zero] using hφ 0
  let j := Algebra.ofId k ℂ
  have hA : (0 : A.Point ℂ) = A.map j 0 := (map_zero _).symm
  have hB : B.map j 0 = (0 : B.Point ℂ) := map_zero _
  rw [hA, ← hB]
  have e : (Additive.toMul (A.map j 0) ≫ φ : spec k ℂ ⟶ B.sch) = Additive.toMul (B.map j 0) := by
    change (specMap j ≫ Additive.toMul (0 : A.Point k)) ≫ φ =
      specMap j ≫ Additive.toMul (0 : B.Point k)
    rw [Category.assoc, ← h]
  exact congrArg (fun q : spec k ℂ ⟶ B.sch => schemePt (Additive.ofMul q : B.Point ℂ)) e

/-- The complex differential at the origin of a morphism that preserves the origin. -/
def lieMor (φ : A.sch ⟶ B.sch)
    (h : φ.left.pt (schemePt (0 : A.Point ℂ)) = schemePt (0 : B.Point ℂ)) :
    LieC A →ₗ[ℂ] LieC B :=
  φ.left.dPt (𝟙 _) (f := A.sch.hom) (g := B.sch.hom) (by rw [Over.w, Category.comp_id]) h

theorem lieMor_raw (φ : A.sch ⟶ B.sch)
    (h : φ.left.pt (schemePt (0 : A.Point ℂ)) = schemePt (0 : B.Point ℂ))
    (v : LieC A) (s : B.sch.left.Raw) :
    (lieMor φ h v).raw s = v.raw (φ.left.rawMap s) :=
  Scheme.Hom.dPt_raw ..

theorem lieMor_dualPt (φ : A.sch ⟶ B.sch)
    (h : φ.left.pt (schemePt (0 : A.Point ℂ)) = schemePt (0 : B.Point ℂ)) (v : LieC A) :
    (lieMor φ h v).dualPt = φ.left.pt v.dualPt :=
  Scheme.Hom.dPt_dualPt ..

/-- The complex differential at the origin of a represented homomorphism. -/
def lieMap {f : A.Point k →+ B.Point k} (hf : Represented f) : LieC A →ₗ[ℂ] LieC B :=
  lieMor hf.choose (pt_schemePt_zero hf.choose_spec)

section

variable [IsAlgClosed k]

theorem lieMap_eq {f : A.Point k →+ B.Point k} (hf : Represented f) {φ : A.sch ⟶ B.sch}
    (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ) :
    lieMap hf = lieMor φ (pt_schemePt_zero hφ) := by
  have h : hf.choose = φ := represented_unique hf.choose_spec hφ
  delta lieMap
  congr 1

theorem lieMap_raw {f : A.Point k →+ B.Point k} (hf : Represented f) {φ : A.sch ⟶ B.sch}
    (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ) (v : LieC A) (s : B.sch.left.Raw) :
    (lieMap hf v).raw s = v.raw (φ.left.rawMap s) := by
  rw [lieMap_eq hf hφ, lieMor_raw]

theorem lieMap_id (h : Represented (AddMonoidHom.id (A.Point k))) :
    lieMap h = LinearMap.id := by
  ext1 v
  apply Scheme.Hom.Tangent.ext_raw
  intro s
  rw [lieMap_raw h (φ := 𝟙 _) (fun _ => (Category.comp_id _).symm)]
  simp

theorem lieMap_comp {f : A.Point k →+ B.Point k} {g : B.Point k →+ D.Point k}
    (hf : Represented f) (hg : Represented g) (h : Represented (g.comp f)) :
    lieMap h = lieMap hg ∘ₗ lieMap hf := by
  ext1 v
  apply Scheme.Hom.Tangent.ext_raw
  intro s
  rw [LinearMap.comp_apply, lieMap_raw hg hg.choose_spec, lieMap_raw hf hf.choose_spec,
    lieMap_raw h (φ := hf.choose ≫ hg.choose) fun x => by
      rw [AddMonoidHom.comp_apply, hg.choose_spec, hf.choose_spec, Category.assoc]]
  simp

theorem lieMap_zero (h : Represented (0 : A.Point k →+ B.Point k)) : lieMap h = 0 := by
  ext1 v
  apply Scheme.Hom.Tangent.ext_raw
  intro s
  rw [lieMap_raw h (φ := 1) (fun x => (MonObj.comp_one (Additive.toMul x)).symm)]
  have e : (1 : A.sch ⟶ B.sch).left = A.sch.hom ≫ (η[B.sch] : 𝟙_ _ ⟶ B.sch).left := by
    rw [Hom.one_def, Over.comp_left]
    rfl
  rw [e]
  simp

/-- A tangent vector of a product is determined by its two components. -/
theorem lieMap_prod_ext {v w : LieC (A.prod B)}
    {p₁ : (A.prod B).Point k →+ A.Point k} {p₂ : (A.prod B).Point k →+ B.Point k}
    (h₁ : Represented p₁) (h₂ : Represented p₂)
    (e₁ : ∀ x, Additive.toMul (p₁ x) = Additive.toMul x ≫ fst A.sch B.sch)
    (e₂ : ∀ x, Additive.toMul (p₂ x) = Additive.toMul x ≫ snd A.sch B.sch)
    (hv : lieMap h₁ v = lieMap h₁ w) (hw : lieMap h₂ v = lieMap h₂ w) : v = w := by
  have key {C : AbVar k} {p : (A.prod B).Point k →+ C.Point k} (h : Represented p)
      {φ : (A.prod B).sch ⟶ C.sch} (hφ : ∀ x, Additive.toMul (p x) = Additive.toMul x ≫ φ)
      (e : lieMap h v = lieMap h w) : φ.left.pt v.dualPt = φ.left.pt w.dualPt := by
    have := congrArg Scheme.Hom.Tangent.dualPt e
    rwa [lieMap_eq h hφ, lieMor_dualPt, lieMor_dualPt] at this
  have k₁ := congrArg Scheme.pt.hom (key h₁ e₁ hv)
  have k₂ := congrArg Scheme.pt.hom (key h₂ e₂ hw)
  apply Scheme.Hom.Tangent.dualPt_injective
  apply Scheme.pt.ext
  have hb : v.dualPt.hom ≫ (A.prod B).sch.hom = w.dualPt.hom ≫ (A.prod B).sch.hom :=
    congrArg Scheme.pt.hom (v.pt_dualPt.trans w.pt_dualPt.symm)
  let a : Over.mk (w.dualPt.hom ≫ (A.prod B).sch.hom) ⟶ (A.prod B).sch :=
    Over.homMk v.dualPt.hom hb
  let b : Over.mk (w.dualPt.hom ≫ (A.prod B).sch.hom) ⟶ (A.prod B).sch :=
    Over.homMk w.dualPt.hom rfl
  have hab : a = b := by
    apply CartesianMonoidalCategory.hom_ext (X := A.sch) (Y := B.sch)
    · apply Over.OverMorphism.ext
      exact k₁
    · apply Over.OverMorphism.ext
      exact k₂
  exact congrArg Over.Hom.left hab

omit [Algebra k ℂ] [IsAlgClosed k] in
/-- The two projections of `B × B` on rational points, with pairs of homomorphisms. -/
theorem exists_projections (B : AbVar k) :
    ∃ p₁ p₂ : (B.prod B).Point k →+ B.Point k,
      (∀ x, Additive.toMul (p₁ x) = Additive.toMul x ≫ fst B.sch B.sch) ∧
      (∀ x, Additive.toMul (p₂ x) = Additive.toMul x ≫ snd B.sch B.sch) ∧
      ∀ {C : AbVar k} {a b : C.Point k →+ B.Point k}, Represented a → Represented b →
        ∃ c : C.Point k →+ (B.prod B).Point k, Represented c ∧ p₁.comp c = a ∧ p₂.comp c = b := by
  let e := prodEquiv B B k
  refine ⟨(AddMonoidHom.fst _ _).comp e.toAddMonoidHom,
    (AddMonoidHom.snd _ _).comp e.toAddMonoidHom, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro C a b ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨e.symm.toAddMonoidHom.comp (a.prod b), ⟨lift u v, fun x => ?_⟩, ?_, ?_⟩
  · change lift (Additive.toMul (a x)) (Additive.toMul (b x)) = _
    rw [hu, hv]
    exact (comp_lift _ _ _).symm
  · ext x
    exact congrArg Prod.fst (e.apply_symm_apply (a x, b x))
  · ext x
    exact congrArg Prod.snd (e.apply_symm_apply (a x, b x))

/-- The differential of a composite, given as an equation. -/
theorem lieMap_lieMap {f : A.Point k →+ B.Point k} {g : B.Point k →+ D.Point k}
    {h : A.Point k →+ D.Point k} (hf : Represented f) (hg : Represented g) (hh : Represented h)
    (e : g.comp f = h) (v : LieC A) : lieMap hg (lieMap hf v) = lieMap hh v := by
  subst e
  rw [lieMap_comp hf hg hh, LinearMap.comp_apply]

/-- Differentiation is additive: on `B × B` the sum of the two projections restricts to the
identity on each factor. -/
theorem lieMap_add {f g : A.Point k →+ B.Point k} (hf : Represented f) (hg : Represented g)
    (h : Represented (f + g)) : lieMap h = lieMap hf + lieMap hg := by
  obtain ⟨p₁, p₂, e₁, e₂, pair⟩ := exists_projections B
  have hp₁ : Represented p₁ := ⟨_, e₁⟩
  have hp₂ : Represented p₂ := ⟨_, e₂⟩
  have h1 : Represented (AddMonoidHom.id (B.Point k)) := Represented.id
  have h0 : Represented (0 : B.Point k →+ B.Point k) := Represented.zero
  obtain ⟨i₁, hi₁, h11, h21⟩ := pair h1 h0
  obtain ⟨i₂, hi₂, h12, h22⟩ := pair h0 h1
  obtain ⟨c, hc, hc1, hc2⟩ := pair hf hg
  have hs := hp₁.add hp₂
  have hsum (w : LieC (B.prod B)) : lieMap hs w = lieMap hp₁ w + lieMap hp₂ w := by
    have hw : w = lieMap hi₁ (lieMap hp₁ w) + lieMap hi₂ (lieMap hp₂ w) := by
      refine lieMap_prod_ext hp₁ hp₂ e₁ e₂ ?_ ?_
      · rw [map_add, lieMap_lieMap hi₁ hp₁ h1 h11, lieMap_lieMap hi₂ hp₁ h0 h12,
          lieMap_id, lieMap_zero, LinearMap.id_apply, LinearMap.zero_apply, add_zero]
      · rw [map_add, lieMap_lieMap hi₁ hp₂ h0 h21, lieMap_lieMap hi₂ hp₂ h1 h22,
          lieMap_id, lieMap_zero, LinearMap.id_apply, LinearMap.zero_apply, zero_add]
    have k₁ : (p₁ + p₂).comp i₁ = AddMonoidHom.id _ := by
      rw [AddMonoidHom.add_comp, h11, h21, add_zero]
    have k₂ : (p₁ + p₂).comp i₂ = AddMonoidHom.id _ := by
      rw [AddMonoidHom.add_comp, h12, h22, zero_add]
    have h2 := congrArg (lieMap hs) hw
    rwa [map_add, lieMap_lieMap hi₁ hs h1 k₁, lieMap_lieMap hi₂ hs h1 k₂, lieMap_id,
      LinearMap.id_apply, LinearMap.id_apply] at h2
  have k : (p₁ + p₂).comp c = f + g := by rw [AddMonoidHom.add_comp, hc1, hc2]
  ext1 v
  rw [← lieMap_lieMap hc hs h k, hsum, lieMap_lieMap hc hp₁ hf hc1,
    lieMap_lieMap hc hp₂ hg hc2, LinearMap.add_apply]

omit [IsAlgClosed k] in
/-- The dimension of the Lie algebra is the dimension of the abelian variety. -/
theorem finrank_lieC (A : AbVar k) : (Module.finrank ℂ (LieC A) : WithBot ℕ∞) = A.dim := by
  have : Smooth A.sch.hom := Standard.AbVar.smooth A
  have : IrreducibleSpace A.sch.left := inferInstanceAs (IrreducibleSpace A.toTC.toScheme)
  have hs := A.sch.hom.smoothAt (schemePt (0 : A.Point ℂ)).support
  rw [hs.finrank_tangent, hs.rdim_eq_of_irreducible]
  rfl

instance : FiniteDimensional ℂ (LieC A) :=
  Scheme.Hom.finite_tangent A.sch.hom _

end

end

end SectionConjecture.Phase2
