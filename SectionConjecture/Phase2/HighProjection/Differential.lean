import OAI.AlgebraicGeometry.Albanese.Construction.ClosedPoints
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.AbelianVarieties.Product
import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.AbelianVarieties.Subvariety.Relative
import SectionConjecture.Standard.Projective
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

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

/-- The differential of a morphism acts on raw functions by pullback. -/
theorem lieMor_raw (φ : A.sch ⟶ B.sch)
    (h : φ.left.pt (schemePt (0 : A.Point ℂ)) = schemePt (0 : B.Point ℂ))
    (v : LieC A) (s : B.sch.left.Raw) :
    (lieMor φ h v).raw s = v.raw (φ.left.rawMap s) :=
  Scheme.Hom.dPt_raw ..

/-- The dual-number point of a differential is the image of the dual-number point. -/
theorem lieMor_dualPt (φ : A.sch ⟶ B.sch)
    (h : φ.left.pt (schemePt (0 : A.Point ℂ)) = schemePt (0 : B.Point ℂ)) (v : LieC A) :
    (lieMor φ h v).dualPt = φ.left.pt v.dualPt :=
  Scheme.Hom.dPt_dualPt ..

/-- The complex differential at the origin of a represented homomorphism. -/
def lieMap {f : A.Point k →+ B.Point k} (hf : Represented f) : LieC A →ₗ[ℂ] LieC B :=
  lieMor hf.choose (pt_schemePt_zero hf.choose_spec)

section

variable [IsAlgClosed k]

/-- The differential can be computed using any morphism representing the homomorphism. -/
theorem lieMap_eq {f : A.Point k →+ B.Point k} (hf : Represented f) {φ : A.sch ⟶ B.sch}
    (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ) :
    lieMap hf = lieMor φ (pt_schemePt_zero hφ) := by
  have h : hf.choose = φ := represented_unique hf.choose_spec hφ
  delta lieMap
  congr 1

/-- The differential of a represented homomorphism acts on raw functions by pullback. -/
theorem lieMap_raw {f : A.Point k →+ B.Point k} (hf : Represented f) {φ : A.sch ⟶ B.sch}
    (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ) (v : LieC A) (s : B.sch.left.Raw) :
    (lieMap hf v).raw s = v.raw (φ.left.rawMap s) := by
  rw [lieMap_eq hf hφ, lieMor_raw]

/-- The differential of the identity homomorphism is the identity linear map. -/
theorem lieMap_id (h : Represented (AddMonoidHom.id (A.Point k))) :
    lieMap h = LinearMap.id := by
  ext1 v
  apply Scheme.Hom.Tangent.ext_raw
  intro s
  rw [lieMap_raw h (φ := 𝟙 _) (fun _ => (Category.comp_id _).symm)]
  simp

/-- The differential of a composite is the composite of the differentials. -/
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

/-- The differential of the zero homomorphism is zero. -/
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

/-- The differential of a composite applies the two differentials successively. -/
theorem lieMap_comp_apply {f : A.Point k →+ B.Point k} {g : B.Point k →+ D.Point k}
    (hf : Represented f) (hg : Represented g) (h : Represented (g.comp f)) (v : LieC A) :
    lieMap h v = lieMap hg (lieMap hf v) :=
  (lieMap_lieMap hf hg h rfl v).symm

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

/-- The differential of a sum acts as the sum of the differentials. -/
theorem lieMap_add_apply {f g : A.Point k →+ B.Point k} (hf : Represented f) (hg : Represented g)
    (h : Represented (f + g)) (v : LieC A) : lieMap h v = lieMap hf v + lieMap hg v := by
  rw [lieMap_add hf hg h, LinearMap.add_apply]

/-- The differential of a natural multiple is that multiple of the differential. -/
theorem lieMap_nsmul {f : A.Point k →+ B.Point k} (hf : Represented f) (n : ℕ)
    (h : Represented (n • f)) : lieMap h = (n : ℂ) • lieMap hf := by
  induction n with
  | zero =>
    have h' : Represented (0 : A.Point k →+ B.Point k) := Represented.zero
    have e : lieMap h = lieMap h' := by congr 1
    rw [e, lieMap_zero, Nat.cast_zero, zero_smul]
  | succ n ih =>
    have h' : Represented (n • f + f) := (hf.nsmul n).add hf
    have e : lieMap h = lieMap h' := by congr 1
    rw [e, lieMap_add (hf.nsmul n) hf, ih, Nat.cast_succ, add_smul, one_smul]

omit [Algebra k ℂ] in
/-- Abelian subvarieties with the same rational points agree. -/
theorem carrier_eq_of_points {G : AbVar k} {H H' : Subvariety G}
    (h : ∀ p, p ∈ H.points ↔ p ∈ H'.points) : H.carrier = H'.carrier :=
  (closed_subset_of_points H.closed H'.closed fun x hx => (h x).mp hx).antisymm
    (closed_subset_of_points H'.closed H.closed fun x hx => (h x).mpr hx)

/-- **The rank of the differential is the dimension of the image.** The hypothesis is Poincaré
reducibility: every endomorphism has a generalized inverse up to a positive integer. -/
theorem finrank_range_lieMap {G : AbVar k}
    (hreg : ∀ f : G.Point k →+ G.Point k, Represented f → ∃ g : G.Point k →+ G.Point k,
      Represented g ∧ ∃ N : ℕ, 0 < N ∧ ∀ x, f (g (f x)) = N • f x)
    {f : G.Point k →+ G.Point k} (hf : Represented f) {H : Subvariety G}
    (hH : ∀ p, p ∈ H.points ↔ ∃ t, f t = p) :
    (Module.finrank ℂ (LinearMap.range (lieMap hf)) : WithBot ℕ∞) = H.dim := by
  obtain ⟨φ, hφ⟩ := id hf
  obtain ⟨H', hH'⟩ := image_subgroup φ hφ
  obtain ⟨q, hq, hqs, hqf⟩ := lift_to_image hφ H' hH'
  have hdim : H.dim = H'.dim := by
    unfold Subvariety.dim
    rw [carrier_eq_of_points (H := H) (H' := H') fun p => by
      rw [hH, Subvariety.mem_points H', hH', image_membership hφ]]
  obtain ⟨g, hg, N, hN, hgN⟩ := hreg f hf
  have hE : Represented (H'.embed (K := k)) := ⟨H'.varietyInclusion, fun _ => rfl⟩
  -- `q ∘ g` is a left inverse of the inclusion up to `N`.
  have hqg : (q.comp g).comp H'.embed = N • AddMonoidHom.id (H'.variety.Point k) := by
    ext z
    obtain ⟨x, rfl⟩ := hqs z
    apply H'.embed_injective (K := k)
    change H'.embed (q (g (H'.embed (q x)))) = H'.embed (N • q x)
    rw [hqf, hqf, hgN, map_nsmul, hqf]
  have hI : Represented (AddMonoidHom.id (H'.variety.Point k)) := Represented.id
  have hNI := hI.nsmul N
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hv (v : LieC H'.variety) : lieMap hNI v = (N : ℂ) • v := by
    rw [lieMap_nsmul hI, lieMap_id, LinearMap.smul_apply, LinearMap.id_apply]
  have hinj : Function.Injective (lieMap hE) := by
    refine (injective_iff_map_eq_zero _).mpr fun v h0 => ?_
    have := lieMap_lieMap hE (hq.comp hg) hNI hqg v
    rw [h0, map_zero, hv] at this
    exact (smul_eq_zero.mp this.symm).resolve_left hN0
  have hsurj : Function.Surjective (lieMap hq) := fun v => by
    refine ⟨lieMap (hg.comp hE) ((N : ℂ)⁻¹ • v), ?_⟩
    rw [lieMap_lieMap (hg.comp hE) hq hNI hqg, hv, smul_inv_smul₀ hN0]
  have hcomp : lieMap hf = lieMap hE ∘ₗ lieMap hq := by
    ext1 v
    rw [LinearMap.comp_apply, lieMap_lieMap hq hE hf (AddMonoidHom.ext hqf)]
  rw [hcomp, LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top,
    LinearMap.finrank_range_of_inj hinj, finrank_lieC, Subvariety.variety_dim, hdim]

/-- The Lie action is faithful (§2, `lemma:real-calculus`). -/
theorem eq_zero_of_lieMap_eq_zero {G : AbVar k}
    (hreg : ∀ f : G.Point k →+ G.Point k, Represented f → ∃ g : G.Point k →+ G.Point k,
      Represented g ∧ ∃ N : ℕ, 0 < N ∧ ∀ x, f (g (f x)) = N • f x)
    {f : G.Point k →+ G.Point k} (hf : Represented f) (h0 : lieMap hf = 0) : f = 0 := by
  obtain ⟨φ, hφ⟩ := id hf
  obtain ⟨H, hH⟩ := image_subgroup φ hφ
  have hp (p) : p ∈ H.points ↔ ∃ t, f t = p := by
    rw [Subvariety.mem_points H, hH, image_membership hφ]
  have hdim := finrank_range_lieMap hreg hf hp
  rw [h0, LinearMap.range_zero, finrank_bot] at hdim
  have hirr : IrreducibleSpace H.variety.sch.left :=
    inferInstanceAs (IrreducibleSpace H.variety.toTC.toScheme)
  have hgen (z : H.variety.Point k) : image z = genericPoint H.variety.sch.left := by
    have hco : Order.coheight (image z) = 0 := by
      apply le_antisymm _ bot_le
      have h1 := TauCeti.coheight_le_topologicalKrullDim (image z)
      have h2 : topologicalKrullDim H.variety.sch.left = ((0 : ℕ) : WithBot ℕ∞) :=
        H.variety_dim.trans hdim.symm
      exact_mod_cast h1.trans h2.le
    have hs : genericPoint H.variety.sch.left ⤳ image z := genericPoint_specializes _
    exact (Specializes.antisymm ((Order.coheight_eq_zero.mp hco) hs) hs).eq
  ext x
  obtain ⟨z, hz⟩ := (H.range_embed (f x)).mpr ((hp _).mpr ⟨x, rfl⟩)
  rw [← hz, image_injective ((hgen z).trans (hgen 0).symm), map_zero]
  rfl

end

end

end SectionConjecture.Phase2
