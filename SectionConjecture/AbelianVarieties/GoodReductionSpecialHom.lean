import SectionConjecture.AbelianVarieties.GoodReductionHom
import SectionConjecture.AbelianVarieties.SpecialMultiplication
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup

/-!
# Homomorphisms on the special fibre of good models

For good models over a discrete valuation ring, the extensions of homomorphisms
(`GoodModel.existsUnique_isExtension`) respect identities, composition and the group law on
homomorphisms. A homomorphism of group schemes over `O` acts on the points of the models over
any `O`-algebra (`GoodModel.pointHom`), hence on the Tate modules of the geometric special
fibres, which are free of finite rank over `ℤ_p` (`GoodModel.free_specialGeometricTate`,
`GoodModel.finite_specialGeometricTate`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture

variable {k : Type} [Field k] {O : ValuationSubring k}

/-! ### Extensions of homomorphisms -/

section Extension

variable {A B C : AbelianVariety k} {𝒜 : (ofTC A).GoodModel O} {ℬ : (ofTC B).GoodModel O}
  {𝒞 : (ofTC C).GoodModel O}

/-- The identity of a good model extends the identity. -/
theorem _root_.SAV.AbVar.GoodModel.isExtension_id (𝒜 : (ofTC A).GoodModel O) :
    𝒜.IsExtension 𝒜 (𝟙 A) (𝟙 𝒜.sch) := by
  refine ⟨inferInstance, ?_⟩
  rw [CategoryTheory.Functor.map_id, Category.id_comp, ofTCHom,
    AbelianVariety.Hom.toOverHom_id]
  exact (Category.comp_id _).symm

/-- Extensions compose. -/
theorem _root_.SAV.AbVar.GoodModel.IsExtension.comp {f : A ⟶ B} {g : B ⟶ C}
    {F : 𝒜.sch ⟶ ℬ.sch} {G : ℬ.sch ⟶ 𝒞.sch} (hF : 𝒜.IsExtension ℬ f F)
    (hG : ℬ.IsExtension 𝒞 g G) : 𝒜.IsExtension 𝒞 (f ≫ g) (F ≫ G) := by
  have := hF.1
  have := hG.1
  refine ⟨inferInstance, ?_⟩
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hG.2, ← Category.assoc, hF.2,
    Category.assoc, ofTCHom, ofTCHom, ofTCHom, AbelianVariety.Hom.toOverHom_comp]
  rfl

/-- The trivial homomorphism of good models extends the trivial homomorphism. -/
theorem _root_.SAV.AbVar.GoodModel.isExtension_one (𝒜 : (ofTC A).GoodModel O)
    (ℬ : (ofTC B).GoodModel O) : 𝒜.IsExtension ℬ 1 1 := by
  refine ⟨?_, ?_⟩
  · rw [Hom.one_def]
    infer_instance
  · rw [Functor.map_one, MonObj.one_comp, ofTCHom, AbelianVariety.Hom.toOverHom_one]
    exact (MonObj.comp_one _).symm

/-- The pointwise product of extensions extends the product of homomorphisms. -/
theorem _root_.SAV.AbVar.GoodModel.IsExtension.mul {f g : A ⟶ B} {F G : 𝒜.sch ⟶ ℬ.sch}
    (hF : 𝒜.IsExtension ℬ f F) (hG : 𝒜.IsExtension ℬ g G) :
    𝒜.IsExtension ℬ (f * g) (F * G) := by
  have := hF.1
  have := hG.1
  refine ⟨?_, ?_⟩
  · rw [Hom.mul_def]
    infer_instance
  · rw [Functor.map_mul, MonObj.mul_comp, hF.2, hG.2, ofTCHom, ofTCHom, ofTCHom,
      AbelianVariety.Hom.toOverHom_mul]
    exact (MonObj.comp_mul _ _ _).symm

/-- Powers of extensions extend powers. -/
theorem _root_.SAV.AbVar.GoodModel.IsExtension.pow {f : A ⟶ B} {F : 𝒜.sch ⟶ ℬ.sch}
    (hF : 𝒜.IsExtension ℬ f F) (n : ℕ) : 𝒜.IsExtension ℬ (f ^ n) (F ^ n) := by
  induction n with
  | zero => simpa using SAV.AbVar.GoodModel.isExtension_one 𝒜 ℬ
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hF

/-- Finite products of extensions extend finite products. -/
theorem _root_.SAV.AbVar.GoodModel.IsExtension.prod {J : Type*} (s : Finset J)
    {f : J → (A ⟶ B)} {F : J → (𝒜.sch ⟶ ℬ.sch)} (h : ∀ i, 𝒜.IsExtension ℬ (f i) (F i)) :
    𝒜.IsExtension ℬ (∏ i ∈ s, f i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SAV.AbVar.GoodModel.isExtension_one 𝒜 ℬ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a).mul ih

/-- Over a discrete valuation ring a homomorphism has at most one extension. -/
theorem _root_.SAV.AbVar.GoodModel.IsExtension.unique [IsDiscreteValuationRing O]
    {f : A ⟶ B} {F G : 𝒜.sch ⟶ ℬ.sch} (hF : 𝒜.IsExtension ℬ f F)
    (hG : 𝒜.IsExtension ℬ f G) : F = G :=
  (𝒜.existsUnique_isExtension ℬ f).unique hF hG

end Extension

/-! ### Points -/

section Points

variable {X Y : SAV.AbVar k} (𝒳 : X.GoodModel O) (𝒴 : Y.GoodModel O)

/-- A homomorphism `F : 𝒳 → 𝒴` of group schemes over `O` on points over an `O`-algebra. -/
def _root_.SAV.AbVar.GoodModel.pointHom {S : Type} [CommRing S] (g : O →+* S)
    (F : 𝒳.sch ⟶ 𝒴.sch) [IsMonHom F] : 𝒳.PointOf g →+ 𝒴.PointOf g where
  toFun x := Additive.ofMul (Additive.toMul x ≫ F)
  map_zero' := MonObj.one_comp F
  map_add' x y := MonObj.mul_comp (Additive.toMul x) (Additive.toMul y) F

/-- `pointHom F` is composition with `F`. -/
theorem _root_.SAV.AbVar.GoodModel.toMul_pointHom {S : Type} [CommRing S] (g : O →+* S)
    (F : 𝒳.sch ⟶ 𝒴.sch) [IsMonHom F] (x : 𝒳.PointOf g) :
    Additive.toMul (𝒳.pointHom 𝒴 g F x) = Additive.toMul x ≫ F :=
  rfl

/-- The Tate module of the geometric special fibre is free over `ℤ_p`. -/
theorem _root_.SAV.AbVar.GoodModel.free_specialGeometricTate (p : ℕ) [Fact p.Prime] :
    Module.Free ℤ_[p] (TateModule p (𝒳.PointOf (specialGeometric O))) := by
  obtain ⟨r, hr⟩ := AV.card_pow_torsion_geometric 𝒳.sch
    (Spec.map (CommRingCat.ofHom (specialGeometric O))) p
  exact TateModule.free_of_natCard (r := r) fun n =>
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff)).trans
      (hr n)

/-- The Tate module of the geometric special fibre is finitely generated over `ℤ_p`. -/
theorem _root_.SAV.AbVar.GoodModel.finite_specialGeometricTate (p : ℕ) [Fact p.Prime] :
    Module.Finite ℤ_[p] (TateModule p (𝒳.PointOf (specialGeometric O))) := by
  obtain ⟨r, hr⟩ := AV.card_pow_torsion_geometric 𝒳.sch
    (Spec.map (CommRingCat.ofHom (specialGeometric O))) p
  exact TateModule.finite_of_natCard (r := r) fun n =>
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff)).trans
      (hr n)

end Points

/-! ### Tate modules -/

section Tate

variable (p : ℕ) {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- `TateModule.map` as an additive map of homomorphism groups. -/
def tateMapHom : (G →+ H) →+ (TateModule p G →+ TateModule p H) where
  toFun f := TateModule.map f
  map_zero' := by
    ext x n
    rfl
  map_add' f g := by
    ext x n
    rfl

/-- `tateMapHom p f` is `TateModule.map f`. -/
theorem tateMapHom_apply (f : G →+ H) : tateMapHom p f = TateModule.map f :=
  rfl

end Tate

/-! ### Linear algebra -/

/-- Over a domain of characteristic zero, let `t_i : V → X_i`, `s_i : X_i → V`,
`r_i : X_i → Y_i` and `u_i : Y_i → X_i` be linear maps with `Σ_i s_i t_i = N`, `r_i t_i = 0`
and `r_i u_i = M_i` (`N, M_i > 0`), where `V` is torsion-free and `X_i`, `Y_i` are free of the
same finite rank. Then `V = 0`. -/
theorem subsingleton_of_sum_comp_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [IsNoetherianRing R] {J : Type*} [Fintype J] {V : Type*} {X Y : J → Type*}
    [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V]
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] [∀ i, Module.Free R (X i)]
    [∀ i, Module.Finite R (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
    [∀ i, Module.Free R (Y i)] [∀ i, Module.Finite R (Y i)]
    (t : ∀ i, V →ₗ[R] X i) (s : ∀ i, X i →ₗ[R] V) (r : ∀ i, X i →ₗ[R] Y i)
    (u : ∀ i, Y i →ₗ[R] X i) {N : ℕ} (hN : 0 < N) (h : ∀ v, ∑ i, s i (t i v) = N • v)
    (htr : ∀ i v, r i (t i v) = 0) {M : J → ℕ} (hM : ∀ i, 0 < M i)
    (hur : ∀ i y, r i (u i y) = M i • y)
    (hrank : ∀ i, Module.finrank R (X i) = Module.finrank R (Y i)) : Subsingleton V := by
  have hinj (i : J) : Function.Injective (r i) := by
    have hru : Function.Injective (r i ∘ₗ u i) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      rw [LinearMap.comp_apply, hur, ← Nat.cast_smul_eq_nsmul R] at hy
      exact (smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr (hM i).ne')).mp hy
    have hle : Module.finrank R (⊤ : Submodule R (X i)) ≤
        Module.finrank R ((⊤ : Submodule R (X i)).map (r i)) := by
      rw [finrank_top, Submodule.map_top, hrank, ← LinearMap.finrank_range_of_inj hru]
      exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have hd := Submodule.disjoint_ker_of_finrank_le (r i) hle
    rw [top_disjoint] at hd
    exact LinearMap.ker_eq_bot.mp hd
  have ht (i : J) (v : V) : t i v = 0 :=
    hinj i (by rw [htr, map_zero])
  refine ⟨fun a b => ?_⟩
  have hv (v : V) : v = 0 := by
    have := h v
    simp only [ht, map_zero, Finset.sum_const_zero] at this
    rw [← Nat.cast_smul_eq_nsmul R] at this
    exact ((smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr hN.ne')).mp this.symm)
  rw [hv a, hv b]

end SectionConjecture
