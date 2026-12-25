import SectionConjecture.AbelianVarieties.GoodReductionSpecialHom
import SectionConjecture.AbelianVarieties.FlatTorsion
import SectionConjecture.Foundations.IntSubringDVR
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Splittings of the geometric special fibre of a good model (#1549)

Tools for piece 2 of `SplitLocal.exists_split_factors`, `SplitPieces.exists_special_splitting`
(draft §4, `splitlocal.tex` l.136–156 and l.179–181): the geometric special fibre of the Jacobian
of a row cover `D_{χ,n}` splits as `J_central × Π_i Y_i`, and the homomorphisms `s_χ` kill the
central factor.

* `GoodModel.specialFibre`: the geometric special fibre `𝒜 ×_O κ̄` of a good model, a commutative
  group scheme over `κ̄`. Its points over a `κ̄`-algebra `R` are the points of `𝒜` over `R`
  (`GoodModel.specialPointEquiv`), naturally in `R` (`specialPointEquiv_symm_pointMap`) and in
  `𝒜` (`specialPointEquiv_symm_pointHom`).
* `GoodModel.exists_pointSplitting`: homomorphisms `φ_i : 𝒜₀ → Y_i`, `ψ_i : Y_i → 𝒜₀` and an
  endomorphism `ε` of `𝒜₀` with `Σ_i ψ_i φ_i + ε = 1` give, on the points over every
  `κ̄`-algebra, `x = ι_Z (π_Z x) + π_C x`; `π_Z` preserves the kernels of changes of scalars,
  and `G : 𝒜 → ℬ` kills `π_C` when `G₀ ε = 0`.
* `GoodModel.epi_pow_specialFibre`: multiplication by `m > 0` is an epimorphism of `𝒜₀`, so
  `GoodModel.comp_map_eq_one_of_pow_comp`: if `G` and `Ν` extend `s` and `ν` with `s ν = 0`, and
  `Ν₀ ε = ε [m]`, then `G₀ ε = 0`.
* `CpExt.isDiscreteValuationRing_intSubring_of_finiteDimensional`: `O_E` is a discrete valuation
  ring for every `E ⊆ ℂ_p` finite over a finite extension of `ℚ_p`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom
open OAI.AlgebraicGeometry.AbelianScheme.IsogenyQuotient.Multiplication.Construction
  (multiplication_finite_flat multiplication_surjective)

namespace SectionConjecture

namespace CpExt

/-- **`O_E` is a discrete valuation ring** for `E ⊆ ℂ_p` finite over a finite extension `k` of
`ℚ_p`: `isDiscreteValuationRing_intSubring` over `ℚ_p`, whose nonzero absolute values are integral
powers of `p`. -/
theorem isDiscreteValuationRing_intSubring_of_finiteDimensional (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
    [IsScalarTower ℚ_[p] k ℂ_[p]] (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] :
    IsDiscreteValuationRing (intSubring p E) := by
  have hp : ∀ x : ℚ_[p], x ≠ 0 → ∃ m : ℤ, ‖algebraMap ℚ_[p] ℂ_[p] x‖ = (p : ℝ) ^ m := by
    intro x hx
    refine ⟨-x.valuation, ?_⟩
    rw [← Padic.norm_eq_zpow_neg_valuation hx]
    exact PadicComplex.norm_extends' p x
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : FiniteDimensional ℚ_[p] (E.restrictScalars ℚ_[p]) := this
  exact isDiscreteValuationRing_intSubring hp (E.restrictScalars ℚ_[p])

end CpExt

variable {k : Type} [Field k] {O : ValuationSubring k}

/-- The geometric point `Spec κ̄ → Spec O` of the special fibre. -/
abbrev specialPoint (O : ValuationSubring k) :
    Spec (.of (AlgebraicClosure (IsLocalRing.ResidueField O))) ⟶ Spec (.of O) :=
  Spec.map (CommRingCat.ofHom (specialGeometric O))

/-! ### The geometric special fibre and its points -/

section SpecialFibre

variable {A : SAV.AbVar k} (𝒜 : A.GoodModel O)

/-- **The geometric special fibre** `𝒜₀ = 𝒜 ×_O κ̄` of a good model, a commutative group scheme
over `κ̄` (with the group structure of a pullback). -/
abbrev _root_.SAV.AbVar.GoodModel.specialFibre :
    Over (Spec (.of (AlgebraicClosure (IsLocalRing.ResidueField O)))) :=
  (Over.pullback (specialPoint O)).obj 𝒜.sch

/-- `Spec R → Spec κ̄ → Spec O` is `Spec R → Spec O`, for `f : κ̄ →+* R`. -/
def specialSpecOverIso {R : Type} [CommRing R]
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R) :
    (Over.map (specialPoint O)).obj (specOver f) ≅ specOver (f.comp (specialGeometric O)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [Category.id_comp, ← Spec.map_comp]
    rfl)

/-- The adjunction `Over.map ⊣ Over.pullback` along `Spec κ̄ → Spec O`. -/
abbrev specialAdj (O : ValuationSubring k) := Over.mapPullbackAdj (specialPoint O)

/-- **Points of the geometric special fibre.** For a `κ̄`-algebra `R`, the `R`-points of
`𝒜 ×_O κ̄` are the `R`-points of `𝒜`, as groups. -/
def _root_.SAV.AbVar.GoodModel.specialPointEquiv {R : Type} [CommRing R]
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R) :
    Additive (specOver f ⟶ 𝒜.specialFibre) ≃+ 𝒜.PointOf (f.comp (specialGeometric O)) :=
  show Additive (specOver f ⟶ 𝒜.specialFibre) ≃+
    Additive (specOver (f.comp (specialGeometric O)) ⟶ 𝒜.sch) from
  { toFun := fun x => Additive.ofMul ((specialSpecOverIso f).inv ≫
      ((specialAdj O).homEquiv _ _).symm (Additive.toMul x))
    invFun := fun y => Additive.ofMul
      ((specialAdj O).homEquiv _ _ ((specialSpecOverIso f).hom ≫ Additive.toMul y))
    left_inv := fun x => by
      simp
    right_inv := fun y => by
      simp
    map_add' := fun x y => by
      rw [toMul_add, adjunction_homEquiv_symm_mul, MonObj.comp_mul, ofMul_mul] }

/-- The point of the special fibre attached to a point of the model, through the adjunction. -/
theorem _root_.SAV.AbVar.GoodModel.toMul_specialPointEquiv_symm {R : Type} [CommRing R]
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R)
    (x : 𝒜.PointOf (f.comp (specialGeometric O))) :
    Additive.toMul ((𝒜.specialPointEquiv f).symm x) =
      (specialAdj O).homEquiv _ _ ((specialSpecOverIso f).hom ≫ Additive.toMul x) :=
  rfl

/-- **Changes of scalars on the special fibre**: `specialPointEquiv` is natural in the
`κ̄`-algebra. -/
theorem _root_.SAV.AbVar.GoodModel.specialPointEquiv_symm_pointMap {R R' : Type} [CommRing R]
    [CommRing R'] {f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R}
    {f' : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R'} (g : R →+* R')
    (h : g.comp f = f') (h' : g.comp (f.comp (specialGeometric O)) = f'.comp (specialGeometric O))
    (x : 𝒜.PointOf (f.comp (specialGeometric O))) :
    (𝒜.specialPointEquiv f').symm (𝒜.pointMap g h' x) =
      Additive.ofMul (specOverMap g h ≫ Additive.toMul ((𝒜.specialPointEquiv f).symm x)) := by
  apply Additive.toMul.injective
  rw [toMul_ofMul, SAV.AbVar.GoodModel.toMul_specialPointEquiv_symm,
    SAV.AbVar.GoodModel.toMul_specialPointEquiv_symm, ← Adjunction.homEquiv_naturality_left]
  congr 1

/-- **Homomorphisms on the special fibre**: `specialPointEquiv` is natural in the good model; a
homomorphism `G : 𝒜 → ℬ` acts on the points of the special fibres through `G₀ = G ×_O κ̄`. -/
theorem _root_.SAV.AbVar.GoodModel.specialPointEquiv_symm_pointHom {B : SAV.AbVar k}
    (ℬ : B.GoodModel O) {R : Type} [CommRing R]
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R) (G : 𝒜.sch ⟶ ℬ.sch) [IsMonHom G]
    (x : 𝒜.PointOf (f.comp (specialGeometric O))) :
    (ℬ.specialPointEquiv f).symm (𝒜.pointHom ℬ _ G x) =
      Additive.ofMul (Additive.toMul ((𝒜.specialPointEquiv f).symm x) ≫
        (Over.pullback (specialPoint O)).map G) := by
  apply Additive.toMul.injective
  rw [toMul_ofMul, SAV.AbVar.GoodModel.toMul_specialPointEquiv_symm,
    SAV.AbVar.GoodModel.toMul_specialPointEquiv_symm, ← Adjunction.homEquiv_naturality_right,
    SAV.AbVar.GoodModel.toMul_pointHom, Category.assoc]

/-- **Multiplication by `m > 0` is an epimorphism** of the geometric special fibre: it is finite,
flat and surjective (`AV.torsionScheme_finite_flat`, `multiplication_surjective`), hence an
effective epimorphism of schemes. -/
theorem _root_.SAV.AbVar.GoodModel.epi_pow_specialFibre {m : ℕ} (hm : 0 < m) :
    Epi ((𝟙 𝒜.specialFibre) ^ m) := by
  have : Smooth 𝒜.specialFibre.hom :=
    inferInstanceAs (Smooth (pullback.snd 𝒜.sch.hom (specialPoint O)))
  have : IsProper 𝒜.specialFibre.hom :=
    inferInstanceAs (IsProper (pullback.snd 𝒜.sch.hom (specialPoint O)))
  have : GeometricallyConnected 𝒜.specialFibre.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd 𝒜.sch.hom (specialPoint O)))
  have hfin := (AV.torsionScheme_finite_flat 𝒜.specialFibre m hm).1
  obtain ⟨_, _, _⟩ := multiplication_finite_flat 𝒜.specialFibre m hfin
  have := multiplication_surjective 𝒜.specialFibre m hfin
  exact Over.epi_of_epi_left _

end SpecialFibre

/-! ### Splittings of the special fibre -/

section Splitting

variable {A : SAV.AbVar k} (𝒜 : A.GoodModel O)

/-- Composition distributes over finite products in a commutative monoid object. -/
private theorem comp_finsetProd_monObj {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X Y M : C} [MonObj M] [IsCommMonObj M] {I : Type*} (s : Finset I)
    (u : Y ⟶ X) (v : I → (X ⟶ M)) : u ≫ ∏ i ∈ s, v i = ∏ i ∈ s, (u ≫ v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MonObj.comp_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.comp_mul, ih]

/-- **Points of a split special fibre** (splitlocal.tex l.146–156). Let `φ_i : 𝒜₀ → Z_i` and
`ψ_i : Z_i → 𝒜₀` be homomorphisms and `ε` an endomorphism of the geometric special fibre `𝒜₀`
with `Σ_i ψ_i φ_i + ε = 1`. Then on the points over every `κ̄`-algebra `R` there are additive maps
with `x = ι_Z (π_Z x) + π_C x`, where `π_Z x = (φ_i x)_i` and `ι_Z (y_i) = Σ_i ψ_i y_i`, so that:
* `π_Z` preserves the kernels of changes of scalars, as `φ_i` is a morphism of schemes;
* `π_C x = ε x` is killed by every homomorphism `G : 𝒜 → ℬ` with `G₀ ε = 0`. -/
theorem _root_.SAV.AbVar.GoodModel.exists_pointSplitting {r : ℕ}
    {Z : Fin r → SAV.AbVar (AlgebraicClosure (IsLocalRing.ResidueField O))}
    (φ : ∀ i, 𝒜.specialFibre ⟶ (Z i).sch) (ψ : ∀ i, (Z i).sch ⟶ 𝒜.specialFibre)
    (ε : 𝒜.specialFibre ⟶ 𝒜.specialFibre) [∀ i, IsMonHom (φ i)] [∀ i, IsMonHom (ψ i)]
    (h : (∏ i, φ i ≫ ψ i) * ε = 𝟙 _) (R : Type) [CommRing R]
    (f : AlgebraicClosure (IsLocalRing.ResidueField O) →+* R) :
    ∃ (πZ : 𝒜.PointOf (f.comp (specialGeometric O)) →+
        (∀ i, Additive (specOver f ⟶ (Z i).sch)))
      (ιZ : (∀ i, Additive (specOver f ⟶ (Z i).sch)) →+
        𝒜.PointOf (f.comp (specialGeometric O)))
      (πC : 𝒜.PointOf (f.comp (specialGeometric O)) →+ 𝒜.PointOf (f.comp (specialGeometric O))),
      (∀ x, ιZ (πZ x) + πC x = x) ∧
      (∀ (g : R →+* R) x, 𝒜.pointMap g rfl x = 0 →
        ∀ i, Additive.ofMul (specOverMap g rfl ≫ (πZ x i).toMul) = 0) ∧
      ∀ {B : SAV.AbVar k} (ℬ : B.GoodModel O) (G : 𝒜.sch ⟶ ℬ.sch) [IsMonHom G],
        ε ≫ (Over.pullback (specialPoint O)).map G = 1 →
        ∀ x, Additive.ofMul (Additive.toMul (πC x) ≫ G) = 0 := by
  classical
  let e := 𝒜.specialPointEquiv f
  let πZ : 𝒜.PointOf (f.comp (specialGeometric O)) →+
      (∀ i, Additive (specOver f ⟶ (Z i).sch)) :=
    AddMonoidHom.mk' (fun x i ↦ Additive.ofMul (Additive.toMul (e.symm x) ≫ φ i))
      fun x y ↦ by
        funext i
        simp only [map_add, toMul_add, MonObj.mul_comp, ofMul_mul, Pi.add_apply]
  let ιZ : (∀ i, Additive (specOver f ⟶ (Z i).sch)) →+
      𝒜.PointOf (f.comp (specialGeometric O)) :=
    AddMonoidHom.mk' (fun y ↦ e (Additive.ofMul (∏ i, Additive.toMul (y i) ≫ ψ i)))
      fun y y' ↦ by
        simp only [Pi.add_apply, toMul_add, MonObj.mul_comp, Finset.prod_mul_distrib, ofMul_mul,
          map_add]
  -- the central part is `x ↦ ε x`
  have hC (x : 𝒜.PointOf (f.comp (specialGeometric O))) :
      Additive.toMul (e.symm (x - ιZ (πZ x))) = Additive.toMul (e.symm x) ≫ ε := by
    have hx := congrArg (Additive.toMul (e.symm x) ≫ ·) h
    simp only [MonObj.comp_mul, comp_finsetProd_monObj, Category.comp_id] at hx
    have hι : Additive.toMul (e.symm (ιZ (πZ x))) =
        ∏ i, Additive.toMul (e.symm x) ≫ φ i ≫ ψ i := by
      change Additive.toMul (e.symm (e _)) = _
      rw [AddEquiv.symm_apply_apply, toMul_ofMul]
      simp only [πZ, AddMonoidHom.mk'_apply, toMul_ofMul, Category.assoc]
    rw [map_sub, toMul_sub, hι, div_eq_iff_eq_mul, mul_comm]
    exact hx.symm
  refine ⟨πZ, ιZ, AddMonoidHom.id _ - ιZ.comp πZ, fun x ↦ ?_, fun g x hx i ↦ ?_,
    fun ℬ G _ hG x ↦ ?_⟩
  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
      add_sub_cancel]
  · have h0 := 𝒜.specialPointEquiv_symm_pointMap (f' := g.comp f) g rfl rfl x
    rw [hx, map_zero] at h0
    have h1 : specOverMap g rfl ≫ Additive.toMul (e.symm x) = 1 :=
      (congrArg Additive.toMul h0).symm
    change Additive.ofMul (specOverMap g rfl ≫ Additive.toMul (e.symm x) ≫ φ i) = 0
    rw [← Category.assoc, h1, MonObj.one_comp]
    rfl
  · have h2 := 𝒜.specialPointEquiv_symm_pointHom ℬ f G (x - ιZ (πZ x))
    rw [hC, Category.assoc, hG, MonObj.comp_one] at h2
    change 𝒜.pointHom ℬ _ G (x - ιZ (πZ x)) = 0
    rw [(ℬ.specialPointEquiv f).symm_apply_eq.mp h2]
    exact (ℬ.specialPointEquiv f).map_zero

/-- **The central part is killed** (splitlocal.tex l.179–181): let `ν` be an endomorphism of `A`
and `s : A → B` with `s ν = 0`, with extensions `Ν` and `G` to good models over a discrete
valuation ring. If `Ν₀ ε = ε [m]` on the geometric special fibre for some `m > 0`, then
`G₀ ε = 0`. Indeed `G Ν = 0` by uniqueness of extensions, so `G₀ ε [m] = G₀ Ν₀ ε = 0`, and `[m]`
is an epimorphism (`epi_pow_specialFibre`). -/
theorem _root_.SAV.AbVar.GoodModel.comp_map_eq_one_of_pow_comp [IsDiscreteValuationRing O]
    {A B : AbelianVariety k} {𝒜 : (ofTC A).GoodModel O} {ℬ : (ofTC B).GoodModel O}
    {ν : A ⟶ A} {s : A ⟶ B} (hνs : ν ≫ s = 1) {Ν : 𝒜.sch ⟶ 𝒜.sch} (hΝ : 𝒜.IsExtension 𝒜 ν Ν)
    {G : 𝒜.sch ⟶ ℬ.sch} (hG : 𝒜.IsExtension ℬ s G) {ε : 𝒜.specialFibre ⟶ 𝒜.specialFibre}
    {m : ℕ} (hm : 0 < m)
    (hε : ((𝟙 𝒜.specialFibre) ^ m) ≫ ε = ε ≫ (Over.pullback (specialPoint O)).map Ν) :
    ε ≫ (Over.pullback (specialPoint O)).map G = 1 := by
  have hΝG : Ν ≫ G = 1 := by
    have h := hΝ.comp hG
    rw [hνs] at h
    exact h.unique (SAV.AbVar.GoodModel.isExtension_one 𝒜 ℬ)
  have := 𝒜.epi_pow_specialFibre hm
  rw [← cancel_epi ((𝟙 𝒜.specialFibre) ^ m), ← Category.assoc, hε, Category.assoc,
    ← Functor.map_comp, hΝG, Functor.map_one, MonObj.comp_one, MonObj.comp_one]

end Splitting

end SectionConjecture
