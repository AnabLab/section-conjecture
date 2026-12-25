import SectionConjecture.PartI.SplitSpecialFibre

/-!
# Glue for the splittings of the special fibres of the row covers (#1683)

Tools for `SplitPieces.exists_specialFibre_splitting` (draft §4, `splitlocal.tex` l.115–156), which
is proved one row at a time.

* `exists_fin_sigma`: finitely many finite lists `Y a` can be concatenated into one list.
* `exists_finiteDimensional_forall_le`: finitely many finite extensions lie in a common one.
* `isMonHom_of_prod_mul_eq_id`: in a commutative group object, an endomorphism `ε` with
  `Σ_i u_i + ε = 1` for homomorphisms `u_i` is a homomorphism
  (`GoodModel.isMonHom_of_prod_mul_eq_id` on geometric special fibres).
* `GoodModel.IsExtension.comp_self_eq_pow`: if `f² = m f`, then `F² = m F` for the extension `F`
  of `f` to a good model over a discrete valuation ring.
* `GoodModel.pow_comp_eq_comp_of_comp_self_eq_pow`: if `N² = m N` on the geometric special fibre
  and `ε [d] = N ρ` for some `d > 0`, then `ε [m] = N ε`. On the special fibre
  `𝒟₀ = J_central × Π_i Y_i` of the Jacobian of a row cover `D_{χ,n}`, with `N = Σ_{t ∈ L_n} [t]`
  and `m = |L_n|`, this says that `N` acts on the central factor as `[|L_n|]` as soon as the
  central factor lies, up to isogeny, in the image of `N`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture

/-- **Concatenating finitely many lists**: for a finite family of lists `Y a : Fin (t a) → V`
there are one list `Y' : Fin T → V` and indices `c a i` with `Y' (c a i) = Y a i`, such that every
entry of `Y'` is an entry of some `Y a`. -/
theorem exists_fin_sigma {α V : Type*} [Finite α] (t : α → ℕ) (Y : ∀ a, Fin (t a) → V) :
    ∃ (T : ℕ) (Y' : Fin T → V) (c : ∀ a, Fin (t a) → Fin T),
      (∀ a i, Y' (c a i) = Y a i) ∧ ∀ j, ∃ a i, Y' j = Y a i := by
  let := Fintype.ofFinite (Σ a, Fin (t a))
  let e := Fintype.equivFin (Σ a, Fin (t a))
  let F : (Σ a, Fin (t a)) → V := fun s ↦ Y s.1 s.2
  exact ⟨_, fun j ↦ F (e.symm j), fun a i ↦ e ⟨a, i⟩,
    fun a i ↦ congrArg F (e.symm_apply_apply ⟨a, i⟩), fun j ↦ ⟨_, _, rfl⟩⟩

/-- **A common finite extension**: `K` and finitely many intermediate fields `E₀ i` of `Ω/k`, all
finite over `k`, lie in one intermediate field `E` finite over `k`, an extension of `K` inside `Ω`
(splitlocal.tex l.115–117: "a common finite extension `E'/k`"). -/
theorem exists_finiteDimensional_forall_le {k Ω I : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [Finite I] (K : IntermediateField k Ω) [FiniteDimensional k K]
    (E₀ : I → IntermediateField k Ω) (hE₀ : ∀ i, FiniteDimensional k (E₀ i)) :
    ∃ (E : IntermediateField k Ω) (_ : FiniteDimensional k E) (_ : Algebra K E)
      (_ : IsScalarTower K E Ω), ∀ i, E₀ i ≤ E := by
  have := hE₀
  let : Algebra K ↥(K ⊔ ⨆ i, E₀ i) :=
    (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ ⨆ i, E₀ i)).toRingHom.toAlgebra
  exact ⟨K ⊔ ⨆ i, E₀ i, inferInstance, this, IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    fun i ↦ (le_iSup E₀ i).trans le_sup_right⟩

/-- **Complements of homomorphisms are homomorphisms**: in a commutative group object `G`, if
`Σ_i u_i + ε = 1` (written multiplicatively, `(∏_i u_i) * ε = 𝟙 G`) for homomorphisms `u_i`,
then `ε = 1 - Σ_i u_i` is a homomorphism. -/
theorem isMonHom_of_prod_mul_eq_id {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {G : C} [GrpObj G] [IsCommMonObj G] {I : Type*} (s : Finset I)
    {u : I → (G ⟶ G)} (hu : ∀ i, IsMonHom (u i)) {ε : G ⟶ G} (h : (∏ i ∈ s, u i) * ε = 𝟙 G) :
    IsMonHom ε := by
  classical
  have := hu
  have hs (t : Finset I) : IsMonHom (∏ i ∈ t, u i) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Hom.one_def]
      infer_instance
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Hom.mul_def]
      infer_instance
  have := hs s
  rw [eq_inv_mul_of_mul_eq h, Hom.mul_def]
  infer_instance

variable {k : Type} [Field k] {O : ValuationSubring k}

/-- **Extensions of the relation `f² = m f`**: if an endomorphism `f` of `A` satisfies `f² = m f`
(written `f ≫ f = f ^ m`), then so does its extension `F` to a good model over a discrete
valuation ring, by uniqueness of extensions. -/
theorem _root_.SAV.AbVar.GoodModel.IsExtension.comp_self_eq_pow [IsDiscreteValuationRing O]
    {A : AbelianVariety k} {𝒜 : (ofTC A).GoodModel O} {f : A ⟶ A} {F : 𝒜.sch ⟶ 𝒜.sch}
    (hF : 𝒜.IsExtension 𝒜 f F) {m : ℕ} (hf : f ≫ f = f ^ m) : F ≫ F = F ^ m :=
  (hF.comp hF).unique (hf ▸ hF.pow m)

/-- `isMonHom_of_prod_mul_eq_id` on the geometric special fibre `𝒜₀` of a good model, whose group
structures are those of `𝒜₀` as a base change: if `Σ_i u_i + ε = 1` for homomorphisms `u_i` of
`𝒜₀`, then `ε` is a homomorphism. -/
theorem _root_.SAV.AbVar.GoodModel.isMonHom_of_prod_mul_eq_id {A : SAV.AbVar k}
    (𝒜 : A.GoodModel O) {I : Type*} (s : Finset I) {u : I → (𝒜.specialFibre ⟶ 𝒜.specialFibre)}
    (hu : ∀ i, IsMonHom (u i)) {ε : 𝒜.specialFibre ⟶ 𝒜.specialFibre}
    (h : (∏ i ∈ s, u i) * ε = 𝟙 _) : IsMonHom ε :=
  SectionConjecture.isMonHom_of_prod_mul_eq_id s hu h

/-- **The central factor of an endomorphism with `N² = m N`**: let `N` be an endomorphism of the
geometric special fibre `𝒜₀` of a good model with `N² = m N` (written `N ≫ N = N ^ m`), and `ε` a
homomorphism with `ε [d] = N ρ` for some `d > 0` and some `ρ` (the image of `ε` lies, up to
isogeny, in that of `N`). Then `ε [m] = N ε`: indeed `N ε [d] = N² ρ = m N ρ = m ε [d]`, and
`[d]` is an epimorphism (`epi_pow_specialFibre`). -/
theorem _root_.SAV.AbVar.GoodModel.pow_comp_eq_comp_of_comp_self_eq_pow {A : SAV.AbVar k}
    (𝒜 : A.GoodModel O) {N ε ρ : 𝒜.specialFibre ⟶ 𝒜.specialFibre} [IsMonHom ε] {m d : ℕ}
    (hN : N ≫ N = N ^ m) (hd : 0 < d) (hρ : ((𝟙 𝒜.specialFibre) ^ d) ≫ ε = ρ ≫ N) :
    ((𝟙 𝒜.specialFibre) ^ m) ≫ ε = ε ≫ N := by
  have := 𝒜.epi_pow_specialFibre hd
  rw [MonObj.pow_comp, Category.id_comp, ← cancel_epi ((𝟙 𝒜.specialFibre) ^ d),
    MonObj.comp_pow, ← Category.assoc, hρ, Category.assoc, hN, MonObj.comp_pow]

end SectionConjecture
