import Mathlib.Analysis.Normed.Operator.Banach
import SectionConjecture.Foundations.ContinuousCoinduction

/-!
# Dimension shifting on homogeneous cochains

Continuous cohomology with non-discrete coefficients has no long exact sequence in this library,
so dimension shifting along `X → C(G, X) → C(G, X) ⧸ X` is done on cochains. This file collects
the cochain chases that `Foundations/RationalCornerShift.lean` needs.

* `CochainExact ι π`: the sequence `X → Y → Z` is short exact on homogeneous cochains of every
  degree. This holds for `X → C(G, X) → C(G, X) ⧸ X` when `G` acts jointly continuously on `X`
  (`cochainExact_coind`), also after restriction to a subgroup (`cochainExact_res_coind`).
* For such a sequence, a cocycle `y` of `Z` lifts to `ℓ` with `d ℓ = ι x`
  (`CochainExact.exists_lift`), and `x` bounds if and only if `y` does, up to the image of a
  cocycle of `Y` in degree zero (`CochainExact.exists_d_eq_of_d_eq`,
  `CochainExact.exists_eq_of_d_eq`, `CochainExact.exists_d_eq_of_π_eq_d`,
  `CochainExact.exists_d_eq_of_eq_π`); hence `Hⁿ⁺¹(X) = 0 = Hⁿ(Y)` gives `Hⁿ(Z) = 0`
  (`CochainExact.subsingleton`). Composing two such steps gives
  `CochainExact.exists_sub_smul_eq_π` and `CochainExact.exists_d_eq_of_eq_π₂`.
* `exists_d_eq_cupCochain`: the dimension shift commutes with the cup product by a cocycle of
  degree two.
* `cochainsMap_comm`: maps of coefficients over a group homomorphism commute on cochains.
* `pairingHom`, `invQMap`: maps of coefficients used with these.
* `exists_continuousLinearMap_eq_one`: a continuous functional that is `1` on a vector `m₀` and
  vanishes on the range of a map `T` of Banach spaces whose range and `m₀` span, by the open
  mapping theorem; hence a map `ψ` of representations from a line into the target of such a `T`,
  with `m₀ = ψ b₀`, has an equivariant retraction (`exists_comp_eq_id_of_banach`).
-/

namespace SectionConjecture.Foundations.ContinuousCoinduction

open CategoryTheory TauCeti ContinuousCohomology

section Exact

variable {k : Type} [Ring k] [TopologicalSpace k]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The sequence `X → Y → Z` of topological representations is short exact on homogeneous
cochains of every degree. -/
structure CochainExact {X Y Z : TopRep.{0} k H} (ι : X ⟶ Y) (π : Y ⟶ Z) : Prop where
  injective (n : ℕ) : Function.Injective ((cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f n)
  exact (n : ℕ) : Function.Exact ((cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f n)
    ((cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f n)
  surjective (n : ℕ) :
    Function.Surjective ((cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f n)

namespace CochainExact

variable {X Y Z : TopRep.{0} k H} {ι : X ⟶ Y} {π : Y ⟶ Z}

/-- The composite `X → Y → Z` vanishes on cochains. -/
theorem π_ι (h : CochainExact ι π) (n : ℕ) (x : (TopRep.homogeneousCochains X).X n) :
    (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f n
      ((cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f n x) = 0 :=
  (h.exact n _).2 ⟨x, rfl⟩

/-- A cocycle `y` of `Z` is `π ℓ` for a cochain `ℓ` of `Y` with `d ℓ = ι x`. -/
theorem exists_lift (h : CochainExact ι π) {n : ℕ} (y : (TopRep.homogeneousCochains Z).X n)
    (hy : ((TopRep.homogeneousCochains Z).d n (n + 1)).hom y = 0) :
    ∃ (ℓ : (TopRep.homogeneousCochains Y).X n) (x : (TopRep.homogeneousCochains X).X (n + 1)),
      (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f n ℓ = y ∧
        ((TopRep.homogeneousCochains Y).d n (n + 1)).hom ℓ =
          (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f (n + 1) x := by
  obtain ⟨ℓ, rfl⟩ := h.surjective n y
  obtain ⟨x, hx⟩ := (h.exact (n + 1) (((TopRep.homogeneousCochains Y).d n (n + 1)).hom ℓ)).1
    (by rw [← d_cochainsMap_id_apply, hy])
  exact ⟨ℓ, x, rfl, hx.symm⟩

/-- If `d ℓ = ι x`, then `x` is a cocycle. -/
theorem d_eq_zero (h : CochainExact ι π) {n : ℕ} {ℓ : (TopRep.homogeneousCochains Y).X n}
    {x : (TopRep.homogeneousCochains X).X (n + 1)}
    (hℓ : ((TopRep.homogeneousCochains Y).d n (n + 1)).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f (n + 1) x) :
    ((TopRep.homogeneousCochains X).d (n + 1) (n + 1 + 1)).hom x = 0 := by
  apply h.injective (n + 1 + 1)
  rw [← d_cochainsMap_id_apply, ← hℓ, d_d_apply, _root_.map_zero]

/-- In degree zero: if `d ℓ = ι x` and `x` bounds, then `π ℓ` is the image of a `0`-cocycle
of `Y`. -/
theorem exists_eq_of_d_eq (h : CochainExact ι π) {ℓ : (TopRep.homogeneousCochains Y).X 0}
    {x : (TopRep.homogeneousCochains X).X 1}
    (hℓ : ((TopRep.homogeneousCochains Y).d 0 1).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f 1 x)
    (t : (TopRep.homogeneousCochains X).X 0)
    (ht : ((TopRep.homogeneousCochains X).d 0 1).hom t = x) :
    ∃ F : (TopRep.homogeneousCochains Y).X 0, ((TopRep.homogeneousCochains Y).d 0 1).hom F = 0 ∧
      (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f 0 F =
        (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f 0 ℓ := by
  refine ⟨ℓ - (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f 0 t, ?_, ?_⟩
  · rw [map_sub, hℓ, d_cochainsMap_id_apply, ht, sub_self]
  · rw [map_sub, h.π_ι, sub_zero]

/-- In degree `m + 1`: if `d ℓ = ι x`, `x` bounds and `H^{m+1}(Y) = 0`, then `π ℓ` bounds. -/
theorem exists_d_eq_of_d_eq (h : CochainExact ι π) {m : ℕ}
    (hY : Subsingleton (continuousCohomology (m + 1) Y))
    {ℓ : (TopRep.homogeneousCochains Y).X (m + 1)}
    {x : (TopRep.homogeneousCochains X).X (m + 1 + 1)}
    (hℓ : ((TopRep.homogeneousCochains Y).d (m + 1) (m + 1 + 1)).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f (m + 1 + 1) x)
    (t : (TopRep.homogeneousCochains X).X (m + 1))
    (ht : ((TopRep.homogeneousCochains X).d (m + 1) (m + 1 + 1)).hom t = x) :
    ∃ s : (TopRep.homogeneousCochains Y).X m,
      ((TopRep.homogeneousCochains Z).d m (m + 1)).hom
          ((cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f m s) =
        (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f (m + 1) ℓ := by
  obtain ⟨s, hs⟩ := exists_d_eq_of_subsingleton (m := m) rfl hY
    (ℓ - (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f (m + 1) t)
    (by rw [map_sub, hℓ, d_cochainsMap_id_apply, ht, sub_self])
  refine ⟨s, ?_⟩
  rw [d_cochainsMap_id_apply, hs, map_sub, h.π_ι, sub_zero]

/-- In degree zero: if `d ℓ = ι x` and `π ℓ` is the image of a `0`-cocycle of `Y`, then `x`
bounds. -/
theorem exists_d_eq_of_eq_π (h : CochainExact ι π) {ℓ : (TopRep.homogeneousCochains Y).X 0}
    {x : (TopRep.homogeneousCochains X).X 1}
    (hℓ : ((TopRep.homogeneousCochains Y).d 0 1).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f 1 x)
    (F : (TopRep.homogeneousCochains Y).X 0) (hF : ((TopRep.homogeneousCochains Y).d 0 1).hom F = 0)
    (hπ : (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f 0 F =
      (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f 0 ℓ) :
    ∃ t : (TopRep.homogeneousCochains X).X 0, ((TopRep.homogeneousCochains X).d 0 1).hom t = x := by
  obtain ⟨t, ht⟩ := (h.exact 0 (ℓ - F)).1 (by rw [map_sub, hπ, sub_self])
  refine ⟨t, h.injective 1 ?_⟩
  rw [← d_cochainsMap_id_apply, ht, map_sub, hℓ, hF, sub_zero]

/-- In degree `m + 1`: if `d ℓ = ι x` and `π ℓ` bounds, then `x` bounds. -/
theorem exists_d_eq_of_π_eq_d (h : CochainExact ι π) {m : ℕ}
    {ℓ : (TopRep.homogeneousCochains Y).X (m + 1)}
    {x : (TopRep.homogeneousCochains X).X (m + 1 + 1)}
    (hℓ : ((TopRep.homogeneousCochains Y).d (m + 1) (m + 1 + 1)).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f (m + 1 + 1) x)
    (u : (TopRep.homogeneousCochains Z).X m)
    (hu : ((TopRep.homogeneousCochains Z).d m (m + 1)).hom u =
      (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f (m + 1) ℓ) :
    ∃ t : (TopRep.homogeneousCochains X).X (m + 1),
      ((TopRep.homogeneousCochains X).d (m + 1) (m + 1 + 1)).hom t = x := by
  obtain ⟨u, rfl⟩ := h.surjective m u
  obtain ⟨t, ht⟩ := (h.exact (m + 1) (ℓ - ((TopRep.homogeneousCochains Y).d m (m + 1)).hom u)).1
    (by rw [map_sub, ← d_cochainsMap_id_apply, hu, sub_self])
  refine ⟨t, h.injective (m + 1 + 1) ?_⟩
  rw [← d_cochainsMap_id_apply, ht, map_sub, hℓ, d_d_apply, sub_zero]

/-- **Dimension shifting of vanishing.** If `H^{m+2}(X) = 0` and `H^{m+1}(Y) = 0`, then
`H^{m+1}(Z) = 0`. -/
theorem subsingleton (h : CochainExact ι π) {m : ℕ}
    (hX : Subsingleton (continuousCohomology (m + 1 + 1) X))
    (hY : Subsingleton (continuousCohomology (m + 1) Y)) :
    Subsingleton (continuousCohomology (m + 1) Z) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨y, rfl⟩ := (TopRep.homogeneousCochains Z).homologyπ_surjective (m + 1) c
  obtain ⟨ℓ, x, hπ, hℓ⟩ := h.exists_lift ((TopRep.homogeneousCochains Z).iCycles (m + 1) y)
    (HomologicalComplex.d_iCycles_apply _ _ _)
  obtain ⟨t, ht⟩ := exists_d_eq_of_subsingleton (m := m + 1) rfl hX x (h.d_eq_zero hℓ)
  obtain ⟨s, hs⟩ := h.exists_d_eq_of_d_eq hY hℓ t ht
  exact π_eq_zero_of_d_eq (m := m) rfl y _ (hs.trans hπ)

/-- **Two dimension shifts, spanning.** Let `X → Y → Z` and `Z → Y' → Z'` be short exact on
cochains, with `H¹(Y) = 0`, and let `ℓ₂₀`, `z₀`, `ℓ₁₀` connect the `0`-cochain `π₂ ℓ₂₀` of `Z'` to
the `2`-cochain `x₀` of `X`: `d ℓ₂₀ = ι₂ z₀`, `π₁ ℓ₁₀ = z₀` and `d ℓ₁₀ = ι₁ x₀`. If every
`2`-cocycle of `X` is a multiple of `x₀` up to a coboundary, then every `0`-cocycle `y` of `Z'` is
a multiple of `π₂ ℓ₂₀` up to the image of a `0`-cocycle of `Y'`. -/
theorem exists_sub_smul_eq_π {Y' Z' : TopRep.{0} k H} {ι₂ : Z ⟶ Y'} {π₂ : Y' ⟶ Z'}
    (h₁ : CochainExact ι π) (h₂ : CochainExact ι₂ π₂)
    (hY : Subsingleton (continuousCohomology 1 Y))
    {ℓ₂₀ : (TopRep.homogeneousCochains Y').X 0} {z₀ : (TopRep.homogeneousCochains Z).X 1}
    {ℓ₁₀ : (TopRep.homogeneousCochains Y).X 1} {x₀ : (TopRep.homogeneousCochains X).X 2}
    (h₀₂ : ((TopRep.homogeneousCochains Y').d 0 1).hom ℓ₂₀ =
      (cochainsMap (X := Z) (ContinuousMonoidHom.id H) ι₂).f 1 z₀)
    (h₀₃ : (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f 1 ℓ₁₀ = z₀)
    (h₀₄ : ((TopRep.homogeneousCochains Y).d 1 2).hom ℓ₁₀ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f 2 x₀)
    (hspan : ∀ x : (TopRep.homogeneousCochains X).X 2,
      ((TopRep.homogeneousCochains X).d 2 3).hom x = 0 →
        ∃ (c : k) (t : (TopRep.homogeneousCochains X).X 1),
          ((TopRep.homogeneousCochains X).d 1 2).hom t = x - c • x₀)
    (y : (TopRep.homogeneousCochains Z').X 0)
    (hy : ((TopRep.homogeneousCochains Z').d 0 1).hom y = 0) :
    ∃ (c : k) (F : (TopRep.homogeneousCochains Y').X 0),
      ((TopRep.homogeneousCochains Y').d 0 1).hom F = 0 ∧
        (cochainsMap (X := Y') (ContinuousMonoidHom.id H) π₂).f 0 F =
          y - c • (cochainsMap (X := Y') (ContinuousMonoidHom.id H) π₂).f 0 ℓ₂₀ := by
  obtain ⟨ℓ₂, z, hπ₂, hℓ₂⟩ := h₂.exists_lift y hy
  obtain ⟨ℓ₁, x, hπ₁, hℓ₁⟩ := h₁.exists_lift z (h₂.d_eq_zero hℓ₂)
  obtain ⟨c, t, ht⟩ := hspan x (h₁.d_eq_zero hℓ₁)
  have h₀₄' : ((TopRep.homogeneousCochains Y).d (0 + 1) (0 + 1 + 1)).hom ℓ₁₀ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f (0 + 1 + 1) x₀ := h₀₄
  obtain ⟨s, hs⟩ := h₁.exists_d_eq_of_d_eq (m := 0) hY (ℓ := ℓ₁ - c • ℓ₁₀) (x := x - c • x₀)
    (by rw [map_sub, _root_.map_smul, hℓ₁, h₀₄', map_sub, _root_.map_smul]) t ht
  have hℓ₂' : ((TopRep.homogeneousCochains Y').d 0 1).hom ℓ₂ =
      (cochainsMap (X := Z) (ContinuousMonoidHom.id H) ι₂).f 1 z := hℓ₂
  have h₀₃' : (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f (0 + 1) ℓ₁₀ = z₀ := h₀₃
  rw [map_sub, _root_.map_smul, hπ₁, h₀₃'] at hs
  obtain ⟨F, hF, hFπ⟩ := h₂.exists_eq_of_d_eq (ℓ := ℓ₂ - c • ℓ₂₀) (x := z - c • z₀)
    (by rw [map_sub, _root_.map_smul, hℓ₂', h₀₂, map_sub, _root_.map_smul]) _ hs
  exact ⟨c, F, hF, by rw [hFπ, map_sub, _root_.map_smul, hπ₂]⟩

/-- **Two dimension shifts, vanishing.** In the situation of `exists_sub_smul_eq_π`, if `π₂ ℓ₂₀`
is the image of a `0`-cocycle of `Y'`, then `x₀` is a coboundary. -/
theorem exists_d_eq_of_eq_π₂ {Y' Z' : TopRep.{0} k H} {ι₂ : Z ⟶ Y'} {π₂ : Y' ⟶ Z'}
    (h₁ : CochainExact ι π) (h₂ : CochainExact ι₂ π₂)
    {ℓ₂₀ : (TopRep.homogeneousCochains Y').X 0} {z₀ : (TopRep.homogeneousCochains Z).X 1}
    {ℓ₁₀ : (TopRep.homogeneousCochains Y).X 1} {x₀ : (TopRep.homogeneousCochains X).X 2}
    (h₀₂ : ((TopRep.homogeneousCochains Y').d 0 1).hom ℓ₂₀ =
      (cochainsMap (X := Z) (ContinuousMonoidHom.id H) ι₂).f 1 z₀)
    (h₀₃ : (cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f 1 ℓ₁₀ = z₀)
    (h₀₄ : ((TopRep.homogeneousCochains Y).d 1 2).hom ℓ₁₀ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f 2 x₀)
    (F : (TopRep.homogeneousCochains Y').X 0)
    (hF : ((TopRep.homogeneousCochains Y').d 0 1).hom F = 0)
    (hFπ : (cochainsMap (X := Y') (ContinuousMonoidHom.id H) π₂).f 0 F =
      (cochainsMap (X := Y') (ContinuousMonoidHom.id H) π₂).f 0 ℓ₂₀) :
    ∃ t : (TopRep.homogeneousCochains X).X 1,
      ((TopRep.homogeneousCochains X).d 1 2).hom t = x₀ := by
  obtain ⟨t₁, ht₁⟩ := h₂.exists_d_eq_of_eq_π h₀₂ F hF hFπ
  exact h₁.exists_d_eq_of_π_eq_d (m := 0) h₀₄ t₁ (ht₁.trans h₀₃.symm)

end CochainExact

end Exact

section Coind

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- `X → C(G, X) → C(G, X) ⧸ X` is short exact on cochains when `G` acts jointly continuously on
`X`. -/
theorem cochainExact_coind (X : TopRep.{0} k G) (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) :
    CochainExact (coindι X) (coindπ X) where
  injective n := TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id G)
    (coindι X) Function.surjective_id (isEmbedding_coindι X).injective n
  exact n := TauCeti.ContinuousCohomology.cochainsMap_id_f_exact (isEmbedding_coindι X)
    (exact_coindι X) n
  surjective n := cochainsMap_coindπ_surjective X hX n

/-- The restriction of `X → C(G, X) → C(G, X) ⧸ X` along `j : N → G` is short exact on cochains
of `N`, when `G` acts jointly continuously on `X` and `N` is locally compact. -/
theorem cochainExact_res_coind {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] (j : N →ₜ* G) (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) :
    CochainExact ((TopRep.resFunctor (j : N →* G)).map (coindι X))
      ((TopRep.resFunctor (j : N →* G)).map (coindπ X)) where
  injective n := TauCeti.ContinuousCohomology.cochainsMap_f_injective (ContinuousMonoidHom.id N)
    _ Function.surjective_id (isEmbedding_coindι X).injective n
  exact n := TauCeti.ContinuousCohomology.cochainsMap_id_f_exact
    (f := (TopRep.resFunctor (j : N →* G)).map (coindι X))
    (g := (TopRep.resFunctor (j : N →* G)).map (coindπ X)) (isEmbedding_coindι X)
    (exact_coindι X) n
  surjective n := by
    let σ : C(N × (coindQuot X).V, (X.coind₁).V) :=
      (coindTwistedSection X hX).comp (j.toContinuousMap.prodMap (ContinuousMap.id _))
    refine TauCeti.ContinuousCohomology.cochainsMap_id_f_surjective_of_section
      ((TopRep.resFunctor (j : N →* G)).map (coindπ X)) σ (fun h z ↦ ?_) (fun g h z ↦ ?_) n
    · change (coindπ X).hom (X.coind₁.ρ (j h) (coindSection X ((coindQuot X).ρ (j h)⁻¹ z))) = z
      rw [TopRep.hom_comm_apply, coindπ_coindSection, ← mul_apply_eq_comp,
        ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    · change X.coind₁.ρ (j g) (X.coind₁.ρ (j h) (coindSection X ((coindQuot X).ρ (j h)⁻¹ z))) =
        X.coind₁.ρ (j (g * h))
          (coindSection X ((coindQuot X).ρ (j (g * h))⁻¹ ((coindQuot X).ρ (j g) z)))
      rw [map_mul j, ← mul_apply_eq_comp ((coindQuot X).ρ (j g * j h)⁻¹),
        ← map_mul (coindQuot X).ρ, mul_inv_rev, inv_mul_cancel_right, map_mul X.coind₁.ρ,
        mul_apply_eq_comp]

end Coind

section Comm

variable {k : Type} [Ring k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

private theorem resolutionMap_comm (φ : H →ₜ* G) {X Y : TopRep.{0} k G}
    {X' Y' : TopRep.{0} k H} (ι : X ⟶ Y) (ι' : X' ⟶ Y') (eX : TopRep.res (φ : H →* G) X ⟶ X')
    (eY : TopRep.res (φ : H →* G) Y ⟶ Y') (h : ∀ x, eY.hom (ι.hom x) = ι'.hom (eX.hom x)) :
    ∀ (i : ℕ) (F : (TopRep.resolutionX X i).V),
      (resolutionMap φ eY i).hom ((resolutionMap (ContinuousMonoidHom.id G) ι i).hom F) =
        (resolutionMap (ContinuousMonoidHom.id H) ι' i).hom ((resolutionMap φ eX i).hom F)
  | 0, F => h F
  | i + 1, F => ContinuousMap.ext fun x ↦ resolutionMap_comm φ ι ι' eX eY h i (F (φ x))

/-- Maps `eX`, `eY` of coefficients over a group homomorphism `φ` that intertwine `ι` and `ι'`
commute with them on homogeneous cochains. -/
theorem cochainsMap_comm (φ : H →ₜ* G) {X Y : TopRep.{0} k G} {X' Y' : TopRep.{0} k H}
    (ι : X ⟶ Y) (ι' : X' ⟶ Y') (eX : TopRep.res (φ : H →* G) X ⟶ X')
    (eY : TopRep.res (φ : H →* G) Y ⟶ Y') (h : ∀ x, eY.hom (ι.hom x) = ι'.hom (eX.hom x))
    (n : ℕ) (x : (TopRep.homogeneousCochains X).X n) :
    (cochainsMap φ eY).f n ((cochainsMap (X := X) (ContinuousMonoidHom.id G) ι).f n x) =
      (cochainsMap (X := X') (ContinuousMonoidHom.id H) ι').f n ((cochainsMap φ eX).f n x) :=
  Subtype.ext (resolutionMap_comm φ ι ι' eX eY h (n + 1) x.1)

end Comm

section Maps

variable {k : Type} [CommRing k] [TopologicalSpace k]

/-- Pairing with a vector `b` fixed by `j(N)`, `x ↦ P b x`, as a map of representations of
`N`. -/
def pairingHom {G N : Type} [Group G] [Group N] (j : N →* G) {B X Z : TopRep.{0} k G}
    (P : TopPairing B X Z) (b : B.V) (hb : ∀ n, B.ρ (j n) b = b) :
    TopRep.res j X ⟶ TopRep.res j Z :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨P.bil b, P.cont.comp (continuous_const.prodMk continuous_id)⟩
      isIntertwining' n := by
        ext x
        change P.bil b (X.ρ (j n) x) = Z.ρ (j n) (P.bil b x)
        rw [← P.equivariant, hb] }

/-- `pairingHom j P b hb` is `x ↦ P b x`. -/
theorem pairingHom_apply {G N : Type} [Group G] [Group N] (j : N →* G) {B X Z : TopRep.{0} k G}
    (P : TopPairing B X Z) (b : B.V) (hb : ∀ n, B.ρ (j n) b = b) (x : X.V) :
    (pairingHom j P b hb).hom x = P.bil b x :=
  rfl

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (f : G →ₜ* Q) (hf : Function.Surjective f)

/-- The map of the invariants of `ker f` induced by a map of representations of `G`, as a map of
representations of `Q`. -/
noncomputable def invQMap {X Y : TopRep.{0} k G} (g : X ⟶ Y) : invQ f hf X ⟶ invQ f hf Y :=
  TopRep.ofHom
    { toContinuousLinearMap := (g.hom.restrict (f : G →* Q).ker.subtype).mapInvariants
      isIntertwining' q := by
        obtain ⟨x, rfl⟩ := hf q
        ext v
        change g.hom ((invRep f hf X (f x) v : _) : X.V) = ((invRep f hf Y (f x) _ : _) : Y.V)
        rw [invRep_apply, invRep_apply, TopRep.hom_comm_apply]
        rfl }

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
/-- `invQMap f hf g` is `g` on the invariants of `ker f`. -/
theorem invQMap_apply {X Y : TopRep.{0} k G} (g : X ⟶ Y) (v : (invQ f hf X).V) :
    ((invQMap f hf g).hom v : Y.V) = g.hom (v : X.V) :=
  rfl

end Maps

section Cup

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Dimension shifting through a cup product.** Let `P : B × X → W`, `P' : B × Y → W'` and
`P'' : B × Z → W''` be pairings compatible with `ι : X → Y`, `π : Y → Z`, `ιW : W → W'` and
`πW : W' → W''`, where `ιW ≫ πW = 0`. Let `ω` be a `2`-cocycle of `B` and `ℓ` an `m`-cochain of
`Y` with `d ℓ = ι x`, and suppose that `ω ⌣ x = d κ` bounds in `W`. If `H^{2+m}(W') = 0`, then
`ω ⌣ π ℓ` bounds in `W''`: indeed `ω ⌣ ℓ - ιW κ` is a cocycle, so `ω ⌣ ℓ = ιW κ + d η`, and
`ω ⌣ π ℓ = πW (ω ⌣ ℓ) = d (πW η)`. -/
theorem exists_d_eq_cupCochain {B X Y Z W W' W'' : TopRep.{0} k H}
    (P : TopPairing B X W) (P' : TopPairing B Y W') (P'' : TopPairing B Z W'')
    (ι : X ⟶ Y) (π : Y ⟶ Z) (ιW : W ⟶ W') (πW : W' ⟶ W'')
    (hι : ∀ b x, ιW.hom (P.bil b x) = P'.bil b (ι.hom x))
    (hπ : ∀ b y, πW.hom (P'.bil b y) = P''.bil b (π.hom y)) (hW : ιW ≫ πW = 0)
    {m : ℕ} (hW' : Subsingleton (continuousCohomology (2 + m) W'))
    (ω : (TopRep.homogeneousCochains B).X 2)
    (hω : ((TopRep.homogeneousCochains B).d 2 (2 + 1)).hom ω = 0)
    (ℓ : (TopRep.homogeneousCochains Y).X m) (x : (TopRep.homogeneousCochains X).X (m + 1))
    (hℓ : ((TopRep.homogeneousCochains Y).d m (m + 1)).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id H) ι).f (m + 1) x)
    (κ : (TopRep.homogeneousCochains W).X (2 + m))
    (hκ : ((TopRep.homogeneousCochains W).d (2 + m) (2 + m + 1)).hom κ =
      P.cupCochain 2 (m + 1) ω x) :
    ∃ η : (TopRep.homogeneousCochains W'').X (1 + m),
      ((TopRep.homogeneousCochains W'').d (1 + m) (2 + m)).hom η =
        P''.cupCochain 2 m ω ((cochainsMap (X := Y) (ContinuousMonoidHom.id H) π).f m ℓ) := by
  have hl := P'.cupCochain_leibniz 2 m ω ℓ
  rw [hω, LinearMap.map_zero₂, _root_.map_zero, zero_add, neg_one_sq, one_smul, hℓ] at hl
  have hc := P.cupCochain_cochainsMap P' (ContinuousMonoidHom.id H) (𝟙 B) ι ιW
    (fun b x ↦ hι b x) 2 (m + 1) ω x
  rw [cochainsMap_id_id_apply] at hc
  have hψ : ((TopRep.homogeneousCochains W').d (2 + m) (2 + m + 1)).hom
      (P'.cupCochain 2 m ω ℓ -
        (cochainsMap (X := W) (ContinuousMonoidHom.id H) ιW).f (2 + m) κ) = 0 := by
    rw [map_sub, hl, d_cochainsMap_id_apply, hκ]
    exact sub_eq_zero.2 hc.symm
  obtain ⟨η, hη⟩ := exists_d_eq_of_subsingleton (m := 1 + m) (by omega) hW' _ hψ
  refine ⟨(cochainsMap (X := W') (ContinuousMonoidHom.id H) πW).f (1 + m) η, ?_⟩
  rw [d_cochainsMap_id_apply, hη, map_sub,
    cochainsMap_id_apply_eq_zero_of_comp_eq_zero _ _ hW, sub_zero]
  have hc' := P'.cupCochain_cochainsMap P'' (ContinuousMonoidHom.id H) (𝟙 B) π πW
    (fun b y ↦ hπ b y) 2 m ω ℓ
  rw [cochainsMap_id_id_apply] at hc'
  exact hc'

end Cup

section Banach

/-- A continuous linear functional `l` with `l m₀ = 1` that vanishes on the range of `T`, for a
map `T : V → M` of Banach spaces whose range does not contain `m₀` and spans `M` together with
`m₀`. The map `(v, c) ↦ T v + c • m₀` is onto, hence a quotient map by the open mapping theorem,
and `l` is continuous because `l (T v + c • m₀) = c`. -/
theorem exists_continuousLinearMap_eq_one {𝕜 V M : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [CompleteSpace V]
    [NormedAddCommGroup M] [NormedSpace 𝕜 M] [CompleteSpace M] (T : V →L[𝕜] M) (m₀ : M)
    (hm₀ : m₀ ∉ LinearMap.range (T : V →ₗ[𝕜] M))
    (hT : ∀ m : M, ∃ c : 𝕜, m - c • m₀ ∈ LinearMap.range (T : V →ₗ[𝕜] M)) :
    ∃ l : M →L[𝕜] 𝕜, l m₀ = 1 ∧ ∀ v, l (T v) = 0 := by
  obtain ⟨g, hg, hgT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hm₀ inferInstance
  let l : M →ₗ[𝕜] 𝕜 := (g m₀)⁻¹ • g
  have hl : l m₀ = 1 := by simp [l, hg]
  have hlT (v : V) : l (T v) = 0 := by
    have h : g (T v) = 0 := by
      have h := Submodule.mem_map_of_mem (f := g) (LinearMap.mem_range_self (T : V →ₗ[𝕜] M) v)
      rw [hgT, Submodule.mem_bot] at h
      exact h
    simp [l, h]
  let S : V × 𝕜 →L[𝕜] M :=
    T.comp (ContinuousLinearMap.fst 𝕜 V 𝕜) + (ContinuousLinearMap.snd 𝕜 V 𝕜).smulRight m₀
  have hS : Function.Surjective S := fun m ↦ by
    obtain ⟨c, hc⟩ := hT m
    obtain ⟨v, hv⟩ := hc
    have hv' : T v = m - c • m₀ := hv
    refine ⟨(v, c), ?_⟩
    simp [S, hv']
  have hlS : (l : M → 𝕜) ∘ S = Prod.snd := funext fun p ↦ by simp [S, hlT, hl]
  have hcont : Continuous l :=
    (S.isQuotientMap hS).continuous_iff.2 (by rw [hlS]; exact continuous_snd)
  exact ⟨⟨l, hcont⟩, hl, hlT⟩

/-- **An equivariant retraction onto a line, by the open mapping theorem.** Let `T : V → M` be a
map of representations of `Q` on Banach spaces over a complete nontrivially normed field, and
`ψ : B₀ → M` a map from a representation spanned by `b₀`. If `ψ b₀` is not in the range of `T`
but spans `M` together with it, then `ψ` has a continuous equivariant retraction `r : M → B₀`:
`r m = l m • b₀` for the functional `l` of `exists_continuousLinearMap_eq_one`. -/
theorem exists_comp_eq_id_of_banach {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {Q : Type} [Group Q] {V M : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup M] [NormedSpace 𝕜 M] [CompleteSpace M]
    {ρV : ContRepresentation 𝕜 Q V} {ρM : ContRepresentation 𝕜 Q M}
    (T : TopRep.of ρV ⟶ TopRep.of ρM) {B₀ : TopRep.{0} 𝕜 Q} (ψ : B₀ ⟶ TopRep.of ρM)
    (b₀ : B₀.V) (hb₀ : ∀ b : B₀.V, ∃ c : 𝕜, c • b₀ = b) (hm₀ : ∀ v, T.hom v ≠ ψ.hom b₀)
    (hT : ∀ m : M, ∃ (c : 𝕜) (v : V), T.hom v = m - c • ψ.hom b₀) :
    ∃ r : TopRep.of ρM ⟶ B₀, ψ ≫ r = 𝟙 B₀ := by
  obtain ⟨l, hl, hlT⟩ := exists_continuousLinearMap_eq_one T.hom.toContinuousLinearMap
    (ψ.hom b₀) (fun ⟨v, hv⟩ ↦ hm₀ v hv) (fun m ↦ by
      obtain ⟨c, v, hv⟩ := hT m
      exact ⟨c, v, hv⟩)
  let r : M →L[𝕜] B₀.V := l.smulRight b₀
  have hrT (v : V) : r (T.hom v) = 0 := by
    change l (T.hom.toContinuousLinearMap v) • b₀ = 0
    rw [hlT, zero_smul]
  have hrψ (b : B₀.V) : r (ψ.hom b) = b := by
    obtain ⟨c, rfl⟩ := hb₀ b
    change l (ψ.hom (c • b₀)) • b₀ = c • b₀
    rw [_root_.map_smul, _root_.map_smul, hl, smul_eq_mul, mul_one]
  have hr (q : Q) (m : M) : r (ρM q m) = B₀.ρ q (r m) := by
    obtain ⟨c, v, hv⟩ := hT m
    have hm : m = T.hom v + ψ.hom (c • b₀) := by rw [_root_.map_smul, hv, sub_add_cancel]
    have h₁ := TopRep.hom_comm_apply T q v
    have h₂ := TopRep.hom_comm_apply ψ q (c • b₀)
    change T.hom (ρV q v) = ρM q (T.hom v) at h₁
    change ψ.hom (B₀.ρ q (c • b₀)) = ρM q (ψ.hom (c • b₀)) at h₂
    simp only [hm, _root_.map_add, ← h₁, ← h₂, hrT, hrψ, zero_add]
  refine ⟨TopRep.ofHom { toContinuousLinearMap := r, isIntertwining' := fun q ↦ ?_ }, ?_⟩
  · ext m
    exact hr q m
  · ext b
    exact hrψ b

end Banach

end SectionConjecture.Foundations.ContinuousCoinduction
