import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import SectionConjecture.Foundations.CochainShift
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# The connecting relation for continuous cohomology with topological coefficients

Let `X → Y → Z` be a sequence of topological representations of a topological group `G`. If it is
not exact on cochains there is no connecting map `Hⁿ(G, Z) → Hⁿ⁺¹(G, X)`, but there is always the
relation `IsConnecting ι κ z' z`: the classes `z'` and `z` have cocycles `c'` and `c` for which some
cochain `ℓ` of `Y` satisfies `κ ℓ = c'` and `d ℓ = ι c`. This file proves what a dimension shift
needs of it. The cochain chases for sequences that are exact on cochains
(`ContinuousCoinduction.CochainExact`) are in `Foundations/CochainShift.lean`.

* `IsConnecting.sub_smul`: the relation is linear.
* `IsConnecting.right_eq_zero`: `z = 0` if `z' = 0` and the sequence is exact on cochains. In degree
  zero it is enough that `z'` comes from `Y` (`IsConnecting.right_eq_zero_of_coeffMap`).
* `IsConnecting.left_eq_zero`: `z' = 0` if `z = 0` and `Y` is acyclic in the degree of `z'`.
  In general, `z'` then comes from `Y` (`IsConnecting.exists_coeffMap_eq`).
* `exists_isConnecting_left`, `exists_isConnecting_right`: existence of `z'` and of `z`.
* `IsConnecting.map`: the relation is natural for compatible pairs.
* `IsConnecting.cup`: `(w ⌣ z', (-1)ᵐ • (w ⌣ z))` is connecting if `(z', z)` is and `w` has
  degree `m`.
-/

namespace SectionConjecture.Foundations

open CategoryTheory TauCeti ContinuousCohomology ContinuousCoinduction

section Cochains

variable {k : Type} [Ring k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A cocycle of degree zero with zero class is zero. -/
theorem iCycles_eq_zero_of_π_eq_zero {X : TopRep.{0} k G} (x : cocycles X 0)
    (hx : π X 0 x = 0) : (TopRep.homogeneousCochains X).iCycles 0 x = 0 := by
  have : x = 0 := (TopRep.homogeneousCochains X).homologyπ_injective_of_d_eq_zero
    CochainComplex.prev_nat_zero ((TopRep.homogeneousCochains X).shape 0 0 (by simp))
    (hx.trans (_root_.map_zero _).symm)
  rw [this, _root_.map_zero]

/-- A cochain with zero differential is a cocycle. -/
theorem exists_iCycles_eq {X : TopRep.{0} k G} {n : ℕ} (x : (TopRep.homogeneousCochains X).X n)
    (hx : ((TopRep.homogeneousCochains X).d n (n + 1)).hom x = 0) :
    ∃ c : cocycles X n, (TopRep.homogeneousCochains X).iCycles n c = x :=
  ⟨(TopRep.homogeneousCochains X).cyclesMkOfEq x (n + 1) (CochainComplex.next ℕ n) hx,
    HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _⟩

/-- A map of coefficients on the class of a cocycle. -/
theorem coeffMap_π {X Y : TopRep.{0} k G} (g : X ⟶ Y) (n : ℕ) (x : cocycles X n) :
    TauCeti.ContinuousCohomology.coeffMap g n (π X n x) =
      π Y n (cocyclesMap (X := X) (ContinuousMonoidHom.id G) g n x) :=
  TauCeti.ContinuousCohomology.map_π_apply (X := X) (ContinuousMonoidHom.id G) g n x

/-- The cochain underlying the image of a cocycle under a map of coefficients. -/
theorem iCycles_cocyclesMap_id {X Y : TopRep.{0} k G} (g : X ⟶ Y) (n : ℕ) (x : cocycles X n) :
    (TopRep.homogeneousCochains Y).iCycles n
        (cocyclesMap (X := X) (ContinuousMonoidHom.id G) g n x) =
      (cochainsMap (X := X) (ContinuousMonoidHom.id G) g).f n
        ((TopRep.homogeneousCochains X).iCycles n x) :=
  TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply (X := X) (ContinuousMonoidHom.id G) g n x

end Cochains

section Relation

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{0} k G}

/-- **The connecting relation** of a sequence `X → Y → Z` of topological representations: the
classes `z' ∈ Hⁿ(G, Z)` and `z ∈ Hⁿ⁺¹(G, X)` have cocycles `c'` and `c` for which a cochain `ℓ` of
`Y` satisfies `κ ℓ = c'` and `d ℓ = ι c`. -/
def IsConnecting (ι : X ⟶ Y) (κ : Y ⟶ Z) {n : ℕ} (z' : continuousCohomology n Z)
    (z : continuousCohomology (n + 1) X) : Prop :=
  ∃ (c' : cocycles Z n) (c : cocycles X (n + 1)) (ℓ : (TopRep.homogeneousCochains Y).X n),
    π Z n c' = z' ∧ π X (n + 1) c = z ∧
    (cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f n ℓ =
      (TopRep.homogeneousCochains Z).iCycles n c' ∧
    ((TopRep.homogeneousCochains Y).d n (n + 1)).hom ℓ =
      (cochainsMap (X := X) (ContinuousMonoidHom.id G) ι).f (n + 1)
        ((TopRep.homogeneousCochains X).iCycles (n + 1) c)

variable {ι : X ⟶ Y} {κ : Y ⟶ Z} {n : ℕ}

/-- The connecting relation is linear. -/
theorem IsConnecting.sub_smul {z₁' z₂' : continuousCohomology n Z}
    {z₁ z₂ : continuousCohomology (n + 1) X} (h₁ : IsConnecting ι κ z₁' z₁)
    (h₂ : IsConnecting ι κ z₂' z₂) (r : k) :
    IsConnecting ι κ (z₁' - r • z₂') (z₁ - r • z₂) := by
  obtain ⟨c₁', c₁, ℓ₁, rfl, rfl, hκ₁, hd₁⟩ := h₁
  obtain ⟨c₂', c₂, ℓ₂, rfl, rfl, hκ₂, hd₂⟩ := h₂
  refine ⟨c₁' - r • c₂', c₁ - r • c₂, ℓ₁ - r • ℓ₂, ?_, ?_, ?_, ?_⟩
  · rw [map_sub, _root_.map_smul]
  · rw [map_sub, _root_.map_smul]
  · rw [map_sub, _root_.map_smul, map_sub, _root_.map_smul, hκ₁, hκ₂]
  · rw [map_sub, _root_.map_smul, map_sub, _root_.map_smul, map_sub, _root_.map_smul, hd₁, hd₂]

/-- `z` is determined by `z'` if the sequence is exact on cochains. -/
theorem IsConnecting.right_eq_zero (he : CochainExact ι κ) {z : continuousCohomology (n + 1) X}
    (h : IsConnecting ι κ 0 z) : z = 0 := by
  obtain ⟨c', c, ℓ, hc', rfl, hκ, hd⟩ := h
  cases n with
  | zero =>
    rw [iCycles_eq_zero_of_π_eq_zero c' hc'] at hκ
    obtain ⟨t, ht⟩ := he.exists_d_eq_of_eq_π hd 0 (_root_.map_zero _)
      ((_root_.map_zero _).trans hκ.symm)
    exact π_eq_zero_of_d_eq rfl _ t ht
  | succ n =>
    obtain ⟨u, hu⟩ := exists_d_eq_of_π_eq_zero rfl c' hc'
    obtain ⟨t, ht⟩ := he.exists_d_eq_of_π_eq_d hd u (hu.trans hκ.symm)
    exact π_eq_zero_of_d_eq rfl _ t ht

/-- If `z = 0` then `z'` is the image of a class of `Y`. -/
theorem IsConnecting.exists_coeffMap_eq {z' : continuousCohomology n Z}
    (hικ : ι ≫ κ = 0) (h : IsConnecting ι κ z' 0) :
    ∃ y : continuousCohomology n Y, TauCeti.ContinuousCohomology.coeffMap κ n y = z' := by
  obtain ⟨c', c, ℓ, rfl, hc, hκ, hd⟩ := h
  obtain ⟨u, hu⟩ := exists_d_eq_of_π_eq_zero rfl c hc
  obtain ⟨y, hy⟩ := exists_iCycles_eq
    (ℓ - (cochainsMap (X := X) (ContinuousMonoidHom.id G) ι).f n u) (by
      rw [map_sub, hd, d_cochainsMap_id_apply, hu, sub_self])
  refine ⟨π Y n y, (coeffMap_π κ n y).trans ?_⟩
  congr 1
  apply (TopRep.homogeneousCochains Z).iCycles_injective n
  rw [iCycles_cocyclesMap_id, hy, map_sub, hκ,
    cochainsMap_id_apply_eq_zero_of_comp_eq_zero _ _ hικ, sub_zero]

/-- If `z = 0` and `Y` is acyclic in the degree of `z'`, then `z' = 0`. -/
theorem IsConnecting.left_eq_zero {z' : continuousCohomology n Z} (hικ : ι ≫ κ = 0)
    (hY : Subsingleton (continuousCohomology n Y)) (h : IsConnecting ι κ z' 0) : z' = 0 := by
  obtain ⟨y, rfl⟩ := h.exists_coeffMap_eq hικ
  rw [Subsingleton.elim y 0, _root_.map_zero]

/-- The image of a class of `Y` is related to `0`. -/
theorem isConnecting_coeffMap (y : continuousCohomology n Y) :
    IsConnecting ι κ (TauCeti.ContinuousCohomology.coeffMap κ n y) 0 := by
  obtain ⟨y, rfl⟩ := (TopRep.homogeneousCochains Y).homologyπ_surjective n y
  refine ⟨cocyclesMap (X := Y) (ContinuousMonoidHom.id G) κ n y, 0,
    (TopRep.homogeneousCochains Y).iCycles n y, (coeffMap_π κ n y).symm, _root_.map_zero _,
    (iCycles_cocyclesMap_id κ n y).symm, ?_⟩
  · rw [HomologicalComplex.d_iCycles_apply, _root_.map_zero, _root_.map_zero]

/-- In degree zero, `z = 0` if `z'` is the image of a class of `Y`. -/
theorem IsConnecting.right_eq_zero_of_coeffMap (he : CochainExact ι κ)
    {y : continuousCohomology 0 Y} {z : continuousCohomology 1 X}
    (h : IsConnecting ι κ (TauCeti.ContinuousCohomology.coeffMap κ 0 y) z) : z = 0 := by
  have h' := h.sub_smul (isConnecting_coeffMap (ι := ι) y) 1
  rw [one_smul, one_smul, sub_self, sub_zero] at h'
  exact h'.right_eq_zero he

/-- If `Y` is acyclic in the degree of `z`, some `z'` is related to `z`. -/
theorem exists_isConnecting_left (hικ : ι ≫ κ = 0)
    (hY : Subsingleton (continuousCohomology (n + 1) Y)) (z : continuousCohomology (n + 1) X) :
    ∃ z' : continuousCohomology n Z, IsConnecting ι κ z' z := by
  obtain ⟨c, rfl⟩ := (TopRep.homogeneousCochains X).homologyπ_surjective (n + 1) z
  obtain ⟨ℓ, hℓ⟩ := exists_d_eq_of_π_eq_zero rfl
    (cocyclesMap (X := X) (ContinuousMonoidHom.id G) ι (n + 1) c) (Subsingleton.elim _ _)
  rw [iCycles_cocyclesMap_id] at hℓ
  obtain ⟨c', hc'⟩ := exists_iCycles_eq
    ((cochainsMap (X := Y) (ContinuousMonoidHom.id G) κ).f n ℓ) (by
      rw [d_cochainsMap_id_apply, hℓ, cochainsMap_id_apply_eq_zero_of_comp_eq_zero _ _ hικ])
  exact ⟨π Z n c', c', c, ℓ, rfl, rfl, hc'.symm, hℓ⟩

/-- If the sequence is exact on cochains, some `z` is related to `z'`. -/
theorem exists_isConnecting_right (he : CochainExact ι κ) (z' : continuousCohomology n Z) :
    ∃ z : continuousCohomology (n + 1) X, IsConnecting ι κ z' z := by
  obtain ⟨c', rfl⟩ := (TopRep.homogeneousCochains Z).homologyπ_surjective n z'
  obtain ⟨ℓ, x, hκ, hd⟩ := he.exists_lift _ (HomologicalComplex.d_iCycles_apply _ _ c')
  obtain ⟨c, hc⟩ := exists_iCycles_eq x (he.d_eq_zero hd)
  exact ⟨π X (n + 1) c, c', c, ℓ, rfl, rfl, hκ, by rw [hd, hc]⟩

/-- The connecting relation is natural for compatible pairs. -/
theorem IsConnecting.map {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X' Y' Z' : TopRep.{0} k H} {ι' : X' ⟶ Y'} {κ' : Y' ⟶ Z'} (φ : H →ₜ* G)
    (α : TopRep.res (φ : H →* G) X ⟶ X') (β : TopRep.res (φ : H →* G) Y ⟶ Y')
    (γ : TopRep.res (φ : H →* G) Z ⟶ Z')
    (hαβ : ∀ x : X.V, β.hom (ι.hom x) = ι'.hom (α.hom x))
    (hβγ : ∀ y : Y.V, γ.hom (κ.hom y) = κ'.hom (β.hom y))
    {z' : continuousCohomology n Z} {z : continuousCohomology (n + 1) X}
    (h : IsConnecting ι κ z' z) :
    IsConnecting ι' κ' (ContinuousCohomology.map φ γ n z')
      (ContinuousCohomology.map φ α (n + 1) z) := by
  obtain ⟨c', c, ℓ, rfl, rfl, hκ, hd⟩ := h
  refine ⟨cocyclesMap φ γ n c', cocyclesMap φ α (n + 1) c, (cochainsMap φ β).f n ℓ, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.ContinuousCohomology.map_π_apply]
  · rw [TauCeti.ContinuousCohomology.map_π_apply]
  · rw [← cochainsMap_comm φ κ κ' β γ hβγ, hκ,
      TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply]
  · rw [d_cochainsMap_apply, hd, TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply,
      cochainsMap_comm φ ι ι' α β hαβ]

/-- **The connecting relation and cup products.** Let pairings of `W` with `X`, `Y` and `Z` be
compatible with `X → Y → Z` and `X₁ → Y₁ → Z₁`. If `z'` and `z` are related and `w ∈ Hᵐ(G, W)`, then
`w ⌣ z'` and `(-1)ᵐ • (w ⌣ z)` are. -/
theorem IsConnecting.cup {W X₁ Y₁ Z₁ : TopRep.{0} k G} {ι₁ : X₁ ⟶ Y₁} {κ₁ : Y₁ ⟶ Z₁}
    (P : TopPairing W X X₁) (P' : TopPairing W Y Y₁) (P'' : TopPairing W Z Z₁)
    (hι : ∀ w x, ι₁.hom (P.bil w x) = P'.bil w (ι.hom x))
    (hκ : ∀ w y, κ₁.hom (P'.bil w y) = P''.bil w (κ.hom y)) (m : ℕ)
    (w : continuousCohomology m W)
    {z' : continuousCohomology n Z} {z : continuousCohomology (n + 1) X}
    (h : IsConnecting ι κ z' z) :
    IsConnecting ι₁ κ₁ (P''.cup m n w z') ((-1 : k) ^ m • P.cup m (n + 1) w z) := by
  obtain ⟨c', c, ℓ, rfl, rfl, hκℓ, hd⟩ := h
  obtain ⟨ω, rfl⟩ := (TopRep.homogeneousCochains W).homologyπ_surjective m w
  refine ⟨P''.cupCocycles m n ω c', (-1 : k) ^ m • P.cupCocycles m (n + 1) ω c,
    P'.cupCochain m n ((TopRep.homogeneousCochains W).iCycles m ω) ℓ, ?_, ?_, ?_, ?_⟩
  · rw [TopPairing.cup_π]
  · rw [TopPairing.cup_π]
    exact _root_.map_smul _ _ _
  · rw [TopPairing.iCycles_cupCocycles, P'.cupCochain_cochainsMap P'' (ContinuousMonoidHom.id G)
      (𝟙 W) κ κ₁ hκ, cochainsMap_id_id_apply, hκℓ]
  · have hl := P'.cupCochain_leibniz m n ((TopRep.homogeneousCochains W).iCycles m ω) ℓ
    rw [HomologicalComplex.d_iCycles_apply, LinearMap.map_zero₂, _root_.map_zero, zero_add, hd]
      at hl
    refine hl.trans ?_
    change _ = (cochainsMap (X := X₁) (ContinuousMonoidHom.id G) ι₁).f (m + (n + 1))
      ((TopRep.homogeneousCochains X₁).iCycles (m + (n + 1))
        ((-1 : k) ^ m • P.cupCocycles m (n + 1) ω c))
    rw [_root_.map_smul, _root_.map_smul, TopPairing.iCycles_cupCocycles,
      P.cupCochain_cochainsMap P' (ContinuousMonoidHom.id G) (𝟙 W) ι ι₁ hι, cochainsMap_id_id_apply]

end Relation

end SectionConjecture.Foundations
