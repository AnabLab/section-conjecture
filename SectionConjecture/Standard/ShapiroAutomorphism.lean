import SectionConjecture.Standard.PermutationModule
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Shapiro's lemma and the trace are natural for automorphisms

Let `H` be a subgroup of finite index of a topological group `G`, and `β : G → G` a continuous
homomorphism with `β(H) ⊆ H`. Then `β` permutes `G ⧸ H` (`permQuotMap`), pulling back functions
on `G ⧸ H` gives a compatible pair `(β, permRep.pullback)` on the permutation module `A[G/H]`, and
* Shapiro's map `Hⁿ(G, A[G/H]) → Hⁿ(H, A)` takes it to the map induced by the restriction of `β`
  to `H` (`shapiroMap_map_pullback`);
* the trace `A[G/H] → A` takes it to the map induced by `β` on `Hⁿ(G, A)`, when `β` is onto
  (`map_pullback_comp_coeffMap_sum`).

So when the trace is injective on `Hⁿ` (corestriction, under Shapiro), an automorphism that acts on
`Hⁿ(G, A)` by a scalar acts by the same scalar on `Hⁿ(H, A)` (`map_restrictSubgroupHom_eq_smul`).
This is the naturality of corestriction (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., Springer, 2008, Ch. I, §5).
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {A : Type} [AddCommGroup A] [Module R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousSMul R A]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map `G ⧸ H → G ⧸ H`, `gH ↦ β(g)H`, induced by `β : G → G` with `β(H) ⊆ H`. -/
def permQuotMap (β : G →* G) (H : Subgroup G) (hβ : ∀ h ∈ H, β h ∈ H) : G ⧸ H → G ⧸ H :=
  Quotient.map' β fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]
    exact hβ _ hab

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `β̄ (gH) = β(g)H`. -/
theorem permQuotMap_mk (β : G →* G) (H : Subgroup G) (hβ : ∀ h ∈ H, β h ∈ H) (a : G) :
    permQuotMap β H hβ (a : G ⧸ H) = (β a : G ⧸ H) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `β̄` is equivariant along `β`. -/
theorem permQuotMap_smul (β : G →* G) (H : Subgroup G) (hβ : ∀ h ∈ H, β h ∈ H) (g : G)
    (x : G ⧸ H) : permQuotMap β H hβ (g • x) = β g • permQuotMap β H hβ x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    change ((β (g * a) : G) : G ⧸ H) = ((β g * β a : G) : G ⧸ H)
    rw [map_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- For `β` onto and `H` of finite index, `β̄` is a bijection of `G ⧸ H`. -/
theorem permQuotMap_bijective (β : G →* G) (H : Subgroup G)
    (hβ : ∀ h ∈ H, β h ∈ H) [H.FiniteIndex] (hs : Function.Surjective β) :
    Function.Bijective (permQuotMap β H hβ) := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hsurj : Function.Surjective (permQuotMap β H hβ) := fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H b =>
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨a, rfl⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

variable (R A) in
/-- **The pullback** `A[G/H] → A[G/H]`, `ψ ↦ ψ ∘ β̄`, along the map `β̄ : G ⧸ H → G ⧸ H` induced by
`β : G → G` with `β(H) ⊆ H`. It intertwines the action twisted by `β` with the given one. -/
def permRep.pullback (β : G →ₜ* G) (H : Subgroup G) (hβ : ∀ h ∈ H, β h ∈ H) :
    TopRep.res (β : G →* G) (permRep R A H) ⟶ permRep R A H :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x ↦
        ContinuousLinearMap.proj (permQuotMap (β : G →* G) H hβ x)
      isIntertwining' := fun g ↦ by
        ext ψ x
        change ψ ((β g)⁻¹ • permQuotMap _ H hβ x) = ψ (permQuotMap _ H hβ (g⁻¹ • x))
        rw [permQuotMap_smul, map_inv]
        rfl }

/-- The restriction `H → H` of `β : G → G` with `β(H) ⊆ H`. -/
def restrictSubgroupHom (β : G →ₜ* G) (H : Subgroup G) (hβ : ∀ h ∈ H, β h ∈ H) : H →ₜ* H where
  toFun h := ⟨β (h : G), hβ (h : G) h.2⟩
  map_one' := Subtype.ext (map_one β)
  map_mul' a b := Subtype.ext (map_mul β (a : G) (b : G))
  continuous_toFun := (β.continuous.comp continuous_subtype_val).subtype_mk _

variable (R A) in
/-- The identity of `A`, as a map from the trivial representation twisted by `γ` to itself. -/
def trivialResId {H : Type} [Group H] [TopologicalSpace H] (γ : H →* H) :
    TopRep.res γ (trivialRep R A H) ⟶ trivialRep R A H :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id R A
      isIntertwining' := fun _ ↦ rfl }

omit [IsTopologicalRing R] in
/-- **Shapiro's map is natural for automorphisms**: for `β : G → G` with `β(H) ⊆ H`, Shapiro's map
`Hⁿ(G, A[G/H]) → Hⁿ(H, A)` takes the map induced by `β` and the pullback of functions on `G ⧸ H`
to the map induced by the restriction of `β` to `H`. -/
theorem shapiroMap_map_pullback (β : G →ₜ* G) (H : Subgroup G) (hβ : ∀ h ∈ H, β h ∈ H)
    (n : ℕ) :
    ContinuousCohomology.map β (permRep.pullback R A β H hβ) n ≫ shapiroMap R A H n =
      shapiroMap R A H n ≫
        ContinuousCohomology.map (restrictSubgroupHom β H hβ) (trivialResId R A _) n := by
  rw [shapiroMap, ← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]
  refine TauCeti.ContinuousCohomology.map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl)
    (heq_of_eq ?_) n
  refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun ψ ↦ ?_))
  change ψ ((β 1 : G) : G ⧸ H) = ψ ((1 : G) : G ⧸ H)
  rw [map_one]

omit [IsTopologicalRing R] in
/-- **The trace is natural for automorphisms**: for `β : G → G` surjective with `β(H) ⊆ H`, the
pushforward `A[G/H] → A` takes the map induced by `β` and the pullback of functions on `G ⧸ H` to
the map induced by `β` on `Hⁿ(G, A)`. -/
theorem map_pullback_comp_coeffMap_sum (β : G →ₜ* G) (hs : Function.Surjective β)
    (H : Subgroup G) (hβ : ∀ h ∈ H, β h ∈ H) [H.FiniteIndex] (n : ℕ) :
    ContinuousCohomology.map β (permRep.pullback R A β H hβ) n ≫
        TauCeti.ContinuousCohomology.coeffMap (permRep.sum H) n =
      TauCeti.ContinuousCohomology.coeffMap (permRep.sum H) n ≫
        ContinuousCohomology.map β (trivialResId R A _) n := by
  refine TauCeti.ContinuousCohomology.map_comp_coeffMap β _ _ _ _ ?_ n
  let := Fintype.ofFinite (G ⧸ H)
  refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun ψ ↦ ?_))
  change (∑ x : G ⧸ H, ContinuousLinearMap.proj x : (G ⧸ H → A) →L[R] A) ψ =
    (∑ x : G ⧸ H, ContinuousLinearMap.proj x : (G ⧸ H → A) →L[R] A)
      (fun y ↦ ψ (permQuotMap (β : G →* G) H hβ y))
  simp only [_root_.sum_apply, ContinuousLinearMap.proj_apply]
  exact (Fintype.sum_bijective _ (permQuotMap_bijective (β : G →* G) H hβ hs) _ _
    fun _ ↦ rfl).symm

/-- **An automorphism acting by a scalar on `Hⁿ(G, A)` acts by the same scalar on `Hⁿ(H, A)`**,
for `H` open of finite index with `β(H) ⊆ H`, when the trace `Hⁿ(G, A[G/H]) → Hⁿ(G, A)` is
injective (corestriction, under Shapiro's lemma). -/
theorem map_restrictSubgroupHom_eq_smul [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (β : G →ₜ* G) (hs : Function.Surjective β) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (hβ : ∀ h ∈ H, β h ∈ H) [H.FiniteIndex] (n : ℕ)
    (hsum : Function.Injective (TauCeti.ContinuousCohomology.coeffMap
      (permRep.sum (R := R) (A := A) H) n).hom)
    (c : R) (hc : ∀ z, (ContinuousCohomology.map β (trivialResId R A _) n).hom z = c • z)
    (x : continuousCohomology n (trivialRep R A H)) :
    (ContinuousCohomology.map (restrictSubgroupHom β H hβ) (trivialResId R A _) n).hom x =
      c • x := by
  obtain ⟨w, rfl⟩ := (bijective_shapiroMap R A H hH n).2 x
  have h1 := ConcreteCategory.congr_hom (shapiroMap_map_pullback (R := R) (A := A) β H hβ n) w
  have h2 := ConcreteCategory.congr_hom
    (map_pullback_comp_coeffMap_sum (R := R) (A := A) β hs H hβ n) w
  simp only [ConcreteCategory.comp_apply] at h1 h2
  have h3 : (ContinuousCohomology.map β (permRep.pullback R A β H hβ) n).hom w = c • w := by
    apply hsum
    change (TauCeti.ContinuousCohomology.coeffMap (permRep.sum H) n)
      ((ContinuousCohomology.map β (permRep.pullback R A β H hβ) n) w) = _
    rw [h2, map_smul]
    exact hc _
  change (ContinuousCohomology.map (restrictSubgroupHom β H hβ) (trivialResId R A _) n)
    ((shapiroMap R A H n) w) = c • (shapiroMap R A H n) w
  rw [← h1]
  change (shapiroMap R A H n).hom ((ContinuousCohomology.map β (permRep.pullback R A β H hβ) n).hom
    w) = _
  rw [h3, map_smul]


end SectionConjecture.Standard
