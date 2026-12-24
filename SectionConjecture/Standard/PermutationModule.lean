import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.GroupTheory.Index

/-!
# Permutation modules and Shapiro's lemma for continuous cohomology

For a topological group `G`, a subgroup `H` and a topological `R`-module `A`, the permutation
module `A[G/H]` is the module of functions `G ⧸ H → A` with `(g • φ)(x) = φ(g⁻¹ • x)`
(`permRep`). For `H` of finite index it is the module induced, and coinduced, from the trivial
module `A` of `H`. It comes with
* `permRep.sum : A[G/H] → A`, the pushforward to the point, `φ ↦ ∑ₓ φ x`;
* `permRep.const : A → A[G/H]`, the constant functions;
* `permRep.evalBase : A[G/H] → A`, evaluation at the coset `H`, which is `H`-equivariant.

Shapiro's lemma (`bijective_shapiroMap`) says that restriction to `H` followed by `evalBase`
is an isomorphism `Hⁿ(G, A[G/H]) ≅ Hⁿ(H, A)` for `H` open of finite index.

The draft uses these modules in §5 (`splitglobal.tex` l.132–154, eq:metrogeo, and l.314–322,
eq:index): the specialization of the completed group ring to the cover `C_n` is the permutation
module `ℤ_p[T_n]` of the subgroup of `Π` fixing the origin of `T_n`.

Searched Mathlib and TauCeti. Mathlib has the coinduced module `coind₁` of the standard
resolution only. TauCeti proves Shapiro's lemma for discrete coefficients
(`TauCeti/RepresentationTheory/Homological/ContCohomology/Shapiro/AllDegrees.lean`) by dimension
shifting, which needs discrete modules; here `A` is any topological module.

## Proof

Mathlib's cochains are the `G`-invariants of the levels `C(G, C(G, …, C(G, A)))` of the standard
resolution. Shapiro's map factors as
* `Shapiro.evalChain`: evaluation at the coset `H`, from the `G`-invariant cochains with values in
  `A[G/H]` to the `H`-invariant cochains on `G` with values in `A`. It is an isomorphism of
  complexes (Frobenius reciprocity), with inverse `Ψ ↦ ∑_c c.out • Ψ` placed at the coset `c`
  (`Shapiro.frob`); this uses that `G ⧸ H` is finite.
* `Shapiro.resChain`: restriction of the variables from `G` to `H`. Since `H` is open, there is a
  continuous retraction `r : G → H` with `r (h g) = h r g` (`Shapiro.exists_retraction`).
  Precomposition with `r` (`Shapiro.spreadChain`) is a right inverse of restriction, and the
  other composite is homotopic to the identity through the prism homotopy
  `k F (x₀, …, xₘ₋₁) = ∑ᵢ (-1)ⁱ F (x₀, …, xᵢ, r xᵢ, …, r xₘ₋₁)` (`Shapiro.homotopy`), which is
  continuous because `G` is locally compact. So restriction is an isomorphism in cohomology.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory ContRepresentation

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (A : Type) [AddCommGroup A] [Module R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousSMul R A]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action of `G` on functions on `G ⧸ H`: `(g • φ)(x) = φ(g⁻¹ • x)`. -/
def permAction (H : Subgroup G) : G →* ((G ⧸ H → A) →L[R] (G ⧸ H → A)) where
  toFun g := ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (g⁻¹ • x)
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp [mul_smul]

omit [TopologicalSpace R] [IsTopologicalRing R] [ContinuousSMul R A] [TopologicalSpace G]
  [IsTopologicalGroup G] in
@[simp]
theorem permAction_apply (H : Subgroup G) (g : G) (φ : G ⧸ H → A) (x : G ⧸ H) :
    permAction R A H g φ x = φ (g⁻¹ • x) :=
  rfl

/-- **The permutation module** `A[G/H]`: functions `G ⧸ H → A`, with `G` acting by
`(g • φ)(x) = φ(g⁻¹ • x)`. -/
abbrev permRep (H : Subgroup G) : TopRep R G :=
  TopRep.of (ContRepresentation.ofMonoidHom (permAction R A H))

/-- The trivial representation of `G` on `A`. -/
abbrev trivialRep (G : Type) [Group G] : TopRep R G :=
  TopRep.of (ContRepresentation.trivial R G A)

namespace permRep

variable {R A}

/-- **The pushforward to the point** `A[G/H] → A`, `φ ↦ ∑ₓ φ x`, for `H` of finite index. -/
def sum (H : Subgroup G) [H.FiniteIndex] : permRep R A H ⟶ trivialRep R A G :=
  letI := Fintype.ofFinite (G ⧸ H)
  TopRep.ofHom
    { toContinuousLinearMap := ∑ x : G ⧸ H, ContinuousLinearMap.proj x
      isIntertwining' := fun g ↦ by
        ext φ
        simp only [ContinuousLinearMap.comp_apply, sum_apply,
          ContinuousLinearMap.proj_apply, ContRepresentation.trivial_apply]
        change ∑ x : G ⧸ H, φ (g⁻¹ • x) = ∑ x : G ⧸ H, φ x
        exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ ↦ rfl }

/-- **The constant functions** `A → A[G/H]`. -/
def const (H : Subgroup G) : trivialRep R A G ⟶ permRep R A H :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id R A
      isIntertwining' := fun g ↦ by
        ext a x
        rfl }

/-- `H` as a topological group, with its inclusion. -/
abbrev subtypeHom (H : Subgroup G) : H →ₜ* G :=
  ⟨H.subtype, continuous_subtype_val⟩

/-- **Evaluation at the coset `H`**, `A[G/H] → A`, which is `H`-equivariant. Composed with
restriction to `H` it gives Shapiro's map. -/
def evalBase (H : Subgroup G) :
    TopRep.res (subtypeHom H : H →* G) (permRep R A H) ⟶ trivialRep R A H :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.proj ((1 : G) : G ⧸ H)
      isIntertwining' := fun h ↦ by
        ext φ
        change φ ((h : G)⁻¹ • ((1 : G) : G ⧸ H)) = φ ((1 : G) : G ⧸ H)
        congr 1
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, inv_inv, mul_one]
        exact h.2 }

end permRep

/-- **Shapiro's map** `Hⁿ(G, A[G/H]) → Hⁿ(H, A)`: restriction to `H` followed by evaluation at
the coset `H`. -/
abbrev shapiroMap (H : Subgroup G) (n : ℕ) :
    continuousCohomology n (permRep R A H) ⟶ continuousCohomology n (trivialRep R A H) :=
  ContinuousCohomology.map (permRep.subtypeHom H) (permRep.evalBase H) n

namespace Shapiro

open TopRep

section Generic

variable {R : Type} [CommRing R] [TopologicalSpace R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action on a successor level of the resolution, at a point. -/
theorem resolutionX_succ_ρ_apply (X : TopRep R G) (n : ℕ) (g : G)
    (F : (resolutionX X (n + 1)).V) (x : G) :
    ((resolutionX X (n + 1)).ρ g F) x = (resolutionX X n).ρ g (F (g⁻¹ * x)) :=
  rfl

/-- The successor differential of the resolution, at a point: `(d F) x = F - d (F x)`. -/
theorem d_succ_apply (X : TopRep R G) (n : ℕ) (F : (resolutionX X (n + 1)).V) (x : G) :
    ((d X (n + 1)).hom F) x = F - (d X n).hom (F x) :=
  rfl

/-- The first differential of the resolution is the constant map. -/
theorem d_zero_apply (X : TopRep R G) (v : X.V) (x : G) : ((d X 0).hom v) x = v :=
  rfl

/-- Postcomposition with a continuous linear map `f : X → Y` at the bottom of every level of the
resolution. It ignores the actions; it is equivariant for those `g` that `f` intertwines. -/
def lift {X Y : TopRep R G} (f : X.V →L[R] Y.V) :
    (m : ℕ) → (resolutionX X m).V →L[R] (resolutionX Y m).V
  | 0 => f
  | m + 1 => ContinuousLinearMap.compLeftContinuous R G (lift f m)

variable {X Y : TopRep R G}

/-- `lift f` on a successor level, at a point. -/
theorem lift_succ_apply (f : X.V →L[R] Y.V) (m : ℕ) (F : (resolutionX X (m + 1)).V) (x : G) :
    lift f (m + 1) F x = lift f m (F x) :=
  rfl

/-- `lift f` intertwines the actions of `g` on the resolutions when `f` does, in the twisted
form `f ∘ g = g ∘ f'`. -/
theorem lift_comm (g : G) {f f' : X.V →L[R] Y.V} (h : ∀ v, f (X.ρ g v) = Y.ρ g (f' v)) :
    ∀ m v, lift f m ((resolutionX X m).ρ g v) = (resolutionX Y m).ρ g (lift f' m v)
  | 0, v => h v
  | m + 1, F => ContinuousMap.ext fun x => by
    rw [lift_succ_apply, resolutionX_succ_ρ_apply, resolutionX_succ_ρ_apply, lift_succ_apply]
    exact lift_comm g h m _

/-- `lift f` commutes with the differentials. -/
theorem lift_d (f : X.V →L[R] Y.V) :
    ∀ m v, lift f (m + 1) ((d X m).hom v) = (d Y m).hom (lift f m v)
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun x => by
    rw [lift_succ_apply, d_succ_apply, d_succ_apply, map_sub, lift_d f m, lift_succ_apply]

/-- `lift` is compatible with composition. -/
theorem lift_comp {Z : TopRep R G} (f : Y.V →L[R] Z.V) (f' : X.V →L[R] Y.V) :
    ∀ m v, lift (f ∘L f') m v = lift f m (lift f' m v)
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun x => lift_comp f f' m (F x)

/-- `lift` of the identity is the identity. -/
theorem lift_id : ∀ m v, lift (ContinuousLinearMap.id R X.V) m v = v
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun x => lift_id m (F x)

/-- `lift` of zero is zero. -/
theorem lift_zero : ∀ m v, lift (0 : X.V →L[R] Y.V) m v = 0
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun x => lift_zero m (F x)

/-- `lift` is additive in the map. -/
theorem lift_sum {ι : Type} (s : Finset ι) (f : ι → X.V →L[R] Y.V) :
    ∀ m v, lift (∑ i ∈ s, f i) m v = ∑ i ∈ s, lift (f i) m v
  | 0, v => by simp [lift]
  | m + 1, F => ContinuousMap.ext fun x => by
    rw [lift_succ_apply, lift_sum s f m]
    exact (ContinuousMap.sum_apply s (fun i ↦ lift (f i) (m + 1) F) x).symm

section Restriction

variable {H : Subgroup G}

/-- `H` as a topological group, with its inclusion. -/
abbrev ι (H : Subgroup G) : H →ₜ* G :=
  ⟨H.subtype, continuous_subtype_val⟩

variable (r : C(G, H)) (hr : ∀ (h : H) (g : G), r (h * g) = h * r g)
  (hr1 : ∀ h : H, r h = h)

/-- Precomposition with a continuous retraction `r : G → H` at every level, from the resolution
of `res X` over `H` to the resolution of `X` over `G`. -/
def spread (X : TopRep R G) : (m : ℕ) → (resolutionX (res (ι H : H →* G) X) m).V →L[R]
    (resolutionX X m).V
  | 0 => ContinuousLinearMap.id R X.V
  | m + 1 => (ContinuousLinearMap.compLeftContinuous R G (spread X m)).comp
      (ContinuousMap.compCLM R _ r)

variable {X : TopRep R G}

/-- `spread r` on a successor level, at a point: `spread F x = spread (F (r x))`. -/
theorem spread_succ_apply (m : ℕ) (F : (resolutionX (res (ι H : H →* G) X) (m + 1)).V) (x : G) :
    spread r X (m + 1) F x = spread r X m (F (r x)) :=
  rfl

include hr in
/-- `spread r` is `H`-equivariant, since `r (h g) = h r g`. -/
theorem spread_comm : ∀ m (h : H) v, spread r X m ((resolutionX (res (ι H : H →* G) X) m).ρ h v) =
    (resolutionX X m).ρ h (spread r X m v)
  | 0, _, _ => rfl
  | m + 1, h, F => ContinuousMap.ext fun x => by
    rw [spread_succ_apply, resolutionX_succ_ρ_apply, resolutionX_succ_ρ_apply, spread_succ_apply,
      spread_comm m]
    congr 3
    have := hr h⁻¹ x
    simpa using this.symm

/-- `spread r` commutes with the differentials. -/
theorem spread_d : ∀ m v, spread r X (m + 1) ((d (res (ι H : H →* G) X) m).hom v) =
    (d X m).hom (spread r X m v)
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun x => by
    rw [spread_succ_apply, d_succ_apply, d_succ_apply, map_sub, spread_d m, spread_succ_apply]

/-- Restriction of the levels of the resolution from `G` to `H`. -/
abbrev resMap (H : Subgroup G) (X : TopRep R G) (m : ℕ) :
    res (ι H : H →* G) (resolutionX X m) ⟶ resolutionX (res (ι H : H →* G) X) m :=
  ContinuousCohomology.resolutionMap (ι H) (𝟙 _) m

/-- Restriction on a successor level, at a point. -/
theorem resMap_succ_apply (m : ℕ) (F : (resolutionX X (m + 1)).V) (h : H) :
    (resMap H X (m + 1)).hom F h = (resMap H X m).hom (F h) :=
  rfl

include hr1 in
/-- Restriction after `spread r` is the identity, since `r h = h` on `H`. -/
theorem resMap_spread : ∀ m v, (resMap H X m).hom (spread r X m v) = v
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun h => by
    rw [resMap_succ_apply, spread_succ_apply, resMap_spread m, hr1]

/-- Restriction commutes with the differentials. -/
theorem resMap_d (m : ℕ) (v : (resolutionX X m).V) :
    (resMap H X (m + 1)).hom ((d X m).hom v) = (d _ m).hom ((resMap H X m).hom v) :=
  (ConcreteCategory.congr_hom
    (ContinuousCohomology.resolutionMap_comp_d (ι H) (𝟙 (res (ι H : H →* G) X)) m) v).symm

/-- Restriction to `H` followed by precomposition with `r`, at every level: the map
`F ↦ F ∘ (ι ∘ r, …, ι ∘ r)`. -/
def retract (X : TopRep R G) (m : ℕ) : (resolutionX X m).V →L[R] (resolutionX X m).V :=
  (spread r X m).comp (resMap H X m).hom.toContinuousLinearMap

/-- `retract r` is the identity on the bottom level. -/
theorem retract_zero_apply (v : X.V) : retract r X 0 v = v :=
  rfl

/-- `retract r` on a successor level, at a point. -/
theorem retract_succ_apply (m : ℕ) (F : (resolutionX X (m + 1)).V) (x : G) :
    retract r X (m + 1) F x = retract r X m (F (r x)) :=
  rfl

/-- `retract r` commutes with the differentials. -/
theorem retract_d (m : ℕ) (v : (resolutionX X m).V) :
    retract r X (m + 1) ((d X m).hom v) = (d X m).hom (retract r X m v) := by
  rw [retract, ContinuousLinearMap.comp_apply, ContIntertwiningMap.toContinuousLinearMap_apply,
    resMap_d, spread_d]
  rfl

include hr in
/-- `retract r` is `H`-equivariant. -/
theorem retract_comm (m : ℕ) (h : H) (v : (resolutionX X m).V) :
    retract r X m ((resolutionX X m).ρ h v) = (resolutionX X m).ρ h (retract r X m v) := by
  rw [retract, ContinuousLinearMap.comp_apply, ContIntertwiningMap.toContinuousLinearMap_apply]
  rw [show (resMap H X m).hom ((resolutionX X m).ρ h v) =
    (resolutionX (res (ι H : H →* G) X) m).ρ h ((resMap H X m).hom v) from
    hom_comm_apply (resMap H X m) h v, spread_comm r hr]
  rfl

end Restriction

section Homotopy

variable [LocallyCompactSpace G]

/-- The diagonal `C(G, C(G, Z)) → C(G, Z)`, `F ↦ (x ↦ F x x)`. -/
def diag (Z : Type*) [AddCommGroup Z] [Module R Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [ContinuousSMul R Z] : C(G, C(G, Z)) →L[R] C(G, Z) where
  toFun F := F.uncurry.comp ⟨fun x ↦ (x, x), by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMap.continuous_precomp _).comp ContinuousMap.continuous_uncurry

variable {H : Subgroup G} (r : C(G, H)) (hr : ∀ (h : H) (g : G), r (h * g) = h * r g)
  {X : TopRep R G}

/-- The homotopy between `retract r` and the identity:
`homotopyMap r F (x₀, …, xₘ₋₁) = ∑ᵢ (-1)ⁱ F (x₀, …, xᵢ, r xᵢ, …, r xₘ₋₁)`, defined recursively by
`homotopyMap r F x = retract r (F x) x - homotopyMap r (F x)`. -/
def homotopyMap (X : TopRep R G) : (m : ℕ) → (resolutionX X (m + 1)).V →L[R] (resolutionX X m).V
  | 0 => 0
  | m + 1 => (diag _).comp (ContinuousLinearMap.compLeftContinuous R G (retract r X (m + 1))) -
      ContinuousLinearMap.compLeftContinuous R G (homotopyMap X m)

/-- The homotopy vanishes in the lowest degree. -/
theorem homotopyMap_zero_apply (F : (resolutionX X 1).V) : homotopyMap r X 0 F = 0 :=
  rfl

/-- The recursion defining the homotopy, at a point. -/
theorem homotopyMap_succ_apply (m : ℕ) (F : (resolutionX X (m + 2)).V) (x : G) :
    homotopyMap r X (m + 1) F x = retract r X (m + 1) (F x) x - homotopyMap r X m (F x) :=
  rfl

include hr in
/-- The homotopy is `H`-equivariant. -/
theorem homotopyMap_comm (h : H) : ∀ m F, homotopyMap r X m ((resolutionX X (m + 1)).ρ h F) =
    (resolutionX X m).ρ h (homotopyMap r X m F)
  | 0, F => (map_zero _).symm
  | m + 1, F => ContinuousMap.ext fun x => by
    rw [homotopyMap_succ_apply, resolutionX_succ_ρ_apply, retract_comm r hr,
      resolutionX_succ_ρ_apply,
      homotopyMap_comm h m, resolutionX_succ_ρ_apply, homotopyMap_succ_apply, map_sub]

/-- **The homotopy identity** `retract r - 𝟙 = d k + k d` on the resolution. -/
theorem retract_sub_eq : ∀ m F, retract r X (m + 1) F - F =
    (d X m).hom (homotopyMap r X m F) + homotopyMap r X (m + 1) ((d X (m + 1)).hom F)
  | 0, F => ContinuousMap.ext fun x => by
    rw [ContinuousMap.sub_apply, ContinuousMap.add_apply, homotopyMap_zero_apply, map_zero,
      ContinuousMap.zero_apply, homotopyMap_succ_apply r 0 ((d X 1).hom F) x, d_succ_apply X 0 F x,
      map_sub (retract r X 1), retract_d r 0 (F x), ContinuousMap.sub_apply, d_zero_apply,
      retract_zero_apply,
      homotopyMap_zero_apply, sub_zero]
    exact (zero_add _).symm
  | m + 1, F => ContinuousMap.ext fun x => by
    have ih := retract_sub_eq m (F x)
    rw [ContinuousMap.sub_apply, ContinuousMap.add_apply,
      d_succ_apply X m (homotopyMap r X (m + 1) F) x,
      homotopyMap_succ_apply r m F x, homotopyMap_succ_apply r (m + 1) ((d X (m + 2)).hom F) x,
      d_succ_apply X (m + 1) F x, map_sub (retract r X (m + 2)), map_sub (homotopyMap r X (m + 1)),
      retract_d r (m + 1) (F x), ContinuousMap.sub_apply,
      d_succ_apply X m (retract r X (m + 1) (F x)) x,
      map_sub (d X m).hom]
    rw [← sub_eq_zero] at ih ⊢
    rw [← ih]
    abel

end Homotopy

section Complexes

/-- Morphisms of topological representations agree if they agree pointwise. -/
theorem hom_ext' {K : Type} [Group K] {A B : TopRep R K} {f g : A ⟶ B}
    (h : ∀ v, f.hom v = g.hom v) : f = g :=
  TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext h))

variable (H : Subgroup G) (X : TopRep R G)

/-- The resolution of `X` over `G`, restricted to `H`, shifted by one: its `H`-invariants are the
`H`-invariant cochains on `G`. -/
abbrev resComplex : CochainComplex (TopRep R H) ℕ :=
  CochainComplex.of (fun n ↦ res (ι H : H →* G) (resolutionX X (n + 1)))
    (fun n ↦ (resFunctor (ι H : H →* G)).map (d X (n + 1)))
    (fun n ↦ by rw [← Functor.map_comp, d_comp_d]; exact hom_ext' fun _ ↦ rfl)

/-- Restriction of cochains from `G` to `H`, as a map of complexes over `H`. -/
def resChain : resComplex H X ⟶ resolution' (res (ι H : H →* G) X) :=
  CochainComplex.ofHom (fun n ↦ resMap H X (n + 1)) fun n ↦ by
    simp only [CochainComplex.of_d, resolution'd_eq]
    exact ContinuousCohomology.resolutionMap_comp_d (ι H) (𝟙 _) (n + 1)

variable {H} (r : C(G, H)) (hr : ∀ (h : H) (g : G), r (h * g) = h * r g)
  (hr1 : ∀ h : H, r h = h)

/-- `spread r` as a morphism of representations of `H`. -/
def spreadHom (m : ℕ) :
    resolutionX (res (ι H : H →* G) X) m ⟶ res (ι H : H →* G) (resolutionX X m) :=
  ConcreteCategory.ofHom
    { toContinuousLinearMap := spread r X m
      isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun v ↦ spread_comm r hr m h v }

/-- Precomposition with `r`, as a map of complexes over `H`. -/
def spreadChain : resolution' (res (ι H : H →* G) X) ⟶ resComplex H X :=
  CochainComplex.ofHom (fun n ↦ spreadHom X r hr (n + 1)) fun n ↦ by
    simp only [CochainComplex.of_d, resolution'd_eq]
    exact hom_ext' fun v ↦ (spread_d r (n + 1) v).symm

include hr1 in
/-- Restriction after `spreadChain` is the identity. -/
theorem spreadChain_resChain : spreadChain X r hr ≫ resChain H X = 𝟙 _ := by
  ext n : 1
  exact hom_ext' fun v ↦ resMap_spread r hr1 (n + 1) v

variable [LocallyCompactSpace G]

/-- `homotopyMap r` as a morphism of representations of `H`. -/
def homotopyHom (m : ℕ) : res (ι H : H →* G) (resolutionX X (m + 1)) ⟶
    res (ι H : H →* G) (resolutionX X m) :=
  ConcreteCategory.ofHom
    { toContinuousLinearMap := homotopyMap r X m
      isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun F ↦ homotopyMap_comm r hr h m F }

/-- The homotopy `resChain ≫ spreadChain ≃ 𝟙`. -/
def homotopy : Homotopy (resChain H X ≫ spreadChain X r hr) (𝟙 _) where
  hom i j := if h : j + 1 = i then eqToHom (by subst h; rfl) ≫ homotopyHom X r hr (j + 1) else 0
  zero i j hij := by split_ifs with h; exacts [absurd h hij, rfl]
  comm i := by
    rcases i with _ | i
    · rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, add_zero, CochainComplex.of_d]
      refine hom_ext' fun v ↦ ?_
      have := retract_sub_eq r 0 v
      rw [homotopyMap_zero_apply, map_zero] at this
      exact sub_eq_iff_eq_add.mp (this.trans (zero_add _))
    · rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, CochainComplex.of_d]
      refine hom_ext' fun v ↦ ?_
      have := retract_sub_eq r (i + 1) v
      rw [add_comm ((d X (i + 1)).hom _)] at this
      exact sub_eq_iff_eq_add.mp this

include r hr hr1 in
/-- Restriction of `H`-invariant cochains from `G` to `H` is an isomorphism in cohomology. -/
theorem isIso_homologyMap_resChain (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (((invariantsFunctor R H).mapHomologicalComplex _).map (resChain H X)) n) := by
  refine ⟨HomologicalComplex.homologyMap
    (((invariantsFunctor R H).mapHomologicalComplex _).map (spreadChain X r hr)) n, ?_, ?_⟩
  · rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp,
      ((invariantsFunctor R H).mapHomotopy (homotopy X r hr)).homologyMap_eq,
      CategoryTheory.Functor.map_id,
      HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, spreadChain_resChain X r hr hr1,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

end Complexes

/-- An open subgroup `H` has a continuous retraction `r : G → H` with `r (h g) = h r g`:
`r g = g t(g⁻¹ H) t(H)⁻¹` for any choice `t` of representatives of `G ⧸ H`. -/
theorem exists_retraction (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ r : C(G, H), (∀ (h : H) (g : G), r (h * g) = h * r g) ∧ ∀ h : H, r h = h := by
  have := QuotientGroup.discreteTopology hH
  have mem : ∀ g : G, g * Quotient.out ((g⁻¹ : G) : G ⧸ H) *
      (Quotient.out ((1 : G) : G ⧸ H))⁻¹ ∈ H := by
    intro g
    refine H.mul_mem ?_ (H.inv_mem ?_)
    · simpa using QuotientGroup.eq.mp (QuotientGroup.out_eq' ((g⁻¹ : G) : G ⧸ H)).symm
    · simpa using QuotientGroup.eq.mp (QuotientGroup.out_eq' ((1 : G) : G ⧸ H)).symm
  let r : C(G, H) := ⟨fun g ↦ ⟨_, mem g⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_id.mul (continuous_of_discreteTopology.comp
      (QuotientGroup.continuous_mk.comp continuous_inv))).mul continuous_const⟩
  have hr : ∀ (h : H) (g : G), r (h * g) = h * r g := by
    intro h g
    apply Subtype.ext
    have : ((((h : G) * g)⁻¹ : G) : G ⧸ H) = ((g⁻¹ : G) : G ⧸ H) :=
      QuotientGroup.eq.mpr (by simp [mul_assoc])
    change (h : G) * g * Quotient.out ((((h : G) * g)⁻¹ : G) : G ⧸ H) * _ = h * (g * _ * _)
    rw [this, mul_assoc, mul_assoc, mul_assoc]
  refine ⟨r, hr, fun h ↦ ?_⟩
  have h1 : r 1 = 1 := Subtype.ext (by simp [r])
  simpa [h1] using hr h 1

end Generic

end Shapiro

namespace Shapiro

open TopRep

variable {R A}

section Permutation

variable (R A) (H : Subgroup G)

/-- The inclusion of `A` into `A[G/H]` as the functions supported at the coset `c`. -/
def single [DecidableEq (G ⧸ H)] (c : G ⧸ H) :
    (trivialRep R A G).V →L[R] (permRep R A H).V :=
  ContinuousLinearMap.single R (fun _ : G ⧸ H ↦ A) c

/-- Evaluation `A[G/H] → A` at the coset `c`. -/
def proj (c : G ⧸ H) : (permRep R A H).V →L[R] (trivialRep R A G).V :=
  ContinuousLinearMap.proj (R := R) (φ := fun _ : G ⧸ H ↦ A) c

variable {R A H}

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Evaluation at a coset intertwines the actions of `G` up to translating the coset. -/
theorem proj_comm (g : G) (c : G ⧸ H) (φ : (permRep R A H).V) :
    proj R A H (g • c) ((permRep R A H).ρ g φ) = (trivialRep R A G).ρ g (proj R A H c φ) := by
  change φ (g⁻¹ • g • c) = φ c
  rw [inv_smul_smul]

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The inclusion at a coset intertwines the actions of `G` up to translating the coset. -/
theorem single_comm [DecidableEq (G ⧸ H)] (g : G) (c : G ⧸ H) (a : A) :
    single R A H (g • c) ((trivialRep R A G).ρ g a) = (permRep R A H).ρ g (single R A H c a) := by
  funext x
  change (Pi.single (g • c) a : G ⧸ H → A) x = (Pi.single c a : G ⧸ H → A) (g⁻¹ • x)
  simp only [Pi.single_apply, inv_smul_eq_iff]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Elements of `H` fix the coset `H`. -/
theorem smul_base (h : H) : (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simp

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The chosen representative of the coset `H` lies in `H`. -/
theorem out_base_mem : Quotient.out ((1 : G) : G ⧸ H) ∈ H := by
  simpa using QuotientGroup.eq.mp (QuotientGroup.out_eq' ((1 : G) : G ⧸ H)).symm

/-- Evaluation at the coset `H` at the bottom of every level of the resolution, as a morphism of
representations of `H`. -/
def liftHom (m : ℕ) : res (ι H : H →* G) (resolutionX (permRep R A H) m) ⟶
    res (ι H : H →* G) (resolutionX (trivialRep R A G) m) :=
  ConcreteCategory.ofHom
    { toContinuousLinearMap := lift (proj R A H ((1 : G) : G ⧸ H)) m
      isIntertwining' := fun h ↦ ContinuousLinearMap.ext fun v ↦ lift_comm (h : G)
        (fun φ ↦ by rw [← proj_comm, smul_base]) m v }

omit [IsTopologicalRing R] in
/-- **Restriction to `H` factors through `liftHom`.** -/
theorem resolutionMap_evalBase : ∀ m v,
    (ContinuousCohomology.resolutionMap (permRep.subtypeHom H) (permRep.evalBase H) m).hom v =
      (resMap H (trivialRep R A G) m).hom (lift (proj R A H ((1 : G) : G ⧸ H)) m v)
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun h ↦ resolutionMap_evalBase m (F h)

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Functor.mapHomologicalComplex in
/-- Evaluation at the coset `H`, from the `G`-invariant cochains with values in `A[G/H]` to the
`H`-invariant cochains on `G` with values in `A`. -/
def evalChain : homogeneousCochains (permRep R A H) ⟶
    ((invariantsFunctor R H).mapHomologicalComplex _).obj (resComplex H (trivialRep R A G)) where
  f n := invariantsResMap (ι H : H →* G) (liftHom (n + 1))
  comm' i j hij := by
    subst hij
    rw [homogeneousCochains.d_eq]
    simp only [CochainComplex.of_d]
    ext v : 2
    exact Subtype.ext (lift_d _ (i + 1) v.1).symm


omit [IsTopologicalRing R] in
/-- Shapiro's cochain map is evaluation at the coset `H` followed by restriction to `H`. -/
theorem cochainsMap_eq :
    ContinuousCohomology.cochainsMap (permRep.subtypeHom H) (permRep.evalBase (R := R) (A := A) H) =
      evalChain ≫ ((invariantsFunctor R H).mapHomologicalComplex _).map
        (resChain H (trivialRep R A G)) := by
  ext n v : 3
  exact Subtype.ext (resolutionMap_evalBase (n + 1) v.1)

variable [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]

/-- The inverse of `liftHom` on invariants: `Ψ ↦ ∑_c c.out • Ψ`, placed at the coset `c`. -/
def frob (m : ℕ) : (resolutionX (trivialRep R A G) m).V →L[R]
    (resolutionX (permRep R A H) m).V :=
  ∑ c : G ⧸ H,
    (lift (single R A H c) m).comp ((resolutionX (trivialRep R A G) m).ρ (Quotient.out c))

omit [IsTopologicalRing R] in
/-- `frob`, evaluated. -/
theorem frob_apply (m : ℕ) (v : (resolutionX (trivialRep R A G) m).V) :
    frob m v = ∑ c : G ⧸ H, lift (single R A H c) m
      ((resolutionX (trivialRep R A G) m).ρ (Quotient.out c) v) := by
  simp [frob, sum_apply]

omit [IsTopologicalRing R] in
/-- `frob` sends `H`-invariants to `G`-invariants. -/
theorem frob_mem (m : ℕ) {v : (resolutionX (trivialRep R A G) m).V}
    (hv : v ∈ (res (ι H : H →* G) (resolutionX (trivialRep R A G) m)).ρ.invariants) :
    frob m v ∈ (resolutionX (permRep R A H) m).ρ.invariants := fun g ↦ by
  rw [frob_apply, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm g)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [MulAction.toPerm_apply, ← lift_comm g (single_comm g c) m]
  congr 1
  have hc : ((g * Quotient.out c : G) : G ⧸ H) = g • c := by
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    exact (MulAction.Quotient.smul_mk H g _).symm
  have hmem : (Quotient.out (g • c))⁻¹ * (g * Quotient.out c) ∈ H :=
    QuotientGroup.eq.mp ((QuotientGroup.out_eq' _).trans hc.symm)
  have hρ : ∀ a b : G, (resolutionX (trivialRep R A G) m).ρ (a * b) v =
      (resolutionX (trivialRep R A G) m).ρ a ((resolutionX (trivialRep R A G) m).ρ b v) :=
    fun a b ↦ by rw [map_mul]; rfl
  rw [← hρ, show g * Quotient.out c = Quotient.out (g • c) * ((⟨_, hmem⟩ : H) : G) by simp, hρ]
  exact congrArg _ (hv ⟨_, hmem⟩)

omit [IsTopologicalRing R] in
/-- Evaluation at the coset `H` is a left inverse of `frob` on `H`-invariants. -/
theorem lift_frob (m : ℕ) {v : (resolutionX (trivialRep R A G) m).V}
    (hv : v ∈ (res (ι H : H →* G) (resolutionX (trivialRep R A G) m)).ρ.invariants) :
    lift (proj R A H ((1 : G) : G ⧸ H)) m (frob m v) = v := by
  rw [frob_apply, map_sum, Finset.sum_eq_single ((1 : G) : G ⧸ H)]
  · rw [← lift_comp, show proj R A H ((1 : G) : G ⧸ H) ∘L single R A H ((1 : G) : G ⧸ H) =
      ContinuousLinearMap.id R A from ContinuousLinearMap.ext fun a ↦ by simp [proj, single],
      lift_id]
    exact hv ⟨_, out_base_mem⟩
  · intro c _ hc
    rw [← lift_comp, show proj R A H ((1 : G) : G ⧸ H) ∘L single R A H c = 0 from
      ContinuousLinearMap.ext fun a ↦ by simp [proj, single, Ne.symm hc],
      lift_zero]
  · simp

omit [IsTopologicalRing R] in
/-- `frob` is a left inverse of evaluation at the coset `H` on `G`-invariants. -/
theorem frob_lift (m : ℕ) {σ : (resolutionX (permRep R A H) m).V}
    (hσ : σ ∈ (resolutionX (permRep R A H) m).ρ.invariants) :
    frob m (lift (proj R A H ((1 : G) : G ⧸ H)) m σ) = σ := by
  have h : ∀ c : G ⧸ H, (resolutionX (trivialRep R A G) m).ρ (Quotient.out c)
      (lift (proj R A H ((1 : G) : G ⧸ H)) m σ) = lift (proj R A H c) m σ := fun c ↦ by
    rw [← lift_comm _ (proj_comm (Quotient.out c) _) m σ, hσ, MulAction.Quotient.smul_mk,
      smul_eq_mul, mul_one, QuotientGroup.out_eq']
  simp_rw [frob_apply, h, ← lift_comp]
  rw [← lift_sum, show ∑ c : G ⧸ H, single R A H c ∘L proj R A H c = ContinuousLinearMap.id R _ from
    ContinuousLinearMap.ext fun φ ↦ funext fun x ↦ by simp [proj, single, Pi.single_apply],
    lift_id]

omit [IsTopologicalRing R] in
/-- Evaluation at the coset `H` is an isomorphism of complexes (Frobenius reciprocity). -/
theorem isIso_evalChain : IsIso (evalChain (R := R) (A := A) (H := H)) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n ↦ ?_
  refine ⟨TopModuleCat.ofHom ((frob (n + 1)).restrict fun v hv ↦ frob_mem (n + 1) hv), ?_, ?_⟩
  · ext σ : 2
    exact Subtype.ext (frob_lift (n + 1) σ.2)
  · ext v : 2
    exact Subtype.ext (lift_frob (n + 1) v.2)

end Permutation

end Shapiro

/-- **Standard result.** Shapiro's lemma: for an open subgroup `H` of finite index in a
profinite group `G` and a topological module `A`, restriction to `H` followed by evaluation at
the coset `H` is an isomorphism `Hⁿ(G, A[G/H]) ≅ Hⁿ(H, A)` of continuous cohomology. Since
`G ⧸ H` is finite and discrete, `A[G/H]` is the coinduced module of continuous maps
`f : G → A` with `f (h g) = f g`, and the proof for discrete modules applies to continuous
cochains. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Proposition 1.6.4; for continuous cochains and topological modules, J. Tate,
*Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2.

TauCeti proves this for discrete coefficients (`ContCohomology/Shapiro/AllDegrees.lean`,
`isIso_shapiroMap`) by dimension shifting, which needs discrete modules; the proof here works
directly on continuous cochains (see the module docstring). -/
theorem bijective_shapiroMap [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) [H.FiniteIndex]
    (n : ℕ) : Function.Bijective (shapiroMap R A H n) := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨r, hr, hr1⟩ := Shapiro.exists_retraction H hH
  have : IsIso (shapiroMap R A H n) := by
    have := Shapiro.isIso_evalChain (R := R) (A := A) (H := H)
    have := Shapiro.isIso_homologyMap_resChain (trivialRep R A G) r hr hr1 n
    change IsIso (HomologicalComplex.homologyMap (ContinuousCohomology.cochainsMap
      (permRep.subtypeHom H) (permRep.evalBase H)) n)
    rw [Shapiro.cochainsMap_eq]
    have key : IsIso (HomologicalComplex.homologyMap Shapiro.evalChain n ≫
        HomologicalComplex.homologyMap (((TopRep.invariantsFunctor R H).mapHomologicalComplex _).map
          (Shapiro.resChain H (trivialRep R A G))) n) := inferInstance
    rw [← HomologicalComplex.homologyMap_comp] at key
    exact key
  exact ConcreteCategory.bijective_of_isIso _

end SectionConjecture.Standard

end
