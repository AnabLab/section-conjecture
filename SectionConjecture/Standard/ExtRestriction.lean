import SectionConjecture.Standard.DiscreteExt

/-!
# Restriction of `Ext` groups of discrete modules along compatible pairs

Let `φ : H → G` be a continuous homomorphism of topological groups, `M` a discrete `G`-module, `N` a
discrete `H`-module and `f : M → N` an additive map with `f (φ h • m) = h • f m`. For every
discrete `G`-module `A` the exact functor `res φ` and `f` induce maps
`extRes φ A f : Extʳ_G(A, M) → Extʳ_H(res φ A, N)`. This file defines them and proves that they are
compatible with composition, with Yoneda products and with connecting maps.
-/

namespace SectionConjecture.Standard

open CategoryTheory Limits Abelian TauCeti TauCeti.ContCohomology

namespace DiscreteMod

section Defs

variable {G H D : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
  [DistribMulAction G M'] [ContinuousSMul G M']
  {N : Type} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction H N] [ContinuousSMul H N]
  {N' : Type} [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
  [DistribMulAction H N'] [ContinuousSMul H N']
  {P : Type} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P]
  [DistribMulAction D P] [ContinuousSMul D P]

/-- The map `Extʳ_G(A, M) → Extʳ_H(res φ A, N)` given by a compatible pair `(φ, f)`: the exact
functor `res φ` followed by `f`. -/
noncomputable def extRes (φ : H →ₜ* G) (A : DiscreteMod G) (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (r : ℕ) :
    Ext A (of G M) r →+ Ext ((res φ).obj A) (of H N) r :=
  ((Ext.mk₀ (resOfHom φ f hf)).postcomp ((res φ).obj A) (add_zero r)).comp
    ((res φ).mapExtAddHom A (of G M) r)

theorem extRes_apply (φ : H →ₜ* G) (A : DiscreteMod G) (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) {r : ℕ} (e : Ext A (of G M) r) :
    extRes φ A f hf r e =
      (e.mapExactFunctor (res φ)).comp (Ext.mk₀ (resOfHom φ f hf)) (add_zero r) := rfl

theorem extRes_mk₀ (φ : H →ₜ* G) (A : DiscreteMod G) (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (g : A ⟶ of G M) :
    extRes φ A f hf 0 (Ext.mk₀ g) = Ext.mk₀ ((res φ).map g ≫ resOfHom φ f hf) := by
  rw [extRes_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- `extRes` carries a Yoneda product to the product with the restriction of the first factor. -/
theorem extRes_comp (φ : H →ₜ* G) (A B : DiscreteMod G) (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) {r s t : ℕ} (z : Ext A B s)
    (w : Ext B (of G M) r) (h : s + r = t) :
    extRes φ A f hf t (z.comp w h) =
      (z.mapExactFunctor (res φ)).comp (extRes φ B f hf r w) h := by
  rw [extRes_apply, extRes_apply, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero]

/-- `extRes` is natural in the coefficients of the source. -/
theorem extRes_comp_ofHom (φ : H →ₜ* G) (A : DiscreteMod G) (a : M →+[G] M') (f : M' →+ N)
    (hf : ∀ (h : H) (m : M'), f (φ h • m) = h • f m) (g : M →+ N)
    (hg : ∀ (h : H) (m : M), g (φ h • m) = h • g m) (hfg : ∀ m, f (a m) = g m) {r : ℕ}
    (e : Ext A (of G M) r) :
    extRes φ A f hf r (e.comp (Ext.mk₀ (ofHom a)) (add_zero r)) = extRes φ A g hg r e := by
  have h : (res φ).map (ofHom a) ≫ resOfHom φ f hf = resOfHom φ g hg :=
    (smooth H).ι.map_injective (by ext m; exact hfg m)
  rw [extRes_comp, extRes_mk₀, h, extRes_apply]

/-- `extRes` is natural in the coefficients of the target. -/
theorem extRes_comp_mk₀_ofHom (φ : H →ₜ* G) (A : DiscreteMod G) (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (b : N →+[H] N') (g : M →+ N')
    (hg : ∀ (h : H) (m : M), g (φ h • m) = h • g m) (hfg : ∀ m, b (f m) = g m) {r : ℕ}
    (e : Ext A (of G M) r) :
    (extRes φ A f hf r e).comp (Ext.mk₀ (ofHom b)) (add_zero r) = extRes φ A g hg r e := by
  have h : resOfHom φ f hf ≫ ofHom b = resOfHom φ g hg :=
    (smooth H).ι.map_injective (by ext m; exact hfg m)
  rw [extRes_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h, extRes_apply]

/-- Restriction along a composite is the composite of the restrictions. -/
theorem extRes_extRes (φ : H →ₜ* G) (ψ : D →ₜ* H) (A : DiscreteMod G) (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (g : N →+ P)
    (hg : ∀ (d : D) (m : N), g (ψ d • m) = d • g m) (k : M →+ P)
    (hk : ∀ (d : D) (m : M), k (φ.comp ψ d • m) = d • k m) (hgf : ∀ m, g (f m) = k m) {r : ℕ}
    (e : Ext A (of G M) r) :
    extRes ψ ((res φ).obj A) g hg r (extRes φ A f hf r e) =
      extRes (φ.comp ψ) A k hk r e := by
  have h : (res ψ).map (resOfHom φ f hf) ≫ resOfHom ψ g hg = resOfHom (φ.comp ψ) k hk :=
    (smooth D).ι.map_injective (by ext m; exact hgf m)
  rw [extRes_apply φ, extRes_comp, extRes_mk₀, h, extRes_apply]
  exact congrArg (fun x : Ext ((res ψ).obj ((res φ).obj A)) ((res ψ).obj ((res φ).obj (of G M))) r ↦
    x.comp (Ext.mk₀ (resOfHom (φ.comp ψ) k hk)) (add_zero r))
      (Ext.comp_mapExactFunctor e (res φ) (res ψ)).symm

end Defs

section Delta

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X I Q Y J P : Type} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
  [DistribMulAction G X] [ContinuousSMul G X] [AddCommGroup I] [TopologicalSpace I]
  [DiscreteTopology I] [DistribMulAction G I] [ContinuousSMul G I] [AddCommGroup Q]
  [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction G Q] [ContinuousSMul G Q]
  [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
  [DistribMulAction H Y] [ContinuousSMul H Y] [AddCommGroup J] [TopologicalSpace J]
  [DiscreteTopology J] [DistribMulAction H J] [ContinuousSMul H J] [AddCommGroup P]
  [TopologicalSpace P] [DiscreteTopology P] [DistribMulAction H P] [ContinuousSMul H P]

/-- `extRes` commutes with the connecting maps of a compatible pair of short exact sequences. -/
theorem extRes_comp_extClass (S : DiscreteShortExact G X I Q) (T : DiscreteShortExact H Y J P)
    (φ : H →ₜ* G) (A : DiscreteMod G) (a : X →+ Y) (b : I →+ J) (c : Q →+ P)
    (ha : ∀ (h : H) (x : X), a (φ h • x) = h • a x)
    (hb : ∀ (h : H) (x : I), b (φ h • x) = h • b x)
    (hc : ∀ (h : H) (x : Q), c (φ h • x) = h • c x)
    (hincl : ∀ x, b (S.incl x) = T.incl (a x)) (hproj : ∀ x, c (S.proj x) = T.proj (b x)) {r : ℕ}
    (e : Ext A (of G Q) r) :
    extRes φ A a ha (r + 1) (e.comp (shortExact_shortComplexOf S).extClass rfl) =
      (extRes φ A c hc r e).comp (shortExact_shortComplexOf T).extClass rfl := by
  let ψ : (shortComplexOf S).map (res φ) ⟶ shortComplexOf T :=
    ShortComplex.homMk (resOfHom φ a ha) (resOfHom φ b hb) (resOfHom φ c hc)
      ((smooth H).ι.map_injective (by ext x; exact (hincl x).symm))
      ((smooth H).ι.map_injective (by ext x; exact (hproj x).symm))
  have h := ((shortExact_shortComplexOf S).map_of_exact (res φ)).extClass_naturality
    (shortExact_shortComplexOf T) ψ
  have h₁ : (e.comp (shortExact_shortComplexOf S).extClass rfl).mapExactFunctor (res φ) =
      (e.mapExactFunctor (res φ)).comp
        ((shortExact_shortComplexOf S).map_of_exact (res φ)).extClass rfl :=
    (Ext.mapExactFunctor_comp (res φ) e _ rfl).trans
      (congrArg (fun y ↦ (e.mapExactFunctor (res φ)).comp y rfl)
        (Ext.mapExactFunctor_extClass (res φ) (shortExact_shortComplexOf S)))
  refine (congrArg (fun y ↦ Ext.comp y (Ext.mk₀ ψ.τ₁) (add_zero (r + 1))) h₁).trans ?_
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg (fun y ↦ (e.mapExactFunctor (res φ)).comp y rfl) h).trans ?_
  exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

/-- The connecting map `Extʳ(A, Q) → Extʳ⁺¹(A, X)` of a short exact sequence. -/
noncomputable def extConnecting (A : DiscreteMod G) (S : DiscreteShortExact G X I Q) (r : ℕ) :
    Ext A (of G Q) r →+ Ext A (of G X) (r + 1) :=
  (shortExact_shortComplexOf S).extClass.postcomp A rfl

theorem extConnecting_surjective (A : DiscreteMod G) (S : DiscreteShortExact G X I Q)
    [hI : Injective (of G I)] (r : ℕ) : Function.Surjective (extConnecting A S r) := fun x ↦
  have : Injective (shortComplexOf S).X₂ := hI
  Ext.covariant_sequence_exact₁ _ (shortExact_shortComplexOf S) x (Ext.eq_zero_of_injective _) rfl

theorem mk₀_comp_extConnecting {A A' : DiscreteMod G} (S : DiscreteShortExact G X I Q) (i : A' ⟶ A)
    {r : ℕ} (e : Ext A (of G Q) r) :
    (Ext.mk₀ i).comp (extConnecting A S r e) (zero_add (r + 1)) =
      extConnecting A' S r ((Ext.mk₀ i).comp e (zero_add r)) :=
  (Ext.comp_assoc (Ext.mk₀ i) e (shortExact_shortComplexOf S).extClass (zero_add r) rfl
    (by lia)).symm

theorem extRes_extConnecting (S : DiscreteShortExact G X I Q) (T : DiscreteShortExact H Y J P)
    (φ : H →ₜ* G) (A : DiscreteMod G) (a : X →+ Y) (b : I →+ J) (c : Q →+ P)
    (ha : ∀ (h : H) (x : X), a (φ h • x) = h • a x)
    (hb : ∀ (h : H) (x : I), b (φ h • x) = h • b x)
    (hc : ∀ (h : H) (x : Q), c (φ h • x) = h • c x)
    (hincl : ∀ x, b (S.incl x) = T.incl (a x)) (hproj : ∀ x, c (S.proj x) = T.proj (b x)) {r : ℕ}
    (e : Ext A (of G Q) r) :
    extRes φ A a ha (r + 1) (extConnecting A S r e) =
      extConnecting ((res φ).obj A) T r (extRes φ A c hc r e) :=
  extRes_comp_extClass S T φ A a b c ha hb hc hincl hproj e

end Delta

end DiscreteMod

end SectionConjecture.Standard
