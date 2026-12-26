import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic

/-!
# Shapiro's lemma for a finite product of coinduced modules

Let `G` be a profinite group, `D j` finitely many closed subgroups, `A` and `M` discrete
`G`-modules, and `f j : A → M` maps of `D j`-modules. Suppose that `a ↦ (g ↦ f j (g • a))_j`
identifies `A` with the product of the coinduced modules `Coind_{D j}^G M`. Then restriction to the
`D j` followed by the `f j` is an isomorphism `Hⁿ(G, A) ≅ ∏_j Hⁿ(D j, M)`
(`bijective_map_of_coinduced`). This is Shapiro's lemma (`TauCeti.ContinuousCohomology.shapiroMap`)
and the additivity of cohomology.

`existsUnique_internalHom` passes from a description of `X` by functions on `G` to one of
`Hom(P, X)`, and `subsingleton_continuousCohomology_of_card_dvd_two` is the vanishing of the
positive cohomology of a group of order at most two with coefficients of odd order.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

section Sums

variable {G : Type} [Group G]

/-- A finite sum of maps of representations, evaluated. -/
private theorem sum_hom_apply {X Y : TopRep.{0} ℤ G} {J : Type} (s : Finset J) (f : J → (X ⟶ Y))
    (v : X.V) : (∑ j ∈ s, f j).hom v = ∑ j ∈ s, (f j).hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- A finite sum of coefficient maps on cohomology, evaluated on a class. -/
private theorem coeffMap_sum_apply [TopologicalSpace G] [IsTopologicalGroup G]
    {X Y : TopRep.{0} ℤ G} {J : Type} (s : Finset J) (f : J → (X ⟶ Y)) (n : ℕ)
    (z : continuousCohomology n X) :
    coeffMap (∑ j ∈ s, f j) n z = ∑ j ∈ s, coeffMap (f j) n z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change (continuousCohomologyFunctor ℤ G n).map 0 z = 0
    rw [Functor.map_zero]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact ConcreteCategory.congr_hom
      ((continuousCohomologyFunctor ℤ G n).map_add (f := f a) (g := ∑ j ∈ s, f j)) z

end Sums

section Shapiro

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [ContinuousSMul G A]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M]

/-- The map `A → Coind_D^G M`, `a ↦ (g ↦ f (g • a))`, given by a map `f : A → M` of
`D`-modules. -/
noncomputable def toDiscreteCoind (D : Subgroup G) (f : A →+ M)
    (hf : ∀ (d : D) (a : A), f (d • a) = d • f a) : A →+ DiscreteCoind G D M where
  toFun a := DiscreteCoind.mk G D M (fun g ↦ f (g • a))
    ((IsLocallyConstant.iff_continuous _).mpr
      ((continuous_of_discreteTopology (f := f)).comp (continuous_id.smul continuous_const)))
    fun d g ↦ by rw [mul_smul]; exact hf d (g • a)
  map_zero' := DiscreteCoind.ext fun g ↦ by simp
  map_add' a b := DiscreteCoind.ext fun g ↦ by simp

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem toDiscreteCoind_apply (D : Subgroup G) (f : A →+ M)
    (hf : ∀ (d : D) (a : A), f (d • a) = d • f a) (a : A) (g : G) :
    toDiscreteCoind D f hf a g = f (g • a) :=
  rfl

omit [ContinuousSMul G M] in
theorem toDiscreteCoind_smul (D : Subgroup G) (f : A →+ M)
    (hf : ∀ (d : D) (a : A), f (d • a) = d • f a) (g : G) (a : A) :
    toDiscreteCoind D f hf (g • a) = g • toDiscreteCoind D f hf a :=
  DiscreteCoind.ext fun x ↦ by
    refine (congrArg f (mul_smul x g a)).symm.trans ?_
    exact (toDiscreteCoind_apply D f hf a (x * g)).symm

/-- **Shapiro's lemma for a finite product of coinduced modules.** Let `D j` (`j ∈ J`, finite) be
closed subgroups of a profinite group `G`, `A` and `M` discrete `G`-modules and `f j : A → M` maps
of `D j`-modules. Suppose that for all locally constant `c j : G → M` with
`c j (d g) = d • c j g` for `d ∈ D j` there is exactly one `a ∈ A` with `f j (g • a) = c j g` for
all `j` and `g`; that is, `A` is the product of the coinduced modules `Coind_{D j}^G M`. Then
restriction to the `D j` followed by the `f j` is an isomorphism `Hⁿ(G, A) ≅ ∏_j Hⁿ(D j, M)`.

J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Proposition 1.6.4, applied to each factor. -/
theorem bijective_map_of_coinduced [CompactSpace G] [TotallyDisconnectedSpace G]
    {J : Type} [Finite J] (D : J → Subgroup G) (hD : ∀ j, IsClosed (D j : Set G))
    (f : ∀ j, TopRep.res (D j).subtype (ofDiscreteModule ℤ G A) ⟶
      TopRep.res (D j).subtype (ofDiscreteModule ℤ G M))
    (h : ∀ c : J → G → M, (∀ j, IsLocallyConstant (c j)) →
      (∀ j (d : D j) g, c j ((d : G) * g) = (d : G) • c j g) →
      ∃! a : A, ∀ j g, (f j).hom (g • a : A) = c j g) (n : ℕ) :
    Function.Bijective fun (y : continuousCohomology n (ofDiscreteModule ℤ G A)) j ↦
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype (D j)) (f j) n y := by
  classical
  let := Fintype.ofFinite J
  let F (j : J) : A →+ M := (f j).hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
  have hF (j : J) (d : D j) (a : A) : F j (d • a) = d • F j a := TopRep.hom_comm_apply (f j) d a
  let α (j : J) := toDiscreteCoind (D j) (F j) (hF j)
  let a (j : J) : ofDiscreteModule ℤ G A ⟶ ofDiscreteModule ℤ G (DiscreteCoind G (D j) M) :=
    ofDiscreteModuleMap (α j).toIntLinearMap (toDiscreteCoind_smul (D j) (F j) (hF j))
  -- `A` is the product of the coinduced modules.
  have hex (c : ∀ j, DiscreteCoind G (D j) M) : ∃! x : A, ∀ j, α j x = c j := by
    refine (existsUnique_congr fun x ↦ ?_).mp
      (h (fun j g ↦ c j g) (fun j ↦ (c j).isLocallyConstant) fun j d g ↦ (c j).apply_mul d g)
    exact forall_congr' fun j ↦ (DFunLike.ext_iff (f := α j x) (g := c j)).symm
  choose! β hβ hβ' using hex
  have hsep (x y : A) (hxy : ∀ j, α j x = α j y) : x = y :=
    (hβ' (fun j ↦ α j y) x hxy).trans (hβ' _ y fun _ ↦ rfl).symm
  let ε (j : J) : DiscreteCoind G (D j) M →+ A :=
    { toFun := fun c ↦ β (Pi.single j c)
      map_zero' := hsep _ _ fun k ↦ by rw [hβ, Pi.single_zero, _root_.map_zero]; rfl
      map_add' := fun c c' ↦ hsep _ _ fun k ↦ by
        rw [hβ, _root_.map_add, hβ, hβ, Pi.single_add]; rfl }
  have hε (j k : J) (c : DiscreteCoind G (D j) M) :
      α k (ε j c) = (Pi.single j c : ∀ j, DiscreteCoind G (D j) M) k := hβ _ k
  have hεsmul (j : J) (g : G) (c : DiscreteCoind G (D j) M) : ε j (g • c) = g • ε j c := by
    refine hsep _ _ fun k ↦ ?_
    rw [toDiscreteCoind_smul, hε, hε]
    exact congrFun (Pi.single_op (fun k (c : DiscreteCoind G (D k) M) ↦ g • c)
      (fun _ ↦ smul_zero _) j c) k
  let b (j : J) : ofDiscreteModule ℤ G (DiscreteCoind G (D j) M) ⟶ ofDiscreteModule ℤ G A :=
    ofDiscreteModuleMap (ε j).toIntLinearMap (hεsmul j)
  have hsum : ∑ j, a j ≫ b j = 𝟙 _ := by
    refine TopRep.hom_ext (DFunLike.ext _ _ fun x : A ↦ ?_)
    refine (sum_hom_apply Finset.univ (fun j ↦ a j ≫ b j) x).trans ?_
    change ∑ j, ε j (α j x) = x
    refine hsep _ _ fun k ↦ ?_
    rw [map_sum, Finset.sum_congr rfl fun j _ ↦ hε j k (α j x)]
    exact (Finset.sum_apply k _ _).symm.trans
      (congrFun (Finset.univ_sum_single fun j ↦ α j x) k)
  have hdiag (j : J) : b j ≫ a j = 𝟙 _ :=
    TopRep.hom_ext (DFunLike.ext _ _ fun c : DiscreteCoind G (D j) M ↦
      (hε j j c).trans (Pi.single_eq_same (M := fun j ↦ DiscreteCoind G (D j) M) j c))
  have hoff (j k : J) (hjk : k ≠ j) : b j ≫ a k = 0 :=
    TopRep.hom_ext (DFunLike.ext _ _ fun c : DiscreteCoind G (D j) M ↦
      (hε j k c).trans (Pi.single_eq_of_ne (M := fun j ↦ DiscreteCoind G (D j) M) hjk c))
  have hbij : Function.Bijective fun (y : continuousCohomology n (ofDiscreteModule ℤ G A)) j ↦
      coeffMap (a j) n y := by
    constructor
    · intro x y hxy
      have hid (z : continuousCohomology n (ofDiscreteModule ℤ G A)) :
          z = ∑ j, coeffMap (b j) n (coeffMap (a j) n z) := by
        have h1 := coeffMap_sum_apply Finset.univ
          (fun j ↦ a j ≫ b j) n z
        rw [hsum, coeffMap_id] at h1
        refine h1.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [coeffMap_comp]
        rfl
      rw [hid x, hid y]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (congrFun hxy j)
    · intro z
      refine ⟨∑ j, coeffMap (b j) n (z j), funext fun k ↦ ?_⟩
      change coeffMap (a k) n (∑ j, coeffMap (b j) n (z j)) = z k
      rw [map_sum, Finset.sum_eq_single k]
      · rw [← ConcreteCategory.comp_apply, ← coeffMap_comp, hdiag, coeffMap_id]
        rfl
      · intro j _ hj
        rw [← ConcreteCategory.comp_apply, ← coeffMap_comp, hoff j k hj.symm]
        change (continuousCohomologyFunctor ℤ G n).map 0 (z j) = 0
        rw [Functor.map_zero]
        rfl
      · simp
  have hsh := (Function.Bijective.piMap fun j ↦
    TauCeti.ContinuousCohomology.bijective_shapiroMap (D j) (hD j) M n).comp hbij
  refine (congrArg Function.Bijective (funext fun y ↦ funext fun j ↦ ?_)).mpr hsh
  have hcomp := map_comp_coeffMap (ContinuousMonoidHom.subgroupSubtype (D j)) (f j)
    (ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype (D j) : D j →* G)
      (DiscreteCoind.eval G (D j) M).toIntLinearMap
      fun u f ↦ eval_subgroupSubtype_smul G (D j) M u f) (a j)
    (𝟙 (ofDiscreteModule ℤ (D j) M))
    (TopRep.hom_ext (DFunLike.ext _ _ fun x : A ↦ by
      change F j ((1 : G) • x) = F j x
      rw [one_smul])) n
  exact (ConcreteCategory.congr_hom (coeffMap_id (ofDiscreteModule ℤ (D j) M) n) _).symm.trans
    (ConcreteCategory.congr_hom hcomp y)

end Shapiro

section InternalHom

variable {G : Type} [Group G] [TopologicalSpace G]
  {P : Type} [AddCommGroup P] [DistribMulAction G P]
  {X : Type} [AddCommGroup X] [DistribMulAction G X] {M : Type} [AddCommGroup M]
  [DistribMulAction G M]

/-- A description of `Hom(P, X)` by functions on `G`. Let `D j` be subgroups of `G`, and let
`R j m φ x` be relations between `m ∈ M`, `φ ∈ P` and `x ∈ X`, additive in `(φ, x)`; think of
`m ∈ M` as a homomorphism from `P` to a localization `X_j` of `X`, and of `R j m φ x` as
"`m φ` is the image of `x` in `X_j`". Suppose that `π j a = m` if and only if `R j m φ (a φ)` for
all `φ`, and that for all locally constant `c j : G → M`, equivariant for `D j`, and all `φ ∈ P`
there is exactly one `x ∈ X` with `R j (c j g) (g • φ) (g • x)` for all `j` and `g`. Then for all
such `c` there is exactly one `a ∈ Hom(P, X)` with `π j (g • a) = c j g` for all `j` and `g`. -/
theorem existsUnique_internalHom {J : Type} (D : J → Subgroup G) (R : J → M → P → X → Prop)
    (hadd : ∀ j m φ ψ x y, R j m φ x → R j m ψ y → R j m (φ + ψ) (x + y))
    (π : J → InternalHom G P X → M)
    (hπ : ∀ j a m, π j a = m ↔ ∀ φ, R j m φ (a.toAddMonoidHom φ))
    (hX : ∀ c : J → G → M, (∀ j, IsLocallyConstant (c j)) →
      (∀ j (d : D j) g, c j ((d : G) * g) = (d : G) • c j g) → ∀ φ : P,
      ∃! x : X, ∀ j g, R j (c j g) (g • φ) (g • x))
    (c : J → G → M) (hc : ∀ j, IsLocallyConstant (c j))
    (hD : ∀ j (d : D j) g, c j ((d : G) * g) = (d : G) • c j g) :
    ∃! a : InternalHom G P X, ∀ j g, π j (g • a) = c j g := by
  have hev (g : G) (a : InternalHom G P X) (φ : P) :
      (g • a).toAddMonoidHom (g • φ) = g • a.toAddMonoidHom φ :=
    InternalHom.evalPairing_equivariant g a φ
  choose x hx hx' using hX c hc hD
  let a : InternalHom G P X := InternalHom.of G (AddMonoidHom.mk' x fun φ ψ ↦
    (hx' (φ + ψ) _ fun j g ↦ by
      rw [smul_add, smul_add]
      exact hadd _ _ _ _ _ _ (hx φ j g) (hx ψ j g)).symm)
  refine ⟨a, fun j g ↦ (hπ _ _ _).mpr fun φ ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨φ, rfl⟩ := MulAction.surjective g φ
    rw [hev]
    exact hx φ j g
  · refine InternalHom.ext (AddMonoidHom.ext fun φ ↦ hx' φ _ fun j g ↦ ?_)
    rw [← hev]
    exact (hπ _ _ _).mp (hb j g) _

end InternalHom

section Odd

/-- The positive cohomology of a finite group of order dividing `2` with coefficients in a finite
module of odd order vanishes. -/
theorem subsingleton_continuousCohomology_of_card_dvd_two {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (hG : Nat.card G ∣ 2) (X : TopRep.{0} ℤ G)
    [DiscreteTopology X.V] (hodd : Odd (Nat.card X.V)) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) X) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨U, hU⟩ := exists_openSubgroup_index_nsmul_eq_zero n x
  have h2 : 2 • x = 0 := by
    obtain ⟨k, hk⟩ := ((U : Subgroup G).index_dvd_card).trans hG
    rw [hk, mul_comm, mul_smul, hU, smul_zero]
  have hm : Nat.card X.V • x = 0 := by
    have h0 : Nat.card X.V • 𝟙 X = 0 :=
      TopRep.hom_ext (DFunLike.ext _ _ fun v ↦ card_nsmul_eq_zero' (x := v))
    have h1 := (continuousCohomologyFunctor ℤ G (n + 1)).map_nsmul (f := 𝟙 X) (n := Nat.card X.V)
    rw [h0, Functor.map_zero, CategoryTheory.Functor.map_id] at h1
    exact (ConcreteCategory.congr_hom h1 x).symm
  obtain ⟨k, hk⟩ := hodd
  rw [hk, add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add] at hm
  exact hm

end Odd

end SectionConjecture.Standard
