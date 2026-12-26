import SectionConjecture.Standard.ExtRestriction
import SectionConjecture.Standard.HochschildSerreFinite
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Exact

/-!
# Shapiro's lemma for `Ext` along homomorphisms with acyclic kernel
-/

namespace SectionConjecture.Standard

open CategoryTheory Limits Abelian TauCeti TauCeti.ContCohomology

namespace DiscreteMod

section Family

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type} {H : ι → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
  [∀ j, IsTopologicalGroup (H j)]

section Hom

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
  [DistribMulAction G X] [ContinuousSMul G X]
  {Y : ι → Type} [∀ j, AddCommGroup (Y j)] [∀ j, TopologicalSpace (Y j)]
  [∀ j, DiscreteTopology (Y j)] [∀ j, DistribMulAction (H j) (Y j)]
  [∀ j, ContinuousSMul (H j) (Y j)]

/-- `X` is the product of the modules coinduced from the `Y j` along the homomorphisms
`φ j : H j → G`: for every family of locally constant functions `c j : G → Y j` with
`c j (φ j h * g) = h • c j g` there is exactly one `x ∈ X` with `π j (g • x) = c j g`. -/
def IsCoinducedFamily (φ : ∀ j, H j →ₜ* G) (π : ∀ j, X →+ Y j) : Prop :=
  ∀ c : ∀ j, G → Y j, (∀ j, IsLocallyConstant (c j)) →
    (∀ j (h : H j) g, c j (φ j h * g) = h • c j g) → ∃! x : X, ∀ j g, π j (g • x) = c j g

omit [IsTopologicalGroup G] in
/-- The orbit maps of a discrete module are locally constant. -/
theorem isLocallyConstant_ρ (A : DiscreteMod G) [IsTopologicalGroup G] (a : A.obj.V) :
    IsLocallyConstant fun g : G ↦ A.obj.ρ g a := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun g ↦ ?_
  refine ⟨(fun k : G ↦ g⁻¹ * k) ⁻¹' (stab A.obj a : Set G),
    (A.property a).preimage (continuous_const_mul g⁻¹), ?_, fun k hk ↦ ?_⟩
  · change A.obj.ρ (g⁻¹ * g) a = a
    rw [inv_mul_cancel, map_one]
    rfl
  · have hk' : A.obj.ρ (g⁻¹ * k) a = a := hk
    calc A.obj.ρ k a = A.obj.ρ (g * (g⁻¹ * k)) a := by rw [mul_inv_cancel_left]
      _ = A.obj.ρ g (A.obj.ρ (g⁻¹ * k) a) := by rw [Rep.ρ_mul, LinearMap.comp_apply]
      _ = A.obj.ρ g a := by rw [hk']

omit [∀ j, IsTopologicalGroup (H j)] in
/-- **Frobenius reciprocity**: if `X` is the product of the modules coinduced from the `Y j`, then
`Hom_G(A, X) = ∏ Hom_{H j}(A, Y j)`. -/
theorem IsCoinducedFamily.bijective_hom {φ : ∀ j, H j →ₜ* G} {π : ∀ j, X →+ Y j}
    (hπ : ∀ j (h : H j) (x : X), π j (φ j h • x) = h • π j x) (hX : IsCoinducedFamily φ π)
    (A : DiscreteMod G) :
    Function.Bijective fun (g : A ⟶ of G X) j ↦
      (res (φ j)).map g ≫ resOfHom (φ j) (π j) (hπ j) := by
  constructor
  · intro g g' h
    refine (smooth G).ι.map_injective (Rep.hom_ext (DFunLike.ext _ _ fun a ↦ ?_))
    let x : X := g.hom.hom a
    let x' : X := g'.hom.hom a
    have hval (j) (b : A.obj.V) : π j (g.hom.hom b) = π j (g'.hom.hom b) :=
      congrArg (fun u : (res (φ j)).obj A ⟶ of (H j) (Y j) ↦ u.hom.hom b) (congrFun h j)
    have hsm (k : G) : k • x = g.hom.hom (A.obj.ρ k a) := (Rep.hom_comm_apply g.hom k a).symm
    have hsm' (k : G) : k • x' = g'.hom.hom (A.obj.ρ k a) := (Rep.hom_comm_apply g'.hom k a).symm
    refine (hX (fun j k ↦ π j (k • x)) (fun j ↦ ?_) (fun j d k ↦ ?_)).unique (y₁ := x) (y₂ := x')
      (fun j k ↦ rfl) (fun j k ↦ ?_)
    · exact ((IsLocallyConstant.iff_continuous _).mpr
        (continuous_id.smul continuous_const : Continuous fun k : G ↦ k • x)).comp (π j)
    · rw [mul_smul, hπ]
    · rw [hsm, hsm', hval]
  · intro u
    have hu (j) (d : H j) (b : A.obj.V) :
        (u j).hom.hom (A.obj.ρ (φ j d) b) = d • (show Y j from (u j).hom.hom b) :=
      Rep.hom_comm_apply (u j).hom d b
    have hρ (k l : G) (a : A.obj.V) : A.obj.ρ (k * l) a = A.obj.ρ k (A.obj.ρ l a) := by
      rw [Rep.ρ_mul, LinearMap.comp_apply]
    choose x hx hx' using fun a : A.obj.V ↦ hX (fun j k ↦ (u j).hom.hom (A.obj.ρ k a))
      (fun j ↦ (isLocallyConstant_ρ A a).comp _) (fun j d k ↦ by rw [hρ]; exact hu j d _)
    let F : A.obj.V →+ X := AddMonoidHom.mk' x fun a b ↦ (hx' (a + b) _ fun j k ↦ by
      change π j (k • (x a + x b)) = _
      rw [smul_add, _root_.map_add, hx, hx, _root_.map_add]
      exact (_root_.map_add (u j).hom.hom _ _).symm).symm
    obtain ⟨f, hf⟩ := exists_hom_eq (A := A.obj) (B := (of G X).obj) F fun k a ↦
      (hx' (A.obj.ρ k a) (k • x a) fun j l ↦ by
        rw [smul_smul, hx, hρ]).symm
    refine ⟨ObjectProperty.homMk f, funext fun j ↦ (smooth (H j)).ι.map_injective
      (Rep.hom_ext (DFunLike.ext _ _ fun a ↦ ?_))⟩
    refine (congrArg (π j) (hf a)).trans ?_
    have h1 := hx a j 1
    rw [one_smul, map_one] at h1
    exact h1

/-- A product of modules coinduced from injective modules is injective. -/
theorem IsCoinducedFamily.injective {φ : ∀ j, H j →ₜ* G} {π : ∀ j, X →+ Y j}
    (hπ : ∀ j (h : H j) (x : X), π j (φ j h • x) = h • π j x) (hX : IsCoinducedFamily φ π)
    [∀ j, Injective (of (H j) (Y j))] : Injective (of G X) where
  factors {A B} g f _ := by
    have hf (j) : Mono ((res (φ j)).map f) := inferInstance
    obtain ⟨k, hk⟩ := (hX.bijective_hom hπ B).2 fun j ↦
      Injective.factorThru ((res (φ j)).map g ≫ resOfHom (φ j) (π j) (hπ j)) ((res (φ j)).map f)
    refine ⟨k, (hX.bijective_hom hπ A).1 (funext fun j ↦ ?_)⟩
    have h := congrFun hk j
    dsimp only at h ⊢
    rw [Functor.map_comp, Category.assoc, h, Injective.comp_factorThru]

/-- `IsCoinducedFamily.bijective_hom` for the `Ext` groups in degree zero. -/
theorem IsCoinducedFamily.bijective_extRes_zero {φ : ∀ j, H j →ₜ* G} {π : ∀ j, X →+ Y j}
    (hπ : ∀ j (h : H j) (x : X), π j (φ j h • x) = h • π j x) (hX : IsCoinducedFamily φ π)
    (A : DiscreteMod G) :
    Function.Bijective fun (e : Ext A (of G X) 0) j ↦ extRes (φ j) A (π j) (hπ j) 0 e := by
  have h1 := (Function.Bijective.piMap fun j : ι ↦ Ext.mk₀_bijective ((res (φ j)).obj A)
    (of (H j) (Y j))).comp (hX.bijective_hom hπ A)
  refine (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective A (of G X))).1 ?_
  convert h1 using 1
  funext g j
  exact extRes_mk₀ _ _ _ _ _

end Hom

section Shift

variable {X I Q : Type} [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
  [DistribMulAction G X] [ContinuousSMul G X] [AddCommGroup I] [TopologicalSpace I]
  [DiscreteTopology I] [DistribMulAction G I] [ContinuousSMul G I] [AddCommGroup Q]
  [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction G Q] [ContinuousSMul G Q]
  {Y Z P : ι → Type} [∀ j, AddCommGroup (Y j)] [∀ j, TopologicalSpace (Y j)]
  [∀ j, DiscreteTopology (Y j)] [∀ j, DistribMulAction (H j) (Y j)]
  [∀ j, ContinuousSMul (H j) (Y j)] [∀ j, AddCommGroup (Z j)] [∀ j, TopologicalSpace (Z j)]
  [∀ j, DiscreteTopology (Z j)] [∀ j, DistribMulAction (H j) (Z j)]
  [∀ j, ContinuousSMul (H j) (Z j)] [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)]
  [∀ j, DiscreteTopology (P j)] [∀ j, DistribMulAction (H j) (P j)]
  [∀ j, ContinuousSMul (H j) (P j)]

/-- **The dimension shift.** For compatible short exact sequences with injective middle terms,
bijectivity of the restriction maps in degree `r` for the quotients gives bijectivity in degree
`r + 1` for the kernels. -/
theorem bijective_extRes_succ (φ : ∀ j, H j →ₜ* G) (S : DiscreteShortExact G X I Q)
    (T : ∀ j, DiscreteShortExact (H j) (Y j) (Z j) (P j)) [hI : Injective (of G I)]
    [hZ : ∀ j, Injective (of (H j) (Z j))] (a : ∀ j, X →+ Y j) (b : ∀ j, I →+ Z j)
    (c : ∀ j, Q →+ P j) (ha : ∀ j (h : H j) x, a j (φ j h • x) = h • a j x)
    (hb : ∀ j (h : H j) x, b j (φ j h • x) = h • b j x)
    (hc : ∀ j (h : H j) x, c j (φ j h • x) = h • c j x)
    (hincl : ∀ j x, b j (S.incl x) = (T j).incl (a j x))
    (hproj : ∀ j x, c j (S.proj x) = (T j).proj (b j x)) (A : DiscreteMod G) (r : ℕ)
    (hbr : Function.Surjective fun (e : Ext A (of G I) r) j ↦ extRes (φ j) A (b j) (hb j) r e)
    (hcr : Function.Bijective fun (e : Ext A (of G Q) r) j ↦ extRes (φ j) A (c j) (hc j) r e) :
    Function.Bijective fun (e : Ext A (of G X) (r + 1)) j ↦
      extRes (φ j) A (a j) (ha j) (r + 1) e := by
  have : Injective (shortComplexOf S).X₂ := hI
  have hZ' : ∀ j, Injective (shortComplexOf (T j)).X₂ := hZ
  let pS : I →+[G] Q := { S.proj with map_smul' := S.proj_equivariant }
  let pT (j) : Z j →+[H j] P j := { (T j).proj with map_smul' := (T j).proj_equivariant }
  have hδ (j) (e : Ext A (of G Q) r) := extRes_comp_extClass S (T j) (φ j) A (a j) (b j) (c j)
    (ha j) (hb j) (hc j) (hincl j) (hproj j) e
  constructor
  · refine (injective_iff_map_eq_zero (AddMonoidHom.pi fun j ↦
      extRes (φ j) A (a j) (ha j) (r + 1))).mpr fun x hx ↦ ?_
    obtain ⟨q, rfl⟩ := Ext.covariant_sequence_exact₁ _ (shortExact_shortComplexOf S) x
      (Ext.eq_zero_of_injective _) rfl
    have h1 (j) : ∃ y : Ext ((res (φ j)).obj A) (of (H j) (Z j)) r,
        y.comp (Ext.mk₀ (ofHom (pT j))) (add_zero r) = extRes (φ j) A (c j) (hc j) r q :=
      Ext.covariant_sequence_exact₃ _ (shortExact_shortComplexOf (T j)) _ rfl
        ((hδ j q).symm.trans (congrFun hx j))
    choose y hy using h1
    obtain ⟨z, hz⟩ := hbr y
    have hq : z.comp (Ext.mk₀ (ofHom pS)) (add_zero r) = q := by
      refine hcr.1 (funext fun j ↦ ?_)
      refine Eq.trans ?_ (hy j)
      rw [← congrFun hz j]
      have hcomp (x : I) : (c j).comp S.proj x = c j (S.proj x) := rfl
      have hg (h : H j) (x : I) : (c j).comp S.proj (φ j h • x) = h • (c j).comp S.proj x := by
        rw [hcomp, hcomp, S.proj_equivariant, hc]
      exact (extRes_comp_ofHom (φ j) A pS (c j) (hc j) ((c j).comp S.proj) hg (fun _ ↦ rfl) z).trans
        (extRes_comp_mk₀_ofHom (φ j) A (b j) (hb j) (pT j) ((c j).comp S.proj) hg
          (fun x ↦ (hproj j x).symm) z).symm
    rw [← hq]
    exact (Ext.comp_assoc_of_second_deg_zero z (Ext.mk₀ (shortComplexOf S).g)
      (shortExact_shortComplexOf S).extClass rfl).trans
        ((congrArg (fun y ↦ z.comp y rfl) (shortExact_shortComplexOf S).comp_extClass).trans
          (Ext.comp_zero _ _ _ _ _))
  · intro y
    have h1 (j) : ∃ x : Ext ((res (φ j)).obj A) (of (H j) (P j)) r,
        x.comp (shortExact_shortComplexOf (T j)).extClass rfl = y j :=
      Ext.covariant_sequence_exact₁ _ (shortExact_shortComplexOf (T j)) (y j)
        (Ext.eq_zero_of_injective _) rfl
    choose x hx using h1
    obtain ⟨q, hq⟩ := hcr.2 x
    refine ⟨q.comp (shortExact_shortComplexOf S).extClass rfl, funext fun j ↦ ?_⟩
    refine (hδ j q).trans (Eq.trans ?_ (hx j))
    exact congrArg (fun z : Ext ((res (φ j)).obj A) (of (H j) (P j)) r ↦
      z.comp (shortExact_shortComplexOf (T j)).extClass rfl) (congrFun hq j)

end Shift

section Subgroups

variable [CompactSpace G] [TotallyDisconnectedSpace G] (D : ι → Subgroup G)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The product of the coinduced modules `Coind_{D j}^G (Y j)` is coinduced from the `Y j`. -/
theorem isCoinducedFamily_discreteCoind (Y : ι → Type) [∀ j, AddCommGroup (Y j)]
    [∀ j, DistribMulAction (D j) (Y j)] :
    IsCoinducedFamily (fun j ↦ ContinuousMonoidHom.subgroupSubtype (D j)) fun j ↦
      (DiscreteCoind.eval G (D j) (Y j)).comp
        (Pi.evalAddMonoidHom (fun j ↦ DiscreteCoind G (D j) (Y j)) j) := by
  intro c hc hcD
  refine ⟨fun j ↦ DiscreteCoind.mk G (D j) (Y j) (c j) (hc j) (hcD j), fun j g ↦ ?_, fun x hx ↦ ?_⟩
  · exact congrArg (c j) (one_mul g)
  · refine funext fun j ↦ DiscreteCoind.ext fun g ↦ ?_
    refine Eq.trans ?_ (hx j g)
    exact congrArg (x j) (one_mul g).symm

/-- **Shapiro's lemma for `Ext` and a finite family of closed subgroups.** If `X` is the product of
the modules coinduced from discrete `D j`-modules `Y j`, then
`Extʳ_G(A, X) ≅ ∏_j Extʳ_{D j}(A, Y j)` for every discrete `G`-module `A`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter 0, (0.11). -/
theorem bijective_extRes_of_subgroups [Finite ι] (hD : ∀ j, IsClosed (D j : Set G))
    (A : DiscreteMod G) (r : ℕ) (X : Type) [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X]
    (Y : ι → Type) [∀ j, AddCommGroup (Y j)] [∀ j, TopologicalSpace (Y j)]
    [∀ j, DiscreteTopology (Y j)] [∀ j, DistribMulAction (D j) (Y j)]
    [∀ j, ContinuousSMul (D j) (Y j)] (π : ∀ j, X →+ Y j)
    (hπ : ∀ j (h : D j) (x : X),
      π j (ContinuousMonoidHom.subgroupSubtype (D j) h • x) = h • π j x)
    (hX : IsCoinducedFamily (fun j ↦ ContinuousMonoidHom.subgroupSubtype (D j)) π) :
    Function.Bijective fun (e : Ext A (of G X) r) j ↦
      extRes (ContinuousMonoidHom.subgroupSubtype (D j)) A (π j) (hπ j) r e := by
  have : ∀ j, CompactSpace (D j) := fun j ↦ isCompact_iff_compactSpace.mp (hD j).isCompact
  induction r generalizing X Y with
  | zero => exact hX.bijective_extRes_zero hπ A
  | succ r ih =>
    let T (j) := injCoindShortExact (D j) (Y j)
    let C (j) := (T j).coind (D j) (hD j)
    let evI (j) := (DiscreteCoind.eval G (D j) (InjCoind (D j) (Y j))).comp
      (Pi.evalAddMonoidHom (fun j ↦ DiscreteCoind G (D j) (InjCoind (D j) (Y j))) j)
    let evQ (j) := (DiscreteCoind.eval G (D j) (InjCoindQuotient (D j) (Y j))).comp
      (Pi.evalAddMonoidHom (fun j ↦ DiscreteCoind G (D j) (InjCoindQuotient (D j) (Y j))) j)
    have hevI (j) (h : D j) (x : ∀ j, DiscreteCoind G (D j) (InjCoind (D j) (Y j))) :
        evI j (ContinuousMonoidHom.subgroupSubtype (D j) h • x) = h • evI j x :=
      DiscreteCoind.eval_smul h (x j)
    have hevQ (j) (h : D j) (x : ∀ j, DiscreteCoind G (D j) (InjCoindQuotient (D j) (Y j))) :
        evQ j (ContinuousMonoidHom.subgroupSubtype (D j) h • x) = h • evQ j x :=
      DiscreteCoind.eval_smul h (x j)
    have hI := isCoinducedFamily_discreteCoind D fun j ↦ InjCoind (D j) (Y j)
    have hQ := isCoinducedFamily_discreteCoind D fun j ↦ InjCoindQuotient (D j) (Y j)
    -- the map from `X` to the product of the coinduced modules
    let u (j) (x : X) : DiscreteCoind G (D j) (Y j) :=
      DiscreteCoind.mk G (D j) (Y j) (fun g ↦ π j (g • x))
        (((IsLocallyConstant.iff_continuous _).mpr
          (continuous_id.smul continuous_const : Continuous fun k : G ↦ k • x)).comp (π j))
        fun d g ↦ by rw [mul_smul]; exact hπ j d (g • x)
    let S : DiscreteShortExact G X (∀ j, DiscreteCoind G (D j) (InjCoind (D j) (Y j)))
        (∀ j, DiscreteCoind G (D j) (InjCoindQuotient (D j) (Y j))) :=
      { incl := AddMonoidHom.mk' (fun x j ↦ (C j).incl (u j x)) fun x y ↦ funext fun j ↦ by
          rw [Pi.add_apply, ← _root_.map_add]
          refine congrArg _ (DiscreteCoind.ext fun g ↦ ?_)
          change π j (g • (x + y)) = π j (g • x) + π j (g • y)
          rw [smul_add, _root_.map_add]
        proj := AddMonoidHom.mk' (fun x j ↦ (C j).proj (x j)) fun x y ↦ funext fun j ↦
          _root_.map_add _ _ _
        incl_equivariant := fun g x ↦ funext fun j ↦ by
          refine Eq.trans ?_ ((C j).incl_equivariant g (u j x))
          refine congrArg (C j).incl (DiscreteCoind.ext fun k ↦ ?_)
          exact congrArg (π j) (smul_smul k g x)
        proj_equivariant := fun g x ↦ funext fun j ↦ (C j).proj_equivariant g (x j)
        incl_injective := fun x y hxy ↦ by
          have h (j) : u j x = u j y := (C j).incl_injective (congrFun hxy j)
          refine (hX (fun j ↦ u j y) (fun j ↦ (u j y).isLocallyConstant)
            fun j d g ↦ (u j y).apply_mul d g).unique (fun j g ↦ ?_) fun j g ↦ rfl
          exact DFunLike.congr_fun (h j) g
        proj_surjective := fun y ↦ by
          choose x hx using fun j ↦ (C j).proj_surjective (y j)
          exact ⟨x, funext hx⟩
        exact := fun x ↦ by
          constructor
          · intro hx
            choose y hy using fun j ↦ ((C j).exact (x j)).mp (congrFun hx j)
            obtain ⟨z, hz, -⟩ := hX (fun j ↦ y j) (fun j ↦ (y j).isLocallyConstant)
              fun j d g ↦ (y j).apply_mul d g
            refine ⟨z, funext fun j ↦ (congrArg (C j).incl ?_).trans (hy j)⟩
            exact DiscreteCoind.ext fun g ↦ hz j g
          · rintro ⟨z, rfl⟩
            exact funext fun j ↦ (C j).proj_incl (u j z) }
    have : Injective (of G (∀ j, DiscreteCoind G (D j) (InjCoind (D j) (Y j)))) :=
      hI.injective hevI
    exact bijective_extRes_succ (fun j ↦ ContinuousMonoidHom.subgroupSubtype (D j)) S T π evI evQ
      hπ hevI hevQ
      (fun j x ↦ by
        refine ((T j).coind_incl_apply (D j) (hD j) (u j x) 1).trans ?_
        exact congrArg (fun y ↦ (T j).incl (π j y)) (one_smul G x))
      (fun j x ↦ ((T j).coind_proj_apply (D j) (hD j) (x j) 1)) A r
      (ih _ _ evI hevI hI).2 (ih _ _ evQ hevQ hQ)

end Subgroups

end Family

section Surjection

variable {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [CompactSpace D] [T2Space D]

/-- **`Ext` along a surjection whose kernel is acyclic up to `n`.** Let `φ : H → D` be a continuous
surjection of profinite groups with kernel `N`, `B` a discrete `H`-module on whose cohomology
`Hⁱ(N, B)`, `i ≥ 1`, multiplication by `n` is bijective, and `F = B ^ N` (via `j : F → B`). Then
`Extʳ_D(A, F) → Extʳ_H(A, B)` is bijective for every discrete `D`-module `A` killed by `n`. -/
theorem bijective_extRes_of_surjective (φ : H →ₜ* D) (hφ : Function.Surjective φ) {n : ℕ}
    (A : DiscreteMod D) (hA : n • 𝟙 A = 0) (r : ℕ)
    (F : Type) [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] [DistribMulAction D F]
    [ContinuousSMul D F] (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction H B] [ContinuousSMul H B] (j : F →+ B)
    (hj : ∀ (h : H) (x : F), j (φ h • x) = h • j x) (hinj : Function.Injective j)
    (hfix : ∀ b : B, (∀ h : H, φ h = 1 → h • b = b) → ∃ x, j x = b)
    (hn : ∀ i, Function.Bijective fun x : continuousCohomology (i + 1)
      (ofDiscreteModule ℤ (φ : H →* D).ker B) ↦ n • x) :
    Function.Bijective (extRes φ A j hj r) := by
  sorry

end Surjection

section Main

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {ι : Type} [Finite ι] {H : ι → Type} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)]
  [∀ j, IsTopologicalGroup (H j)] [∀ j, CompactSpace (H j)] [∀ j, TotallyDisconnectedSpace (H j)]

/-- **Shapiro's lemma for `Ext` along homomorphisms with acyclic kernels.** Let `φ j : H j → G` be
finitely many homomorphisms of profinite groups and `X` the product of the modules coinduced from
discrete `H j`-modules `Y j`. Suppose that multiplication by `n` is bijective on `Hⁱ(ker φ j, Y j)`
for `i ≥ 1`. Then `Extʳ_G(A, X) ≅ ∏_j Extʳ_{H j}(A, Y j)` for every discrete `G`-module `A` killed
by `n`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter 0, (0.9) and (0.11),
as used in Chapter I, proof of Lemma 4.13. -/
theorem bijective_extRes_of_coinduced (φ : ∀ j, H j →ₜ* G) {n : ℕ} (A : DiscreteMod G)
    (hA : n • 𝟙 A = 0) (r : ℕ) (X : Type) [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X]
    (Y : ι → Type) [∀ j, AddCommGroup (Y j)] [∀ j, TopologicalSpace (Y j)]
    [∀ j, DiscreteTopology (Y j)] [∀ j, DistribMulAction (H j) (Y j)]
    [∀ j, ContinuousSMul (H j) (Y j)] (π : ∀ j, X →+ Y j)
    (hπ : ∀ j (h : H j) (x : X), π j (φ j h • x) = h • π j x) (hX : IsCoinducedFamily φ π)
    (hn : ∀ j i, Function.Bijective fun x : continuousCohomology (i + 1)
      (ofDiscreteModule ℤ (φ j : H j →* G).ker (Y j)) ↦ n • x) :
    Function.Bijective fun (e : Ext A (of G X) r) j ↦ extRes (φ j) A (π j) (hπ j) r e := by
  sorry

end Main

end DiscreteMod

end SectionConjecture.Standard
