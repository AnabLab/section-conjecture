import SectionConjecture.Standard.HochschildSerreMiddleRational.Cochains
import SectionConjecture.Standard.HochschildSerreMiddleRational.CocycleTwo
import SectionConjecture.Standard.KernelH1Rep

/-!
# The middle graded piece of `H²` for finite dimensional coefficients

Let `1 → N → G → Q → 1` be an extension of profinite groups and `M` a finite dimensional
continuous representation of `G` over a complete field `𝕜`. This file translates the cochain
construction of `HochschildSerreMiddleRational/Cochains.lean` into continuous cohomology: if
`H³(Q, M ^ N) = 0`, then `ker (H²(G, M) → H²(N, M)) / im (H²(Q, M ^ N) → H²(G, M))` is isomorphic to
`H¹(Q, H¹(N, M))` (`nonempty_linearEquiv_of_three`).

Both sides are quotients of the space `normalized` of continuous two-cocycles `c` of `G` with
`c (g, n) = 0` for `n` in the kernel of `G → Q`: the class of `c` lies in the kernel of restriction,
and `c` has an edge cocycle on `Q` with values in `H¹(N, M)`. Both maps are onto and have the same
kernel.
-/

namespace SectionConjecture.Standard.HochschildSerreMiddle

open CategoryTheory TauCeti groupCohomology SectionConjecture.Foundations.HochschildSerre

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

noncomputable section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [Group N] [TopologicalSpace N]
  (f : G →ₜ* Q) (j : N →ₜ* G)

section Kernel

variable [CompactSpace N] [T2Space G] (hj : Function.Injective j)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)

/-- The kernel of `f`, identified with `N` through `j`. -/
def kerIso : N ≃ₜ* (f : G →* Q).ker :=
  have hmem (n : N) : j n ∈ (f : G →* Q).ker := hjf.le ⟨n, rfl⟩
  let φ : N →* (f : G →* Q).ker := (j : N →* G).codRestrict _ hmem
  have hφ : Function.Bijective φ := ⟨fun a b h ↦ hj (congrArg Subtype.val h), fun x ↦ by
    obtain ⟨n, hn⟩ : (x : G) ∈ (j : N →* G).range := hjf.ge x.2
    exact ⟨n, Subtype.ext hn⟩⟩
  have hc : Continuous φ := j.continuous.subtype_mk hmem
  { MulEquiv.ofBijective φ hφ with
    continuous_toFun := hc
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2
      (f := (MulEquiv.ofBijective φ hφ).toEquiv) hc).symm.continuous }

omit [IsTopologicalGroup G] in
/-- `kerIso` is `j`. -/
@[simp]
theorem coe_kerIso (n : N) : (kerIso f j hj hjf n : G) = j n := rfl

omit [IsTopologicalGroup G] in
/-- `j` inverts `kerIso`. -/
theorem apply_kerIso_symm (x : (f : G →* Q).ker) : j ((kerIso f j hj hjf).symm x) = x := by
  rw [← coe_kerIso f j hj hjf, ContinuousMulEquiv.apply_symm_apply]

variable (M : TopRep.{0} 𝕜 G)

/-- One-cocycles on `ker f`, read on `N`. -/
def pull : cocycles₁ 𝕜 (f : G →* Q).ker M.V →ₗ[𝕜] contZ1 (TopRep.res (j : N →* G) M) where
  toFun c := ⟨fun n ↦ (c : C((f : G →* Q).ker, M.V)) (kerIso f j hj hjf n),
    (c : C((f : G →* Q).ker, M.V)).continuous.comp (kerIso f j hj hjf).continuous, fun g h ↦ by
      have hc : IsCocycle₁ (c : C((f : G →* Q).ker, M.V)) := c.2
      dsimp only
      rw [map_mul, hc, add_comm]
      rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] in
/-- Values of `pull`. -/
theorem pull_apply (c : cocycles₁ 𝕜 (f : G →* Q).ker M.V) (n : N) :
    (pull f j hj hjf M c : N → M.V) n = (c : C((f : G →* Q).ker, M.V)) (kerIso f j hj hjf n) :=
  rfl

omit [IsTopologicalGroup G] in
/-- Every one-cocycle on `N` comes from `ker f`. -/
theorem pull_surjective : Function.Surjective (pull f j hj hjf M) := fun c ↦ by
  refine ⟨⟨⟨fun x ↦ (c : N → M.V) ((kerIso f j hj hjf).symm x),
    c.2.1.comp (kerIso f j hj hjf).symm.continuous⟩, fun x y ↦ ?_⟩, ?_⟩
  · change (c : N → M.V) ((kerIso f j hj hjf).symm (x * y)) = _
    rw [map_mul, (mem_contZ1_iff.1 c.2).2, add_comm]
    change M.ρ (j _) _ + _ = _
    rw [apply_kerIso_symm]
    rfl
  · refine Subtype.ext (funext fun n ↦ ?_)
    rw [pull_apply]
    exact congrArg (c : N → M.V) ((kerIso f j hj hjf).symm_apply_apply n)

variable [IsTopologicalGroup N] {M} (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
  {W : TopRep.{0} 𝕜 Q} (e : continuousCohomology 1 (TopRep.res (j : N →* G) M) ≃ₗ[𝕜] W.V)

include hM in
omit [IsTopologicalGroup G] [Group Q] [TopologicalSpace Q] [CompactSpace N] [T2Space G]
  [IsTopologicalGroup N] in
/-- The action of `N` on `M` is continuous. -/
theorem continuous_res : Continuous fun p : N × TopRep.res (j : N →* G) M ↦
    (TopRep.res (j : N →* G) M).ρ p.1 p.2 :=
  hM.comp (j.continuous.prodMap continuous_id)

/-- The class map `Z¹(ker f, M) → H¹(N, M) ≅ W`. The group `G` acts on `W` through `f`. -/
def classMap : cocycles₁ 𝕜 (f : G →* Q).ker M.V →ₗ[𝕜] (TopRep.res (f : G →* Q) W).V :=
  (e : _ →ₗ[𝕜] W.V) ∘ₗ cocycleClassₗ (continuous_res j hM) ∘ₗ pull f j hj hjf M

omit [IsTopologicalGroup G] in
/-- `classMap`, unfolded. -/
theorem classMap_apply (c : cocycles₁ 𝕜 (f : G →* Q).ker M.V) :
    classMap f j hj hjf hM e c = e (cocycleClass (continuous_res j hM) (pull f j hj hjf M c)) :=
  rfl

variable [ContinuousSMul G M.V]

/-- `classMap` identifies `W` with `H¹(ker f, M)`. -/
theorem isClassMap (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 1).hom x) = W.ρ (f g) (e x)) :
    IsClassMap (classMap f j hj hjf hM e) where
  surjective := e.surjective.comp ((cocycleClass_surjective _).comp (pull_surjective f j hj hjf M))
  eq_zero_iff c := by
    rw [classMap_apply, LinearEquiv.map_eq_zero_iff]
    constructor
    · intro h
      obtain ⟨m, hm⟩ := coboundary_of_cocycleClass_eq_zero _ _ h
      refine ⟨m, fun x ↦ ?_⟩
      have := hm ((kerIso f j hj hjf).symm x)
      rw [pull_apply, ContinuousMulEquiv.apply_symm_apply] at this
      rw [this]
      change M.ρ (j _) m - m = _
      rw [apply_kerIso_symm]
      rfl
    · rintro ⟨m, hm⟩
      rw [← cocycleClass_coboundary (continuous_res j hM) m]
      congr 1
      exact Subtype.ext (funext fun n ↦ hm (kerIso f j hj hjf n))
  conj g c := by
    have hje : Topology.IsEmbedding j := (j.continuous.isClosedEmbedding hj).isEmbedding
    let α := conjKer hje hjf g
    have hα : ∀ n, j (α n) = g⁻¹ * j n * g := conjKer_spec hje hjf g
    rw [classMap_apply, classMap_apply]
    refine Eq.trans ?_ (he g α hα _)
    congr 1
    refine Eq.trans ?_ (map_cocycleClass α (conjResHom j M g α hα) (continuous_res j hM)
      (continuous_res j hM) (pull f j hj hjf M c)).symm
    congr 1
    refine Subtype.ext (funext fun n ↦ ?_)
    rw [pull_apply, conjCocycle_apply]
    change M.ρ g _ = M.ρ g ((c : C((f : G →* Q).ker, M.V)) (kerIso f j hj hjf (α n)))
    congr 2
    exact Subtype.ext (hα n).symm

end Kernel

section Normalized

variable {f} (M : TopRep.{0} 𝕜 G)

omit [IsTopologicalGroup G] in
/-- `contZ2` in terms of `IsCocycle₂`. -/
theorem mem_contZ2_iff' {c : G × G → M.V} : c ∈ contZ2 M ↔ Continuous c ∧ IsCocycle₂ c := by
  refine and_congr_right fun _ ↦ forall₃_congr fun g h k ↦ ?_
  change M.ρ g (c (h, k)) - c (g * h, k) + c (g, h * k) - c (g, h) = 0 ↔
    c (g * h, k) + c (g, h) = M.ρ g (c (h, k)) + c (g, h * k)
  rw [sub_eq_zero, sub_add_eq_add_sub, sub_eq_iff_eq_add, eq_comm, add_comm (c (g, h))]

variable (f) in
/-- Continuous two-cocycles `c` of `G` with `c (g, n) = 0` for `n ∈ ker f`. -/
def normalized : Submodule 𝕜 (contZ2 M) where
  carrier := {c | IsNormalized (f : G →* Q).ker (c : G × G → M.V)}
  add_mem' {c d} hc hd g n := by
    change (c : G × G → M.V) (g, n) + (d : G × G → M.V) (g, n) = 0
    rw [hc g n, hd g n, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r c hc g n := by
    change r • (c : G × G → M.V) (g, n) = 0
    rw [hc g n, smul_zero]

variable {M} {W : TopRep.{0} 𝕜 Q}
  {ε : cocycles₁ 𝕜 (f : G →* Q).ker M.V →ₗ[𝕜] (TopRep.res (f : G →* Q) W).V}

/-- The edge value of a normalized cocycle at `g`. -/
def edge (ε : cocycles₁ 𝕜 (f : G →* Q).ker M.V →ₗ[𝕜] (TopRep.res (f : G →* Q) W).V)
    (c : normalized f M) (g : G) : W.V :=
  ε (fiber 𝕜 c.1.2.1 ((mem_contZ2_iff' M).1 c.1.2).2 c.2 g)

omit [IsTopologicalGroup G] in
/-- The edge value is additive in the cocycle. -/
theorem edge_add (c d : normalized f M) (g : G) : edge ε (c + d) g = edge ε c g + edge ε d g :=
  map_add ε (fiber 𝕜 c.1.2.1 ((mem_contZ2_iff' M).1 c.1.2).2 c.2 g)
    (fiber 𝕜 d.1.2.1 ((mem_contZ2_iff' M).1 d.1.2).2 d.2 g)

omit [IsTopologicalGroup G] in
/-- The edge value is linear in the cocycle. -/
theorem edge_smul (r : 𝕜) (c : normalized f M) (g : G) : edge ε (r • c) g = r • edge ε c g :=
  map_smul ε r (fiber 𝕜 c.1.2.1 ((mem_contZ2_iff' M).1 c.1.2).2 c.2 g)

variable [ContinuousSMul G M.V]

/-- The edge values form a crossed homomorphism. -/
theorem edge_mul (hε : IsClassMap ε) (c : normalized f M) (g h : G) :
    edge ε c (g * h) = edge ε c g + W.ρ (f g) (edge ε c h) :=
  hε.edge_mul c.1.2.1 ((mem_contZ2_iff' M).1 c.1.2).2 c.2 g h

/-- The edge value at `g` depends only on `f g`. -/
theorem edge_eq (hε : IsClassMap ε) (c : normalized f M) {g g' : G} (h : f g = f g') :
    edge ε c g = edge ε c g' := by
  have hn : g'⁻¹ * g ∈ (f : G →* Q).ker := by
    change f (g'⁻¹ * g) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have h1 := edge_mul hε c g' (g'⁻¹ * g)
  have h2 : edge ε c (g'⁻¹ * g) = 0 :=
    hε.edge_coe c.1.2.1 ((mem_contZ2_iff' M).1 c.1.2).2 c.2 ⟨_, hn⟩
  rwa [mul_inv_cancel_left, h2, map_zero, add_zero] at h1

variable [CompleteSpace 𝕜] [CompactSpace G] [T2Space Q] (hf : Function.Surjective f)
  [FiniteDimensional 𝕜 M.V] [T2Space M.V] [FiniteDimensional 𝕜 W.V]

omit [IsTopologicalGroup G] [ContinuousSMul G M.V] [CompleteSpace 𝕜] [FiniteDimensional 𝕜 M.V]
  [T2Space M.V] [FiniteDimensional 𝕜 W.V] in
include hf in
/-- `f` is a quotient map. -/
theorem isQuotientMap : Topology.IsQuotientMap f :=
  f.continuous.isClosedMap.isQuotientMap f.continuous hf

omit [CompactSpace G] [T2Space Q] in
/-- The edge values depend continuously on `g`. -/
theorem continuous_edge (hε : IsClassMap ε) (c : normalized f M) : Continuous (edge ε c) := by
  have : FiniteDimensional 𝕜 (TopRep.res (f : G →* Q) W).V := ‹FiniteDimensional 𝕜 W.V›
  refine hε.continuous_comp (fun g ↦ fiber 𝕜 c.1.2.1 ((mem_contZ2_iff' M).1 c.1.2).2 c.2 g) ?_
  exact c.1.2.1.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)

/-- The edge cocycle on `Q` of a normalized cocycle, linearly. -/
def edgeCocycle (hε : IsClassMap ε) : normalized f M →ₗ[𝕜] contZ1 W where
  toFun c := ⟨fun q ↦ edge ε c (Function.surjInv hf q), by
    constructor
    · refine (isQuotientMap hf).continuous_iff.2 ((continuous_edge hε c).congr fun g ↦ ?_)
      exact edge_eq hε c (Function.surjInv_eq hf _).symm
    · intro q r
      have h : edge ε c (Function.surjInv hf (q * r)) =
          edge ε c (Function.surjInv hf q * Function.surjInv hf r) := edge_eq hε c (by
        rw [map_mul, Function.surjInv_eq hf, Function.surjInv_eq hf, Function.surjInv_eq hf])
      dsimp only
      rw [h, edge_mul hε, Function.surjInv_eq hf]⟩
  map_add' c d := Subtype.ext (funext fun q ↦ edge_add c d _)
  map_smul' r c := Subtype.ext (funext fun q ↦ edge_smul r c _)

/-- Values of `edgeCocycle`. -/
theorem edgeCocycle_apply (hε : IsClassMap ε) (c : normalized f M) (g : G) :
    (edgeCocycle hf hε c : Q → W.V) (f g) = edge ε c g :=
  edge_eq hε c (Function.surjInv_eq hf _)

end Normalized

/-- Two quotients of the same module with the same kernel are isomorphic. -/
theorem nonempty_linearEquiv_of_ker_eq {R P X Y : Type*} [Ring R] [AddCommMonoid P] [Module R P]
    [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y] (A : P →ₗ[R] X) (B : P →ₗ[R] Y)
    (hA : Function.Surjective A) (hB : Function.Surjective B)
    (h : LinearMap.ker A = LinearMap.ker B) : Nonempty (X ≃ₗ[R] Y) := by
  let := Module.addCommMonoidToAddCommGroup R (M := P)
  let := Module.addCommMonoidToAddCommGroup R (M := X)
  let := Module.addCommMonoidToAddCommGroup R (M := Y)
  exact ⟨((A.quotKerEquivOfSurjective hA).symm.trans (Submodule.quotEquivOfEq _ _ h)).trans
    (B.quotKerEquivOfSurjective hB)⟩

section Main

variable [CompactSpace G] [T2Space Q] [CompleteSpace 𝕜] {f j}
  {M : TopRep.{0} 𝕜 G} [T2Space M.V] (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
  {M₀ : TopRep.{0} 𝕜 Q} [FiniteDimensional 𝕜 M₀.V] [T2Space M₀.V]
  {i : TopRep.res (f : G →* Q) M₀ ⟶ M} (hi : Function.Injective i.hom)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Q] [CompleteSpace 𝕜] [T2Space M.V]
  [FiniteDimensional 𝕜 M₀.V] [T2Space M₀.V] in
/-- `i` is equivariant along `f`. -/
theorem incl_equivariant (g : G) (m : M₀.V) : i.hom (M₀.ρ (f g) m) = M.ρ g (i.hom m) :=
  congr($(i.hom.isIntertwining' g) m)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Q] in
include hi in
/-- `i` is an embedding, as `M₀` is finite dimensional. -/
theorem isEmbedding_incl : Topology.IsEmbedding i.hom :=
  (LinearMap.isClosedEmbedding_of_injective (f := i.hom.toContinuousLinearMap.toLinearMap)
    (LinearMap.ker_eq_bot.2 hi)).isEmbedding

omit [IsTopologicalGroup G] in
include hM hi in
/-- The action of `Q` on `M₀` is continuous. -/
theorem continuous_action₀ (hf : Function.Surjective f) :
    Continuous fun x : Q × M₀.V ↦ M₀.ρ x.1 x.2 := by
  have hq : Topology.IsQuotientMap (Prod.map f (id : M₀.V → M₀.V)) :=
    (f.continuous.isProperMap.prodMap isProperMap_id).isClosedMap.isQuotientMap
      (f.continuous.prodMap continuous_id) (hf.prodMap Function.surjective_id)
  rw [hq.continuous_iff, (isEmbedding_incl hi).continuous_iff]
  have hc : Continuous fun x : G × M₀.V ↦ M.ρ x.1 (i.hom x.2) :=
    hM.comp (continuous_fst.prodMk ((isEmbedding_incl hi).continuous.comp continuous_snd))
  exact hc.congr fun x ↦ (incl_equivariant x.1 x.2).symm

variable (hiN : ∀ m : M.V, (∀ n ∈ (f : G →* Q).ker, M.ρ n m = m) → ∃ m₀, i.hom m₀ = m)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space Q] in
include hi hiN in
/-- A continuous function with values in `M ^ N` that is constant on the fibers of a quotient map
descends to a continuous function with values in `M₀`. -/
theorem exists_descend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : Topology.IsQuotientMap π) {F : X → M.V} (hF : Continuous F)
    (hfib : ∀ x x', π x = π x' → F x = F x')
    (hfix : ∀ x, ∀ n ∈ (f : G →* Q).ker, M.ρ n (F x) = F x) :
    ∃ F₀ : Y → M₀.V, Continuous F₀ ∧ ∀ x, i.hom (F₀ (π x)) = F x := by
  choose F₁ hF₁ using fun x ↦ hiN (F x) (hfix x)
  have h (x : X) : i.hom (F₁ (Function.surjInv hπ.surjective (π x))) = F x := by
    rw [hF₁]
    exact hfib _ _ (Function.surjInv_eq hπ.surjective _)
  refine ⟨fun y ↦ F₁ (Function.surjInv hπ.surjective y), ?_, h⟩
  rw [hπ.continuous_iff, (isEmbedding_incl hi).continuous_iff]
  exact hF.congr fun x ↦ (h x).symm

variable [IsTopologicalGroup Q] [LocallyCompactSpace Q] (hf : Function.Surjective f)

include hi hiN hf in
/-- **Inflated classes on cochains.** The class of a cocycle `F` is inflated from `H²(Q, M₀)`
exactly when `F` is cohomologous to a cocycle that depends only on the arguments modulo `ker f` and
has values invariant under `ker f`. -/
theorem mem_range_inflation_iff (F : contZ2 M) :
    cocycleClass₂ hM F ∈ LinearMap.range (ContinuousCohomology.map f i 2).hom.toLinearMap ↔
      ∃ c : G → M.V, Continuous c ∧
        (∀ (g h : G) (n n' : (f : G →* Q).ker),
          addD (F : G × G → M.V) c (g * n, h * n') = addD (F : G × G → M.V) c (g, h)) ∧
        ∀ (g h : G) (n : (f : G →* Q).ker),
          (n : G) • addD (F : G × G → M.V) c (g, h) = addD (F : G × G → M.V) c (g, h) := by
  have hM₀ := continuous_action₀ hM hi hf
  have hker (n : (f : G →* Q).ker) : f n = 1 := n.2
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨c₀, rfl⟩ := cocycleClass₂_surjective hM₀ y
    have hy' : cocycleClass₂ hM (⟨_, comp_mem_contZ2 f i c₀⟩ - F) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (map_cocycleClass₂ f i hM₀ hM c₀).symm.trans hy
    obtain ⟨b, hb, hbc⟩ := (cocycleClass₂_eq_zero_iff hM _).1 hy'
    have key (g h : G) : addD (F : G × G → M.V) b (g, h) =
        i.hom ((c₀ : Q × Q → M₀.V) (f g, f h)) := by
      rw [addD_apply]
      change _ + (M.ρ g (b h) - b (g * h) + b g) = _
      rw [← hbc g h]
      exact add_sub_cancel _ _
    refine ⟨b, hb, fun g h n n' ↦ ?_, fun g h n ↦ ?_⟩
    · rw [key, key, map_mul, map_mul, hker, hker, mul_one, mul_one]
    · rw [key]
      change M.ρ n _ = _
      rw [← incl_equivariant, hker, map_one]
      rfl
  · rintro ⟨c, hc, hmod, hfix⟩
    have : ContinuousSMul G M.V := ⟨hM⟩
    have hFc := (mem_contZ2_iff' M).1 F.2
    have hcoc := (mem_contZ2_iff' M).2 ⟨continuous_addD hFc.1 hc, isCocycle₂_addD hFc.2 c⟩
    have hq : Topology.IsQuotientMap (Prod.map f f) :=
      (f.continuous.prodMap f.continuous).isClosedMap.isQuotientMap
        (f.continuous.prodMap f.continuous) (hf.prodMap hf)
    have hdiv {g g' : G} (h : f g = f g') : g'⁻¹ * g ∈ (f : G →* Q).ker := by
      change f (g'⁻¹ * g) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    obtain ⟨c₀, hc₀, hic₀⟩ := exists_descend hi hiN hq hcoc.1 (fun x x' h ↦ by
      have h1 := hmod x'.1 x'.2 ⟨_, hdiv (congrArg Prod.fst h)⟩ ⟨_, hdiv (congrArg Prod.snd h)⟩
      simpa only [mul_inv_cancel_left] using h1) fun x n hn ↦ hfix x.1 x.2 ⟨n, hn⟩
    have hc₀Z : c₀ ∈ contZ2 M₀ := by
      refine ⟨hc₀, fun q r t ↦ hi ?_⟩
      obtain ⟨g, rfl⟩ := hf q
      obtain ⟨h, rfl⟩ := hf r
      obtain ⟨k, rfl⟩ := hf t
      have e (a b : G) : i.hom (c₀ (f a, f b)) = addD (F : G × G → M.V) c (a, b) := hic₀ (a, b)
      rw [← map_mul, ← map_mul]
      simp only [map_add, map_sub, map_zero, e]
      refine (congrArg (fun y : M.V ↦ y - _ + _ - _)
        (incl_equivariant (i := i) g (c₀ (f h, f k)))).trans ?_
      dsimp only
      rw [e]
      exact hcoc.2 g h k
    refine ⟨cocycleClass₂ hM₀ ⟨c₀, hc₀Z⟩, (map_cocycleClass₂ f i hM₀ hM ⟨c₀, hc₀Z⟩).trans ?_⟩
    rw [← sub_eq_zero, ← map_sub, cocycleClass₂_eq_zero_iff]
    refine ⟨c, hc, fun g h ↦ ?_⟩
    change i.hom (c₀ (f g, f h)) - (F : G × G → M.V) (g, h) = _
    rw [show i.hom (c₀ (f g, f h)) = _ from hic₀ (g, h)]
    exact add_sub_cancel_left _ _

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] [LocallyCompactSpace Q] in
include hi hiN hf in
/-- `H³(Q, M₀) = 0`, on cochains, in the form that `IsClassMap.exists_edge_eq` uses. -/
theorem three_vanishing (h3 : ∀ z : Q × Q × Q → M₀.V, Continuous z →
      (∀ g h k l : Q, M₀.ρ g (z (h, k, l)) - z (g * h, k, l) + z (g, h * k, l) -
        z (g, h, k * l) + z (g, h, k) = 0) →
      ∃ b : Q × Q → M₀.V, Continuous b ∧ ∀ g h k,
        M₀.ρ g (b (h, k)) - b (g * h, k) + b (g, h * k) - b (g, h) = z (g, h, k))
    (z : (G ⧸ (f : G →* Q).ker) × (G ⧸ (f : G →* Q).ker) × (G ⧸ (f : G →* Q).ker) → M.V)
    (hz : Continuous z) (hfix : ∀ x (n : (f : G →* Q).ker), (n : G) • z x = z x)
    (hcoc : ∀ g h k l : G, g • z (h, k, l) - z ((g * h : G), k, l) + z (g, (h * k : G), l) -
        z (g, h, (k * l : G)) + z (g, h, k) = 0) :
    ∃ β : (G ⧸ (f : G →* Q).ker) × (G ⧸ (f : G →* Q).ker) → M.V, Continuous β ∧
      (∀ x (n : (f : G →* Q).ker), (n : G) • β x = β x) ∧
        ∀ g h k : G, g • β (h, k) - β ((g * h : G), k) + β (g, (h * k : G)) - β (g, h) =
          z (g, h, k) := by
  have hc3 : Continuous (Prod.map f (Prod.map f f)) :=
    f.continuous.prodMap (f.continuous.prodMap f.continuous)
  have hq : Topology.IsQuotientMap (Prod.map f (Prod.map f f)) :=
    hc3.isClosedMap.isQuotientMap hc3 (hf.prodMap (hf.prodMap hf))
  have hmk {g g' : G} (h : f g = f g') : (g : G ⧸ (f : G →* Q).ker) = g' := by
    refine QuotientGroup.eq.2 ?_
    change f (g⁻¹ * g') = 1
    rw [map_mul, map_inv, h, inv_mul_cancel]
  have hmkc : Continuous (QuotientGroup.mk : G → G ⧸ (f : G →* Q).ker) :=
    QuotientGroup.continuous_mk
  obtain ⟨z₀, hz₀, hiz₀⟩ := exists_descend hi hiN hq
    (F := fun x : G × G × G ↦ z (x.1, x.2.1, x.2.2)) (by fun_prop) (fun x x' h ↦ by
      rw [hmk (congrArg Prod.fst h), hmk (congrArg (fun y ↦ y.2.1) h),
        hmk (congrArg (fun y ↦ y.2.2) h)]) fun x n hn ↦ hfix _ ⟨n, hn⟩
  have e (a b c : G) : i.hom (z₀ (f a, f b, f c)) = z (a, b, c) := hiz₀ (a, b, c)
  obtain ⟨b, hb, hbz⟩ := h3 z₀ hz₀ fun q r t u ↦ hi (by
    obtain ⟨g, rfl⟩ := hf q
    obtain ⟨h, rfl⟩ := hf r
    obtain ⟨k, rfl⟩ := hf t
    obtain ⟨l, rfl⟩ := hf u
    simp only [← map_mul f]
    simp only [map_add, map_sub, map_zero, e]
    refine (congrArg (fun y : M.V ↦ y - _ + _ - _ + _)
      (incl_equivariant (i := i) g (z₀ (f h, f k, f l)))).trans ?_
    dsimp only
    rw [e]
    exact hcoc g h k l)
  let fbar : G ⧸ (f : G →* Q).ker → Q := QuotientGroup.kerLift (f : G →* Q)
  have hfbar : Continuous fbar := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 f.continuous
  have hfg (g : G) : fbar g = f g := rfl
  refine ⟨fun x ↦ i.hom (b (fbar x.1, fbar x.2)),
    i.hom.cont.comp (hb.comp (by fun_prop)), fun x n ↦ ?_, fun g h k ↦ ?_⟩
  · change M.ρ n _ = _
    rw [← incl_equivariant, show f n = 1 from n.2, map_one]
    rfl
  · have h := congrArg i.hom (hbz (f g) (f h) (f k))
    rw [e] at h
    rw [← h]
    simp only [hfg, map_mul, map_add, map_sub]
    exact congrArg (fun y : M.V ↦ y - _ + _ - _) (incl_equivariant (i := i) g _).symm

variable [TotallyDisconnectedSpace G] [T2Space G] [IsTopologicalGroup N] [CompactSpace N]
  [FiniteDimensional 𝕜 M.V]
  (hj : Function.Injective j) (hjf : (j : N →* G).range = (f : G →* Q).ker)
  {W : TopRep.{0} 𝕜 Q} [FiniteDimensional 𝕜 W.V] [T2Space W.V]
  (hWc : Continuous fun x : Q × W.V ↦ W.ρ x.1 x.2)
  (e : continuousCohomology 1 (TopRep.res (j : N →* G) M) ≃ₗ[𝕜] W.V)

include hj hjf hi hiN hf hM hWc in
/-- **The middle graded piece of `H²`, for finite dimensional coefficients over a complete field.**
Let `1 → N → G → Q → 1` be an extension of profinite groups, `M` a finite dimensional continuous
representation of `G`, `M₀ ≅ M ^ N` and `W ≅ H¹(N, M)` as representations of `Q`. If
`H³(Q, M₀) = 0`, in the form that every continuous inhomogeneous three-cocycle is a coboundary,
then the kernel of restriction `H²(G, M) → H²(N, M)` modulo the image of inflation from `H²(Q, M₀)`
is isomorphic to `H¹(Q, W)`. -/
theorem nonempty_linearEquiv_of_three
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 1).hom x) = W.ρ (f g) (e x))
    (h3 : ∀ z : Q × Q × Q → M₀.V, Continuous z →
      (∀ g h k l : Q, M₀.ρ g (z (h, k, l)) - z (g * h, k, l) + z (g, h * k, l) -
        z (g, h, k * l) + z (g, h, k) = 0) →
      ∃ b : Q × Q → M₀.V, Continuous b ∧ ∀ g h k,
        M₀.ρ g (b (h, k)) - b (g * h, k) + b (g, h * k) - b (g, h) = z (g, h, k)) :
    Nonempty ((LinearMap.ker
        (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom.toLinearMap ⧸
      (LinearMap.range (ContinuousCohomology.map f i 2).hom.toLinearMap).comap (LinearMap.ker
        (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom.toLinearMap).subtype)
      ≃ₗ[𝕜] continuousCohomology 1 W) := by
  have : ContinuousSMul G M.V := ⟨hM⟩
  have : FiniteDimensional 𝕜 (TopRep.res (f : G →* Q) W).V := ‹FiniteDimensional 𝕜 W.V›
  have : T2Space (TopRep.res (f : G →* Q) W).V := ‹T2Space W.V›
  have hMN := continuous_res j hM
  have hN : IsClosed ((f : G →* Q).ker : Set G) := isClosed_singleton.preimage f.continuous
  have hε := isClassMap f j hj hjf hM e he
  set τ := kerIso f j hj hjf
  set res := (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) M)) 2).hom.toLinearMap
    with hres
  set infl := (ContinuousCohomology.map f i 2).hom.toLinearMap
  -- restriction on cocycles
  have hrescls (F : contZ2 M) : res (cocycleClass₂ hM F) =
      cocycleClass₂ hMN ⟨_, comp_mem_contZ2 j (𝟙 (TopRep.res (j : N →* G) M)) F⟩ :=
    map_cocycleClass₂ j (𝟙 _) hM hMN F
  -- the two maps out of normalized cocycles
  let A₀ : normalized f M →ₗ[𝕜] LinearMap.ker res :=
    (cocycleClass₂ hM ∘ₗ (normalized f M).subtype).codRestrict _ fun F ↦ by
      change res (cocycleClass₂ hM F) = 0
      rw [hrescls, cocycleClass₂_eq_zero_iff]
      refine ⟨0, continuous_const, fun n n' ↦ ?_⟩
      change (F.1 : G × G → M.V) (j n, j n') = _
      rw [show (F.1 : G × G → M.V) (j n, j n') = 0 from F.2 (j n) (τ n')]
      simp
  let A := ((LinearMap.range infl).comap (LinearMap.ker res).subtype).mkQ ∘ₗ A₀
  let B : normalized f M →ₗ[𝕜] continuousCohomology 1 W := cocycleClassₗ hWc ∘ₗ edgeCocycle hf hε
  have hA : Function.Surjective A := by
    refine (Submodule.mkQ_surjective _).comp fun x ↦ ?_
    obtain ⟨x, hx⟩ := x
    obtain ⟨F, rfl⟩ := cocycleClass₂_surjective hM x
    have hFc := (mem_contZ2_iff' M).1 F.2
    rw [LinearMap.mem_ker, hrescls, cocycleClass₂_eq_zero_iff] at hx
    obtain ⟨a, ha, haF⟩ := hx
    obtain ⟨b, hb, hbF⟩ := exists_normalized hN hFc.1 hFc.2 (fun n ↦ a (τ.symm n))
      (ha.comp τ.symm.continuous) fun n n' ↦ by
        have := haF (τ.symm n) (τ.symm n')
        change (F : G × G → M.V) (j (τ.symm n), j (τ.symm n')) =
          M.ρ (j (τ.symm n)) (a (τ.symm n')) - a (τ.symm n * τ.symm n') + a (τ.symm n) at this
        rw [apply_kerIso_symm f j hj hjf n, apply_kerIso_symm f j hj hjf n'] at this
        rw [this, map_mul]
        rfl
    refine ⟨⟨⟨_, (mem_contZ2_iff' M).2 ⟨continuous_addD hFc.1 hb, isCocycle₂_addD hFc.2 b⟩⟩, hbF⟩,
      Subtype.ext ?_⟩
    change cocycleClass₂ hM _ = cocycleClass₂ hM F
    rw [← sub_eq_zero, ← map_sub, cocycleClass₂_eq_zero_iff]
    exact ⟨b, hb, fun g h ↦ add_sub_cancel_left _ _⟩
  have hB : Function.Surjective B := fun x ↦ by
    obtain ⟨α, rfl⟩ := cocycleClass_surjective hWc x
    let fbar : G ⧸ (f : G →* Q).ker → Q := QuotientGroup.kerLift (f : G →* Q)
    have hfbar : Continuous fbar :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 f.continuous
    obtain ⟨F, hFc, hF, h0, hFα⟩ := hε.exists_edge_eq hN (three_vanishing hi hiN hf h3)
      (fun q ↦ (α : Q → W.V) (fbar q)) (α.2.1.comp hfbar) fun g h ↦ by
        change (α : Q → W.V) (f (g * h)) = _
        rw [map_mul, α.2.2]
        rfl
    refine ⟨⟨⟨F, (mem_contZ2_iff' M).2 ⟨hFc, hF⟩⟩, h0⟩, congrArg (cocycleClass hWc) ?_⟩
    refine Subtype.ext (funext fun q ↦ ?_)
    obtain ⟨g, rfl⟩ := hf q
    rw [edgeCocycle_apply]
    exact hFα g
  have hAB : LinearMap.ker A = LinearMap.ker B := by
    ext F
    have hFc := (mem_contZ2_iff' M).1 F.1.2
    have h1 : F ∈ LinearMap.ker A ↔ cocycleClass₂ hM F ∈ LinearMap.range infl := by
      rw [LinearMap.mem_ker]
      exact Submodule.Quotient.mk_eq_zero _
    have h2 : F ∈ LinearMap.ker B ↔ ∃ v : W.V, ∀ g, edge (classMap f j hj hjf hM e) F g =
        W.ρ (f g) v - v := by
      rw [LinearMap.mem_ker]
      constructor
      · intro h
        obtain ⟨v, hv⟩ := coboundary_of_cocycleClass_eq_zero hWc _ h
        exact ⟨v, fun g ↦ by rw [← edgeCocycle_apply hf hε, hv]⟩
      · rintro ⟨v, hv⟩
        rw [← cocycleClass_coboundary hWc v]
        refine congrArg (cocycleClass hWc) (Subtype.ext (funext fun q ↦ ?_))
        obtain ⟨g, rfl⟩ := hf q
        rw [edgeCocycle_apply, hv]
    rw [h1, h2, mem_range_inflation_iff hM hi hiN hf]
    constructor
    · rintro ⟨c, hc, hmod, hfix⟩
      refine hε.edge_eq_of_inflated hFc.1 hFc.2 F.2 (isCocycle₂_addD hFc.2 c) hmod hfix
        (fun g ↦ -c g) hc.neg ?_
      rw [addD_addD]
      funext p
      simp [addD]
    · rintro ⟨v, hv⟩
      obtain ⟨c, hc, hc0, hc1⟩ := hε.exists_descends hN hFc.1 hFc.2 F.2 v hv
      exact ⟨c, hc, descends_of_vanishes (isCocycle₂_addD hFc.2 c) hc0 hc1⟩
  exact nonempty_linearEquiv_of_ker_eq A B hA hB hAB

end Main

end

end SectionConjecture.Standard.HochschildSerreMiddle
