import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Algebra
import SectionConjecture.Foundations.HochschildSerreSurjective

/-!
# The Hochschild–Serre cochain construction for finite dimensional coefficients

Let `N` be a closed normal subgroup of a profinite group `G` and `M` a finite dimensional
continuous representation of `G` over a complete field `𝕜`. The files
`Foundations/HochschildSerreEdge.lean` and `Foundations/HochschildSerreSurjective.lean` construct
the map `H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` for discrete `M` on explicit cochains. This file carries
the same construction out for `M` finite dimensional over `𝕜`, with its topology.

The group `H¹(N, M)` enters through a linear map `ε : Z¹(N, M) → V` onto a finite dimensional
representation `V` of `G`, whose kernel is the space of coboundaries and which takes conjugation
to the action of `G` (`IsClassMap`).

Discreteness of the coefficients was used for the continuity of three choices. Here they are
continuous since `Z¹(N, M)`, with the compact-open topology, is a finite dimensional Hausdorff
space (`IsClassMap.finiteDimensional`), and a linear map from such a space to a topological vector
space is continuous:

* `ε` of a jointly continuous family of cocycles (`IsClassMap.continuous_comp`);
* primitives of a jointly continuous family of coboundaries (`exists_continuous_primitives`);
* representatives of classes (`IsClassMap.exists_section`).

The results, for cocycles *normalized along `N`* (`f (g, n) = 0` for `n ∈ N`), are

* `exists_normalized`: a two-cocycle whose restriction to `N` is a coboundary is cohomologous to
  a normalized one;
* `IsClassMap.exists_descends`: if the edge cocycle `g ↦ ε (f (·, g))` is a coboundary, `f` is
  cohomologous to a cocycle inflated from `G ⧸ N`;
* `IsClassMap.edge_eq_of_inflated`: the converse;
* `IsClassMap.exists_edge_eq`: every continuous one-cocycle of `G ⧸ N` with values in `V` is an edge
  cocycle, when `H³(G ⧸ N, M ^ N) = 0`.

References: G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math.
Soc. 74 (1953), 110–134; J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Springer, 2008, Theorem 2.4.1.
-/

namespace SectionConjecture.Standard.HochschildSerreMiddle

open TauCeti groupCohomology SectionConjecture.Foundations.HochschildSerre

section Choices

variable (𝕜 : Type) [NontriviallyNormedField 𝕜] {G : Type} [Group G] [TopologicalSpace G]
  (N : Subgroup G) (M : Type) [AddCommGroup M] [Module 𝕜 M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul 𝕜 M]
  [DistribMulAction G M] [SMulCommClass G 𝕜 M]

/-- Continuous one-cocycles on `N` with values in `M`, with the compact-open topology. -/
def cocycles₁ : Submodule 𝕜 C(N, M) where
  carrier := {c | IsCocycle₁ c}
  add_mem' {c d} hc hd n n' := by
    have h1 := hc n n'
    have h2 := hd n n'
    simp only [ContinuousMap.add_apply, h1, h2, smul_add]
    abel
  zero_mem' n n' := by simp
  smul_mem' r c hc n n' := by
    have h1 := hc n n'
    simp only [ContinuousMap.smul_apply, h1, smul_add, Subgroup.smul_def, smul_comm]

variable [ContinuousSMul G M]

/-- The coboundary `n ↦ n • m - m`, as a linear map from `M` to continuous functions on `N`. -/
def coboundaryₗ : M →ₗ[𝕜] C(N, M) where
  toFun m := ⟨fun n ↦ (n : G) • m - m, by fun_prop⟩
  map_add' m m' := by
    ext n
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, smul_add]
    abel
  map_smul' r m := by
    ext n
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_sub, smul_comm,
      RingHom.id_apply]

/-- Values of `coboundaryₗ`. -/
@[simp]
theorem coboundaryₗ_apply (m : M) (n : N) : coboundaryₗ 𝕜 N M m n = (n : G) • m - m := rfl

variable {𝕜 N M} [IsTopologicalGroup G] [N.Normal]

/-- The conjugate `n ↦ g • c (g⁻¹ n g)` of a one-cocycle `c` on `N`. -/
def conjCocycle (g : G) (c : cocycles₁ 𝕜 N M) : cocycles₁ 𝕜 N M :=
  ⟨⟨fun n ↦ g • (c : C(N, M)) (conjInv g n),
    have hc : Continuous fun n : N ↦ conjInv g n :=
      continuous_induced_rng.2 (by simp only [Function.comp_def, coe_conjInv]; fun_prop)
    by fun_prop⟩, fun n n' ↦ by
    have hc : IsCocycle₁ (c : C(N, M)) := c.2
    have e : conjInv g (n * n') = conjInv g n * conjInv g n' := Subtype.ext (by simp [mul_assoc])
    change g • (c : C(N, M)) (conjInv g (n * n')) = _
    rw [e, hc, smul_add]
    congr 1
    rw [Subgroup.smul_def, Subgroup.smul_def, smul_smul, mul_coe_conjInv, mul_smul]
    rfl⟩

/-- Values of `conjCocycle`. -/
@[simp]
theorem conjCocycle_apply (g : G) (c : cocycles₁ 𝕜 N M) (n : N) :
    (conjCocycle g c : C(N, M)) n = g • (c : C(N, M)) (conjInv g n) := rfl

end Choices

section ClassMap

variable (𝕜 : Type) [NontriviallyNormedField 𝕜] {G : Type} [Group G] [TopologicalSpace G]
  {N : Subgroup G} {M : Type} [AddCommGroup M] [Module 𝕜 M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul 𝕜 M]
  [DistribMulAction G M] [SMulCommClass G 𝕜 M] [ContinuousSMul G M]
  [CompleteSpace 𝕜] [T2Space M] [FiniteDimensional 𝕜 M]

include 𝕜 in
/-- **A continuous choice of primitives.** If each member of a jointly continuous family of
functions on `N` is a coboundary, the primitives can be chosen to depend continuously on the
parameter. -/
theorem exists_continuous_primitives {X : Type} [TopologicalSpace X] {Φ : X → N → M}
    (hΦ : Continuous fun q : X × N ↦ Φ q.1 q.2)
    (h : ∀ x, ∃ m : M, ∀ n : N, Φ x n = (n : G) • m - m) :
    ∃ F : X → M, Continuous F ∧ ∀ x (n : N), Φ x n = (n : G) • F x - F x := by
  let δ := coboundaryₗ 𝕜 N M
  obtain ⟨r, hr⟩ := δ.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  have hrc : Continuous r := r.continuous_of_finiteDimensional
  let Ψ : X → LinearMap.range δ := fun x ↦ ⟨ContinuousMap.curry ⟨_, hΦ⟩ x, by
    obtain ⟨m, hm⟩ := h x
    exact ⟨m, ContinuousMap.ext fun n ↦ (hm n).symm⟩⟩
  have hΨ : Continuous Ψ := (ContinuousMap.curry ⟨_, hΦ⟩).continuous.subtype_mk _
  refine ⟨fun x ↦ r (Ψ x), hrc.comp hΨ, fun x n ↦ ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun hr (Ψ x))
  exact (DFunLike.congr_fun this n).symm

variable [IsTopologicalGroup G] [N.Normal] {V : Type} [AddCommGroup V] [Module 𝕜 V]
  [DistribMulAction G V]

variable {𝕜} in
/-- A linear map `ε : Z¹(N, M) → V` identifies `V` with `H¹(N, M)` when it is onto, its kernel is
the space of coboundaries, and it takes conjugation by `g ∈ G` to the action of `g`. -/
structure IsClassMap (ε : cocycles₁ 𝕜 N M →ₗ[𝕜] V) : Prop where
  surjective : Function.Surjective ε
  eq_zero_iff : ∀ c, ε c = 0 ↔ ∃ m : M, ∀ n : N, (c : C(N, M)) n = (n : G) • m - m
  conj : ∀ (g : G) (c : cocycles₁ 𝕜 N M), ε (conjCocycle g c) = g • ε c

variable {𝕜} {ε : cocycles₁ 𝕜 N M →ₗ[𝕜] V} (hε : IsClassMap ε) [FiniteDimensional 𝕜 V]

include hε

omit [T2Space M] [CompleteSpace 𝕜] in
/-- `Z¹(N, M)` is finite dimensional when `H¹(N, M)` is. -/
theorem IsClassMap.finiteDimensional : FiniteDimensional 𝕜 (cocycles₁ 𝕜 N M) := by
  have h1 : (LinearMap.ker ε).map (cocycles₁ 𝕜 N M).subtype ≤
      LinearMap.range (coboundaryₗ 𝕜 N M) := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨m, hm⟩ := (hε.eq_zero_iff c).1 hc
    exact ⟨m, ContinuousMap.ext fun n ↦ (hm n).symm⟩
  have h2 : FiniteDimensional 𝕜 ((LinearMap.ker ε).map (cocycles₁ 𝕜 N M).subtype) :=
    Submodule.finiteDimensional_of_le h1
  have h3 : FiniteDimensional 𝕜 (LinearMap.ker ε) :=
    Module.Finite.equiv ((LinearMap.ker ε).equivMapOfInjective _
      (cocycles₁ 𝕜 N M).injective_subtype).symm
  have h4 : FiniteDimensional 𝕜 (cocycles₁ 𝕜 N M ⧸ LinearMap.ker ε) :=
    Module.Finite.equiv ε.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker ε)

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V]

/-- The classes of a jointly continuous family of cocycles depend continuously on the
parameter. -/
theorem IsClassMap.continuous_comp {X : Type} [TopologicalSpace X] (Φ : X → cocycles₁ 𝕜 N M)
    (hΦ : Continuous fun q : X × N ↦ (Φ q.1 : C(N, M)) q.2) : Continuous fun x ↦ ε (Φ x) := by
  have := hε.finiteDimensional
  have hc : Continuous Φ := Topology.IsInducing.subtypeVal.continuous_iff.2
    (ContinuousMap.curry ⟨_, hΦ⟩).continuous
  exact ε.continuous_of_finiteDimensional.comp hc

omit [T2Space M] [FiniteDimensional 𝕜 M] in
/-- Representatives of classes, chosen linearly and jointly continuously. -/
theorem IsClassMap.exists_section [T2Space V] [CompactSpace N] : ∃ R : V →ₗ[𝕜] cocycles₁ 𝕜 N M,
    (∀ v, ε (R v) = v) ∧ Continuous fun q : N × V ↦ (R q.2 : C(N, M)) q.1 := by
  obtain ⟨R, hR⟩ := ε.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hε.surjective)
  refine ⟨R, LinearMap.congr_fun hR, ?_⟩
  have hc : Continuous R := R.continuous_of_finiteDimensional
  exact (continuous_subtype_val.comp (hc.comp continuous_snd)).eval continuous_fst

end ClassMap

section Normalize

variable {G : Type} [Group G] {M : Type} [AddCommGroup M] [DistribMulAction G M]

/-- The two-cochain `f` plus the coboundary of `b`. -/
def addD (f : G × G → M) (b : G → M) : G × G → M :=
  fun p ↦ f p + (p.1 • b p.2 - b (p.1 * p.2) + b p.1)

/-- Values of `addD`. -/
theorem addD_apply (f : G × G → M) (b : G → M) (g h : G) :
    addD f b (g, h) = f (g, h) + (g • b h - b (g * h) + b g) := rfl

/-- Adding coboundaries is additive in the one-cochain. -/
theorem addD_addD (f : G × G → M) (b b' : G → M) :
    addD (addD f b) b' = addD f (fun g ↦ b g + b' g) := by
  funext p
  simp only [addD, smul_add]
  abel

/-- A cocycle stays a cocycle when a coboundary is added. -/
theorem isCocycle₂_addD {f : G × G → M} (hf : IsCocycle₂ f) (b : G → M) :
    IsCocycle₂ (addD f b) := fun g h j ↦ by
  have h1 := hf g h j
  simp only [addD_apply, smul_add, smul_sub, smul_smul, mul_assoc]
  linear_combination (norm := abel) h1

/-- A cocycle that vanishes as soon as one argument lies in `N` depends only on the classes of its
arguments modulo `N`, and has values in `M ^ N`. -/
theorem descends_of_vanishes {N : Subgroup G} [N.Normal] {f : G × G → M} (hc : IsCocycle₂ f)
    (h0 : IsNormalized N f) (h1 : ∀ (n : N) (g : G), f (n, g) = 0) :
    (∀ (g h : G) (n n' : N), f (g * n, h * n') = f (g, h)) ∧
      ∀ (g h : G) (n : N), (n : G) • f (g, h) = f (g, h) := by
  have hright : ∀ (g h : G) (n n' : N), f (g * n, h * n') = f (g, h) := fun g h n n' ↦ by
    rw [h0.apply_mul_coe hc, h0.mul_coe_apply hc, h1, smul_zero, zero_add, h0.coe_mul_apply hc]
  refine ⟨hright, fun g h n ↦ ?_⟩
  have := hc n g h
  rw [h1, h1, add_zero, add_zero, ← mul_coe_conjInv] at this
  have h2 := hright g h (conjInv g n) 1
  rw [OneMemClass.coe_one, mul_one] at h2
  rw [h2] at this
  exact this.symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul G M]

/-- Adding the coboundary of a continuous cochain preserves continuity. -/
theorem continuous_addD {f : G × G → M} (hf : Continuous f) {b : G → M} (hb : Continuous b) :
    Continuous (addD f b) := by
  unfold addD
  fun_prop

variable [CompactSpace G] [TotallyDisconnectedSpace G] {N : Subgroup G} [N.Normal]

/-- **Normalization.** A two-cocycle whose restriction to a closed normal subgroup `N` is a
coboundary is cohomologous to one that is normalized along `N`. -/
theorem exists_normalized (hN : IsClosed (N : Set G)) {f : G × G → M} (hfc : Continuous f)
    (hf : IsCocycle₂ f) (a : N → M) (ha : Continuous a)
    (hfa : ∀ n n' : N, f (n, n') = (n : G) • a n' - a (n * n') + a n) :
    ∃ b : G → M, Continuous b ∧ IsNormalized N (addD f b) := by
  obtain ⟨s, hs_cont, hs, hs1⟩ := exists_continuous_section N hN
  have hsq : Continuous fun g : G ↦ s g := hs_cont.comp QuotientGroup.continuous_mk
  have hsN : ∀ n : N, s (n : G) = 1 := fun n ↦ by
    rw [← hs1]
    congr 1
    exact (QuotientGroup.eq_one_iff _).2 n.2
  have hkN : ∀ g : G, (s g)⁻¹ * g ∈ N := fun g ↦ QuotientGroup.eq.1 (hs g)
  let k : G → N := fun g ↦ ⟨(s g)⁻¹ * g, hkN g⟩
  have hk : Continuous k := continuous_induced_rng.2 (hsq.inv.mul continuous_id)
  have hkn : ∀ n : N, k n = n := fun n ↦ Subtype.ext (by simp [k, hsN])
  -- first step: kill the restriction to `N × N`
  let f₁ := addD f (fun g ↦ -a (k g))
  have hf₁ : ∀ n n' : N, f₁ (n, n') = 0 := fun n n' ↦ by
    have hkm : k ((n : G) * n') = n * n' := by rw [← Subgroup.coe_mul, hkn]
    simp only [f₁, addD_apply, hkn, hkm, smul_neg, hfa n n']
    abel
  have hf₁coc : IsCocycle₂ f₁ := isCocycle₂_addD hf _
  have hf₁c : Continuous f₁ := continuous_addD hfc (ha.comp hk).neg
  -- second step: make it vanish on `G × N`
  let b₂ : G → M := fun g ↦ f₁ (s g, (s g)⁻¹ * g)
  have hb₂ : Continuous b₂ := hf₁c.comp (hsq.prodMk (hsq.inv.mul continuous_id))
  refine ⟨fun g ↦ -a (k g) + b₂ g, (ha.comp hk).neg.add hb₂, fun g n ↦ ?_⟩
  rw [← addD_addD]
  change addD f₁ b₂ (g, n) = 0
  have hbn : b₂ n = 0 := by
    simp only [b₂, hsN, inv_one, one_mul]
    simpa using hf₁ 1 n
  have hsg : s ((g * n : G) : G ⧸ N) = s g := by rw [QuotientGroup.mk_mul_of_mem g n.2]
  have hc := hf₁coc (s g) ((s g)⁻¹ * g) n
  rw [mul_inv_cancel_left] at hc
  have h0 : f₁ ((s g)⁻¹ * g, n) = 0 := hf₁ ⟨_, hkN g⟩ n
  rw [h0, smul_zero, mul_assoc] at hc
  simp only [addD_apply, hbn, smul_zero, zero_sub]
  simp only [b₂, hsg]
  linear_combination (norm := abel) hc

end Normalize

section Edge

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {N : Subgroup G} [N.Normal]
  {M : Type} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul 𝕜 M] [T2Space M] [FiniteDimensional 𝕜 M]
  [DistribMulAction G M] [SMulCommClass G 𝕜 M] [ContinuousSMul G M]
  {V : Type} [AddCommGroup V] [Module 𝕜 V] [DistribMulAction G V]

variable (𝕜) in
/-- The one-cocycle `n ↦ f (n, g)` on `N` attached to a normalized continuous two-cocycle. -/
def fiber {f : G × G → M} (hfc : Continuous f) (hf : IsCocycle₂ f) (h0 : IsNormalized N f)
    (g : G) : cocycles₁ 𝕜 N M :=
  ⟨⟨fun n ↦ f (n, g), by fun_prop⟩, h0.isCocycle₁ hf g⟩

omit [CompleteSpace 𝕜] [IsTopologicalGroup G] [CompactSpace G] [T2Space M]
  [FiniteDimensional 𝕜 M] [ContinuousSMul G M] in
/-- Values of `fiber`. -/
@[simp]
theorem fiber_apply {f : G × G → M} (hfc : Continuous f) (hf : IsCocycle₂ f)
    (h0 : IsNormalized N f) (g : G) (n : N) : (fiber 𝕜 hfc hf h0 g : C(N, M)) n = f (n, g) :=
  rfl

variable {ε : cocycles₁ 𝕜 N M →ₗ[𝕜] V} (hε : IsClassMap ε)
include hε

omit [CompleteSpace 𝕜] [CompactSpace G] [T2Space M] [FiniteDimensional 𝕜 M] in
/-- The edge values `ε (f (·, g))` form a crossed homomorphism. -/
theorem IsClassMap.edge_mul {f : G × G → M} (hfc : Continuous f) (hf : IsCocycle₂ f)
    (h0 : IsNormalized N f) (g h : G) :
    ε (fiber 𝕜 hfc hf h0 (g * h)) =
      ε (fiber 𝕜 hfc hf h0 g) + g • ε (fiber 𝕜 hfc hf h0 h) := by
  rw [← hε.conj g (fiber 𝕜 hfc hf h0 h), ← sub_eq_zero, ← map_add,
    ← map_sub, hε.eq_zero_iff]
  refine ⟨-f (g, h), fun n ↦ ?_⟩
  change f (n, g * h) - (f (n, g) + g • f ((conjInv g n : N), h)) = _
  rw [h0.apply_mul hf, smul_neg]
  abel

omit [CompleteSpace 𝕜] [CompactSpace G] [T2Space M] [FiniteDimensional 𝕜 M] in
/-- The edge values vanish on `N`. -/
theorem IsClassMap.edge_coe {f : G × G → M} (hfc : Continuous f) (hf : IsCocycle₂ f)
    (h0 : IsNormalized N f) (n : N) : ε (fiber 𝕜 hfc hf h0 n) = 0 := by
  rw [hε.eq_zero_iff]
  exact ⟨0, fun n' ↦ by simp [h0 (n' : G) n]⟩

/-- **The kernel of the edge map.** If the edge cocycle of a normalized cocycle `f` is a
coboundary, `f` is cohomologous to a cocycle that vanishes as soon as one argument lies in `N`. -/
theorem IsClassMap.exists_descends [TotallyDisconnectedSpace G] (hN : IsClosed (N : Set G))
    {f : G × G → M} (hfc : Continuous f) (hf : IsCocycle₂ f) (h0 : IsNormalized N f) (v : V)
    (hv : ∀ g, ε (fiber 𝕜 hfc hf h0 g) = g • v - v) :
    ∃ c : G → M, Continuous c ∧ IsNormalized N (addD f c) ∧
      ∀ (n : N) (g : G), addD f c (n, g) = 0 := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  obtain ⟨c₀, rfl⟩ := hε.surjective v
  have hc₀ : IsCocycle₁ (c₀ : C(N, M)) := c₀.2
  have hc₀c : Continuous (c₀ : C(N, M)) := (c₀ : C(N, M)).continuous
  let Φ : G → N → M := fun g n ↦ f (n, g) - (g • (c₀ : C(N, M)) (conjInv g n) - (c₀ : C(N, M)) n)
  have hconj : Continuous fun p : G × N ↦ conjInv p.1 p.2 :=
    continuous_induced_rng.2 (by simp only [Function.comp_def, coe_conjInv]; fun_prop)
  have hΦc : Continuous fun p : G × N ↦ Φ p.1 p.2 := by fun_prop
  have hΦ : ∀ g : G, ∃ m : M, ∀ n : N, Φ g n = (n : G) • m - m := fun g ↦ by
    have h := hv g
    rw [← hε.conj g c₀, ← sub_eq_zero, ← map_sub, ← map_sub,
      hε.eq_zero_iff] at h
    exact h
  obtain ⟨F, hF, hFΦ⟩ := exists_continuous_primitives 𝕜 hΦc hΦ
  have hconj1 : ∀ n : N, conjInv 1 n = n := fun n ↦ Subtype.ext (by simp)
  have hF1 : ∀ n : N, (n : G) • F 1 = F 1 := fun n ↦ by
    have h01 : f (n, 1) = 0 := by simpa using h0 (n : G) 1
    have := hFΦ 1 n
    simp only [Φ, hconj1, one_smul, sub_self, h01] at this
    exact sub_eq_zero.1 this.symm
  let F' : G → M := fun g ↦ F g - F 1
  have hF'Φ : ∀ (g : G) (n : N), Φ g n = (n : G) • F' g - F' g := fun g n ↦ by
    simp only [F', smul_sub, hF1, hFΦ g n]
    abel
  have hF'1 : F' 1 = 0 := sub_self _
  -- the continuous section and the correcting cochain
  obtain ⟨s, hs_cont, hs, hs1⟩ := exists_continuous_section N hN
  have hsq : Continuous fun g : G ↦ s g := hs_cont.comp QuotientGroup.continuous_mk
  have hsN : ∀ n : N, s (n : G) = 1 := fun n ↦ by
    rw [← hs1]
    congr 1
    exact (QuotientGroup.eq_one_iff _).2 n.2
  have hkN : ∀ g : G, (s g)⁻¹ * g ∈ N := fun g ↦ QuotientGroup.eq.1 (hs g)
  let k : G → N := fun g ↦ ⟨(s g)⁻¹ * g, hkN g⟩
  have hk : Continuous k := continuous_induced_rng.2 (hsq.inv.mul continuous_id)
  have hkN' : ∀ n : N, k n = n := fun n ↦ Subtype.ext (by simp [k, hsN])
  have hsk : ∀ g : G, s g * (k g : G) = g := fun g ↦ by simp [k]
  let c : G → M := fun g ↦ -F' (s g) + s g • (c₀ : C(N, M)) (k g)
  have hcc : Continuous c := ((hF.comp hsq).sub continuous_const).neg.add
    (hsq.smul (hc₀c.comp hk))
  have hcN : ∀ n : N, c n = (c₀ : C(N, M)) n := fun n ↦ by
    simp only [c, hsN, hkN', hF'1, neg_zero, zero_add, one_smul]
  have hcmul : ∀ (g : G) (n : N), c (g * n) = c g + g • (c₀ : C(N, M)) n := fun g n ↦ by
    have hsg : s ((g * n : G) : G ⧸ N) = s g := by rw [QuotientGroup.mk_mul_of_mem g n.2]
    have hkmul : k (g * n) = k g * n := Subtype.ext (by simp [k, mul_assoc])
    simp only [c]
    rw [hkmul, hsg, hc₀, smul_add, Subgroup.smul_def, smul_smul, hsk]
    abel
  have h0' : IsNormalized N (addD f c) := fun g n ↦ by
    simp only [addD_apply, h0 g n, hcmul, hcN]
    abel
  -- the new cocycle vanishes at `(n, t)` for `t` in the image of the section
  have hst : ∀ (n : N) (q : G ⧸ N), addD f c (n, s q) = 0 := fun n q ↦ by
    have hsq' : s ((s q : G) : G ⧸ N) = s q := by rw [hs]
    have hk1 : k (s q) = 1 := Subtype.ext (by simp [k, hsq'])
    have hct : c (s q) = -F' (s q) := by
      simp only [c, hsq', hk1, map_one_of_isCocycle₁ hc₀, smul_zero, add_zero]
    have hnt : c ((n : G) * s q) = c (s q) + s q • (c₀ : C(N, M)) (conjInv (s q) n) := by
      rw [← mul_coe_conjInv, hcmul]
    have := hF'Φ (s q) n
    simp only [Φ] at this
    simp only [addD_apply, hnt, hcN, hct, smul_neg]
    linear_combination (norm := abel) this
  refine ⟨c, hcc, h0', fun n g ↦ ?_⟩
  have h := h0'.apply_mul (isCocycle₂_addD hf c) (s g) (k g) n
  rw [hsk, h0' _ (k g), h0' (s g) (k g), hst, smul_zero] at h
  simpa using h

omit [CompleteSpace 𝕜] [CompactSpace G] [T2Space M] [FiniteDimensional 𝕜 M] in
/-- **Inflated classes have trivial edge cocycle.** If a normalized cocycle `f` differs by the
coboundary of `c` from a cocycle `f₀` with values in `M ^ N` that depends only on the classes modulo
`N`, its edge cocycle is a coboundary. -/
theorem IsClassMap.edge_eq_of_inflated {f f₀ : G × G → M} (hfc : Continuous f)
    (hf : IsCocycle₂ f) (h0 : IsNormalized N f) (hf₀ : IsCocycle₂ f₀)
    (hmod : ∀ (g h : G) (n n' : N), f₀ (g * n, h * n') = f₀ (g, h))
    (hfix : ∀ (g h : G) (n : N), (n : G) • f₀ (g, h) = f₀ (g, h)) (c : G → M) (hc : Continuous c)
    (hfc₀ : f = addD f₀ c) : ∃ v : V, ∀ g, ε (fiber 𝕜 hfc hf h0 g) = g • v - v := by
  -- normalize `f₀` by the constant cochain `f₀ (1, 1)`
  let m := f₀ (1, 1)
  have hm (n : N) : (n : G) • m = m := hfix 1 1 n
  let c₁ : G → M := fun g ↦ c g + m
  have hc₁ : Continuous c₁ := hc.add continuous_const
  have hr (g : G) (n : N) : f₀ (g, n) = g • m := by
    have h1 := hmod g 1 1 n
    rw [OneMemClass.coe_one, mul_one, one_mul] at h1
    rw [h1]
    have := hf₀ g 1 1
    simp only [mul_one] at this
    exact add_right_cancel this
  have hl (g : G) (n : N) : f₀ (n, g) = m := by
    have h1 := hmod 1 g n 1
    rw [OneMemClass.coe_one, mul_one, one_mul] at h1
    rw [h1]
    have := hf₀ 1 1 g
    simp only [one_mul, one_smul] at this
    exact (add_left_cancel this).symm
  have hcn : ∀ (g : G) (n : N), c₁ (g * n) = c₁ g + g • c₁ n := fun g n ↦ by
    have := h0 g n
    rw [hfc₀, addD_apply, hr] at this
    simp only [c₁, smul_add]
    linear_combination (norm := abel) -this
  let cN : cocycles₁ 𝕜 N M := ⟨⟨fun n : N ↦ c₁ n, by fun_prop⟩, fun n n' ↦ by
    change c₁ ((n : G) * n') = (n : G) • c₁ n' + c₁ n
    rw [hcn, add_comm]⟩
  refine ⟨-ε cN, fun g ↦ ?_⟩
  rw [smul_neg, ← hε.conj g cN, sub_neg_eq_add, ← sub_eq_zero, ← map_neg,
    ← map_add, ← map_sub, hε.eq_zero_iff]
  refine ⟨c₁ g, fun n ↦ ?_⟩
  change f (n, g) - (-(g • c₁ (conjInv g n : N)) + c₁ n) = _
  have h2 := hcn g (conjInv g n)
  rw [mul_coe_conjInv] at h2
  have h3 : f (n, g) = (n : G) • c₁ g - c₁ (n * g) + c₁ n := by
    rw [hfc₀, addD_apply, hl]
    simp only [c₁, smul_add, hm]
    abel
  rw [h3, h2]
  abel

end Edge

section Surjective

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {N : Subgroup G} [N.Normal]
  {M : Type} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul 𝕜 M] [T2Space M] [FiniteDimensional 𝕜 M]
  [DistribMulAction G M] [SMulCommClass G 𝕜 M] [ContinuousSMul G M]
  {V : Type} [AddCommGroup V] [Module 𝕜 V] [DistribMulAction G V] [FiniteDimensional 𝕜 V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  {ε : cocycles₁ 𝕜 N M →ₗ[𝕜] V}

/-- **Surjectivity of the edge map.** Suppose that `H³(G ⧸ N, M ^ N) = 0`, in the form `h3`: every
continuous three-cocycle on `G ⧸ N` with values in `M ^ N` is the coboundary of a continuous
two-cochain. Then every continuous one-cocycle `α` on `G ⧸ N` with values in `V ≅ H¹(N, M)` is the
edge cocycle of a normalized continuous two-cocycle on `G`. -/
theorem IsClassMap.exists_edge_eq (hε : IsClassMap ε) (hN : IsClosed (N : Set G))
    (h3 : ∀ z : (G ⧸ N) × (G ⧸ N) × (G ⧸ N) → M, Continuous z →
      (∀ x (n : N), (n : G) • z x = z x) →
      (∀ g h k l : G, g • z (h, k, l) - z ((g * h : G), k, l) + z (g, (h * k : G), l) -
        z (g, h, (k * l : G)) + z (g, h, k) = 0) →
      ∃ β : (G ⧸ N) × (G ⧸ N) → M, Continuous β ∧ (∀ x (n : N), (n : G) • β x = β x) ∧
        ∀ g h k : G, g • β (h, k) - β ((g * h : G), k) + β (g, (h * k : G)) - β (g, h) =
          z (g, h, k))
    (α : G ⧸ N → V) (hαc : Continuous α) (hα : ∀ g h : G, α (g * h : G) = α g + g • α h) :
    ∃ (f : G × G → M) (hfc : Continuous f) (hf : IsCocycle₂ f) (h0 : IsNormalized N f),
      ∀ g : G, ε (fiber 𝕜 hfc hf h0 g) = α g := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  -- representatives of the classes `α q`, as a jointly continuous family
  obtain ⟨R, hR, hRc⟩ := hε.exists_section
  let ψ : G ⧸ N → N → M := fun a ↦ (R (α a) : C(N, M))
  have hψ : ∀ a, IsCocycle₁ (ψ a) := fun a ↦ (R (α a)).2
  have hα1 : α 1 = 0 := by
    have := hα 1 1
    rw [mul_one, one_smul] at this
    exact left_eq_add.1 this
  have hψ1 : ψ 1 = 0 := by
    simp only [ψ, hα1, map_zero]
    rfl
  have hψc : Continuous fun p : N × (G ⧸ N) ↦ ψ p.2 p.1 :=
    hRc.comp (continuous_fst.prodMk (hαc.comp continuous_snd))
  -- a continuous section
  obtain ⟨s, hs_cont, hs, hs1⟩ := exists_continuous_section N hN
  have hs1' : s 1 = 1 := by simpa using hs1
  have hconj1 : ∀ n : N, conjInv (1 : G) n = n := fun n ↦ Subtype.ext (by simp)
  -- the defect of `ψ` is a coboundary on `N`
  have hcls : ∀ a b : G ⧸ N, ∃ m : M, ∀ n : N,
      s a • ψ b (conjInv (s a) n) + ψ a n - ψ (a * b) n = (n : G) • m - m := by
    intro a b
    refine (hε.eq_zero_iff (conjCocycle (s a) (R (α b)) + R (α a) - R (α (a * b)))).1 ?_
    have := hα (s a) (s b)
    rw [QuotientGroup.mk_mul, hs, hs] at this
    rw [map_sub, map_add, hε.conj, hR, hR, hR, this]
    abel
  -- a continuous correction `u`
  have hconjc : Continuous fun q : ((G ⧸ N) × (G ⧸ N)) × N ↦ conjInv (s q.1.1) q.2 :=
    continuous_induced_rng.2 (by simp only [Function.comp_def, coe_conjInv]; fun_prop)
  have hΦc : Continuous fun q : ((G ⧸ N) × (G ⧸ N)) × N ↦
      s q.1.1 • ψ q.1.2 (conjInv (s q.1.1) q.2) + ψ q.1.1 q.2 - ψ (q.1.1 * q.1.2) q.2 := by
    have c0 : Continuous fun q : ((G ⧸ N) × (G ⧸ N)) × N ↦ q.2 := by fun_prop
    have c1 : Continuous fun q : ((G ⧸ N) × (G ⧸ N)) × N ↦ q.1.1 := by fun_prop
    have c2 : Continuous fun q : ((G ⧸ N) × (G ⧸ N)) × N ↦ q.1.2 := by fun_prop
    have hA := (hs_cont.comp c1).smul (hψc.comp (hconjc.prodMk c2))
    have hB := hψc.comp (c0.prodMk c1)
    have hC := hψc.comp (c0.prodMk (c1.mul c2))
    exact (hA.add hB).sub hC
  obtain ⟨u₀, hu₀c, hu₀⟩ := exists_continuous_primitives 𝕜
    (Φ := fun (p : (G ⧸ N) × (G ⧸ N)) (n : N) ↦
      s p.1 • ψ p.2 (conjInv (s p.1) n) + ψ p.1 n - ψ (p.1 * p.2) n)
    hΦc (fun p ↦ hcls p.1 p.2)
  have hfix1 : ∀ (b : G ⧸ N) (n : N), (n : G) • u₀ (1, b) = u₀ (1, b) := fun b n ↦ by
    have := hu₀ (1, b) n
    simp only [hs1', hconj1, one_smul, hψ1, one_mul, Pi.zero_apply, add_zero, sub_self] at this
    exact (sub_eq_zero.1 this.symm)
  have hfix2 : ∀ (a : G ⧸ N) (n : N), (n : G) • u₀ (a, 1) = u₀ (a, 1) := fun a n ↦ by
    have := hu₀ (a, 1) n
    simp only [hψ1, mul_one, Pi.zero_apply, smul_zero, zero_add, sub_self] at this
    exact (sub_eq_zero.1 this.symm)
  let u : G ⧸ N → G ⧸ N → M := fun a b ↦ u₀ (a, b) - u₀ (1, b) - u₀ (a, 1) + u₀ (1, 1)
  have hu : ∀ (a b : G ⧸ N) (n : N), s a • ψ b (conjInv (s a) n) + ψ a n - ψ (a * b) n =
      (n : G) • u a b - u a b := fun a b n ↦ by
    refine (hu₀ (a, b) n).trans ?_
    simp only [u, smul_add, smul_sub, hfix1, hfix2]
    abel
  have hu1 : ∀ b, u 1 b = 0 := fun b ↦ by simp only [u]; abel
  have hu1' : ∀ a, u a 1 = 0 := fun a ↦ by simp only [u]; abel
  have huc : Continuous fun p : (G ⧸ N) × (G ⧸ N) ↦ u p.1 p.2 :=
    ((hu₀c.sub (hu₀c.comp (continuous_const.prodMk continuous_snd))).sub
      (hu₀c.comp (continuous_fst.prodMk continuous_const))).add continuous_const
  -- the lifted cochain and its coboundary
  let f := liftCochain s hs ψ u
  have hoff : Continuous (offset s hs) :=
    continuous_induced_rng.2 ((hs_cont.comp QuotientGroup.continuous_mk).inv.mul continuous_id)
  have hmk1 : Continuous fun p : G × G ↦ ((p.1 : G ⧸ N)) :=
    QuotientGroup.continuous_mk.comp continuous_fst
  have hmk2 : Continuous fun p : G × G ↦ ((p.2 : G ⧸ N)) :=
    QuotientGroup.continuous_mk.comp continuous_snd
  have hfc : Continuous f :=
    (huc.comp (hmk1.prodMk hmk2)).add ((hs_cont.comp hmk1).smul
      (hψc.comp ((hoff.comp continuous_fst).prodMk hmk2)))
  have P1 := liftCochain_mul_coe s hs (ψ := ψ) (u := u)
  have P2 := liftCochain_mul_coe_left s hs (u := u) hψ
  have P3 := liftCochain_crossed s hs hψ hu
  have P4 := liftCochain_one_apply (hs := hs) hψ hs1' hu1
  have hsec := coboundaryTwo_eq_section (hs := hs) (ψ := fun g ↦ ψ g) P1 P2 P3
  -- the obstruction, a three-cocycle on `G ⧸ N` with values in `M ^ N`
  let z : (G ⧸ N) × (G ⧸ N) × (G ⧸ N) → M := fun p ↦
    coboundaryTwo f (s p.1) (s p.2.1) (s p.2.2)
  have hz : ∀ g h k : G, z (g, h, k) = coboundaryTwo f g h k := fun g h k ↦ (hsec g h k).symm
  have hzc : Continuous z := by
    simp only [z, coboundaryTwo]
    fun_prop
  obtain ⟨β, hβc, hβfix, hβ⟩ := h3 z hzc
    (fun x n ↦ smul_coboundaryTwo (ψ := fun g ↦ ψ g) P2 P3 P4 n _ _ _)
    (fun g h k l ↦ by simpa only [hz] using coboundaryTwo_cocycle f g h k l)
  -- the corrected cocycle
  let c : M := β (1, 1)
  have hcfix : ∀ n : N, (n : G) • c = c := fun n ↦ hβfix (1, 1) n
  let f' : G × G → M := fun p ↦ f p - β ((p.1 : G ⧸ N), (p.2 : G ⧸ N)) + p.1 • c
  have hf'c : Continuous f' :=
    (hfc.sub (hβc.comp (hmk1.prodMk hmk2))).add (continuous_fst.smul continuous_const)
  have hf' : IsCocycle₂ f' := fun g h j ↦ by
    have key := hβ g h j
    rw [hz] at key
    simp only [coboundaryTwo] at key
    simp only [f', smul_add, smul_sub, mul_smul]
    linear_combination (norm := abel) key
  -- normalization and fibers of the corrected cocycle
  have hf1 : ∀ x : G, f (x, 1) = 0 := fun x ↦ by
    simpa using liftCochain_apply_coe (s := s) (hs := hs) hψ1 hu1' x 1
  have hβ1 : ∀ g : G, β ((g : G ⧸ N), 1) = g • c := fun g ↦ by
    have h := hβ g 1 1
    rw [hz] at h
    simp only [coboundaryTwo, hf1, mul_one, QuotientGroup.mk_one, smul_zero] at h
    linear_combination (norm := abel) -h
  have hβ1' : ∀ b : G, β (1, (b : G ⧸ N)) = c := fun b ↦ by
    have h := hβ 1 1 b
    rw [hz, coboundaryTwo_one P4] at h
    simp only [one_mul, one_smul, QuotientGroup.mk_one] at h
    linear_combination (norm := abel) h
  have hN1 : ∀ n : N, ((n : G) : G ⧸ N) = 1 := fun n ↦ (QuotientGroup.eq_one_iff _).2 n.2
  have h0' : IsNormalized N f' := fun g n ↦ by
    simp only [f', hN1, hβ1]
    rw [show f (g, n) = 0 from liftCochain_apply_coe hψ1 hu1' g n]
    abel
  have hfib : ∀ (n : N) (g : G), f' (n, g) = ψ g n := fun n g ↦ by
    simp only [f', hN1, hβ1', hcfix]
    rw [show f (n, g) = ψ g n from liftCochain_coe_apply hs1' hu1 n g]
    abel
  refine ⟨f', hf'c, hf', h0', fun g ↦ ?_⟩
  have : fiber 𝕜 hf'c hf' h0' g = R (α g) :=
    Subtype.ext (ContinuousMap.ext fun n ↦ hfib n g)
  rw [this, hR]

end Surjective

end SectionConjecture.Standard.HochschildSerreMiddle
