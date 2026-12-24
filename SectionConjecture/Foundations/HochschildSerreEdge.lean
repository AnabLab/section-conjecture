import SectionConjecture.Foundations.HochschildSerre

/-!
# The map `H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))`

Let `N` be a closed normal subgroup of a profinite group `G` and `M` a discrete `G`-module. This
file constructs the map `H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` that follows the five-term sequence of
`SectionConjecture/Foundations/HochschildSerre.lean`, on the kernel `H²(G, M)₁` of restriction to
`N`, and proves that it is additive, natural in the coefficients and exact at `H²(G, M)₁`: its
kernel is the image of inflation from `H²(G ⧸ N, M ^ N)`. Its surjectivity when
`H³(G ⧸ N, M ^ N) = 0`, the one statement that needs degree three, is the goal `edge_surjective`.
This is step HS of the plan of `metrotower`, for step G3 (`manuscript/splitglobal.tex`
l.156–172).

## The construction

It is the classical cochain construction (Hochschild–Serre; Dekimpe–Hartl–Wauters), on
TauCeti's explicit continuous cochains.

* A class of `H²(G, M)₁` has a representative `f` *normalized along `N`*: `f (g, n) = 0` for
  `n ∈ N` (`exists_isNormalized`). The restriction `f|_{N × N}` is the coboundary of a continuous
  `a`; extending `a` along a continuous section of `G → G ⧸ N` kills `f|_{N × N}`, and a second
  correction `g ↦ f (s(gN), s(gN)⁻¹ g)` kills `f` on `G × N`.
* For normalized `f`, each `n ↦ f (n, g)` is a `1`-cocycle on `N` (`fiberCocycle`), and its class
  is a crossed homomorphism `G → H¹(N, M)` that is constant on the cosets of `N` and of an open
  subgroup (`mk_fiberCocycle_mul`, `edgeValue_mul_coe`, `continuous_edgeValue`). Read in `V`
  through `C.e`, it is a continuous `1`-cocycle on `G ⧸ N` (`edgeCocycle`).
* Normalized cocycles that differ by a coboundary give the same class (`mk_edgeCocycle_eq`), so
  the class depends only on the class of `f` (`edgeExplicit`, `edgeExplicit_mk`).
* If the class vanishes, a continuous choice of primitives (`exists_continuous_primitive`) gives a
  cohomologous `f'` that vanishes whenever one argument lies in `N`; such an `f'` descends to
  `G ⧸ N` (`mem_range_explicitInfl2`). Conversely, inflated classes have normalized
  representatives with zero fiber cocycles (`edgeExplicit_explicitInfl2`).

`edge` is the map on Mathlib's `continuousCohomology`, through TauCeti's comparison isomorphisms,
and `exists_edge` collects its properties.

## References

* G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
  (1953), 110–134.
* K. Dekimpe, M. Hartl and S. Wauters, *A seven-term exact sequence for the cohomology of a group
  extension*, J. Algebra 369 (2012), 70–95.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
  2008, Thm. 2.4.1.
-/

namespace SectionConjecture.Foundations.HochschildSerre

open CategoryTheory TauCeti TauCeti.ContCohomology groupCohomology

section Identities

variable {G : Type} [Group G] {M : Type} [AddCommGroup M] [DistribMulAction G M]
  {N : Subgroup G}

/-- A `2`-cochain is *normalized along `N`* when it vanishes as soon as its second argument lies
in `N`. -/
def IsNormalized (N : Subgroup G) (f : G × G → M) : Prop := ∀ (g : G) (n : N), f (g, n) = 0

variable {f : G × G → M}

/-- A normalized cocycle is invariant under right translation of its second argument by `N`. -/
theorem IsNormalized.apply_mul_coe (hf : IsCocycle₂ f) (h0 : IsNormalized N f) (g h : G)
    (n : N) : f (g, h * n) = f (g, h) := by
  have := hf g h n
  rw [h0 (g * h) n, h0 h n, smul_zero, zero_add, zero_add] at this
  exact this.symm

/-- For a normalized cocycle, `f (g n, h) = g • f (n, h) + f (g, n h)`. -/
theorem IsNormalized.mul_coe_apply (hf : IsCocycle₂ f) (h0 : IsNormalized N f) (g : G)
    (n : N) (h : G) : f (g * n, h) = g • f (n, h) + f (g, n * h) := by
  have := hf g n h
  rwa [h0 g n, add_zero] at this

variable [N.Normal]

/-- The element `g⁻¹ n g` of `N`. -/
def conjInv (g : G) (n : N) : N :=
  ⟨g⁻¹ * n * g, by simpa using (inferInstance : N.Normal).conj_mem n n.2 g⁻¹⟩

/-- The value of `conjInv g n` in `G`. -/
@[simp]
theorem coe_conjInv (g : G) (n : N) : (conjInv g n : G) = g⁻¹ * n * g := rfl

/-- `g (g⁻¹ n g) = n g`. -/
theorem mul_coe_conjInv (g : G) (n : N) : g * (conjInv g n : G) = n * g := by
  simp [mul_assoc]

/-- A normalized cocycle is invariant under left translation of its second argument by `N`. -/
theorem IsNormalized.coe_mul_apply (hf : IsCocycle₂ f) (h0 : IsNormalized N f) (g : G)
    (n : N) (h : G) : f (g, n * h) = f (g, h) := by
  rw [← mul_coe_conjInv, h0.apply_mul_coe hf]

/-- For a normalized cocycle, `n ↦ f (n, g)` is a `1`-cocycle on `N`. -/
theorem IsNormalized.isCocycle₁ (hf : IsCocycle₂ f) (h0 : IsNormalized N f) (g : G) :
    IsCocycle₁ fun n : N => f (n, g) := by
  intro n' n
  change f ((n' : G) * n, g) = (n' : G) • f (n, g) + f (n', g)
  rw [h0.mul_coe_apply hf, h0.coe_mul_apply hf]

/-- The crossed-homomorphism identity: for a normalized cocycle and `n ∈ N`,
`f (n, g h) = g • f (g⁻¹ n g, h) + f (n, g) - (n • f (g, h) - f (g, h))`. -/
theorem IsNormalized.apply_mul (hf : IsCocycle₂ f) (h0 : IsNormalized N f) (g h : G)
    (n : N) : f (n, g * h) = g • f ((conjInv g n : N), h) + f (n, g) -
      ((n : G) • f (g, h) - f (g, h)) := by
  have h1 := hf n g h
  have h2 := h0.mul_coe_apply hf g (conjInv g n) h
  rw [h0.coe_mul_apply hf, mul_coe_conjInv] at h2
  rw [h2] at h1
  linear_combination (norm := abel) -h1

end Identities

section Classes

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M] {N : Subgroup G} [N.Normal] {f : G × G → M}

/-- The `1`-cocycle `n ↦ f (n, g)` on `N` attached to a normalized continuous `2`-cocycle. -/
def fiberCocycle (hf : f ∈ Z2 G M) (h0 : IsNormalized N f) (g : G) : Z1 N M :=
  ⟨fun n : N => f (n, g), mem_Z1_iff.2 ⟨(mem_Z2_iff.1 hf).1.comp
    (continuous_subtype_val.prodMk continuous_const), h0.isCocycle₁ (mem_Z2_iff.1 hf).2 g⟩⟩

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
/-- The value of `fiberCocycle` at `n`. -/
@[simp]
theorem fiberCocycle_apply (hf : f ∈ Z2 G M) (h0 : IsNormalized N f) (g : G) (n : N) :
    (fiberCocycle hf h0 g : N → M) n = f (n, g) := rfl

/-- TauCeti's inverse conjugation is `conjInv`. -/
theorem inverseConjugationHom_eq_conjInv (g : G) (n : N) :
    N.inverseConjugationHom g n = conjInv g n :=
  Subtype.ext (by simp)

/-- The classes `[n ↦ f (n, g)]` form a crossed homomorphism `G → H¹(N, M)`. -/
theorem mk_fiberCocycle_mul (hf : f ∈ Z2 G M) (h0 : IsNormalized N f) (g h : G) :
    (fiberCocycle hf h0 (g * h) : H1 N M) =
      (fiberCocycle hf h0 g : H1 N M) + g • (fiberCocycle hf h0 h : H1 N M) := by
  rw [smul_mk, ← QuotientAddGroup.mk_add, H1pi_eq_iff, mem_B1_iff]
  refine ⟨-f (g, h), fun n => ?_⟩
  simp only [Pi.sub_apply, AddSubgroup.coe_add, Pi.add_apply, fiberCocycle_apply,
    cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, inverseConjugationHom_eq_conjInv,
    h0.apply_mul (mem_Z2_iff.1 hf).2 g h n, Subgroup.smul_def, smul_neg]
  abel

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
/-- The cocycle at an element of `N` is zero. -/
theorem fiberCocycle_coe (hf : f ∈ Z2 G M) (h0 : IsNormalized N f) (n : N) :
    fiberCocycle hf h0 (n : G) = 0 :=
  Subtype.ext (funext fun n' => h0 n' n)

omit [ContinuousSMul G M] in
/-- The cocycle `n ↦ f (n, g)` is unchanged when `g` moves in an open subgroup. -/
theorem exists_isOpen_fiberCocycle_mul [CompactSpace G] (hf : f ∈ Z2 G M)
    (h0 : IsNormalized N f) : ∃ V : Subgroup G, IsOpen (V : Set G) ∧
      ∀ (g : G) (v : V), fiberCocycle hf h0 (g * v) = fiberCocycle hf h0 g := by
  have hloc : IsLocallyConstant f :=
    (IsLocallyConstant.iff_continuous f).2 (mem_Z2_iff.1 hf).1
  refine ⟨(rightTranslationStabilizer f).comap (MonoidHom.inr G G),
    (isOpen_rightTranslationStabilizer hloc).preimage (continuous_const.prodMk continuous_id),
    fun g v => Subtype.ext (funext fun n => ?_)⟩
  have := (mem_rightTranslationStabilizer.1 (Subgroup.mem_comap.1 v.2)) ((n : G), g)
  simpa using this

variable (C : EdgeCoefficients G N)

/-- The value in `V` of the crossed homomorphism attached to a normalized cocycle. -/
noncomputable def edgeValue {f : G × G → C.M} (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f)
    (g : G) : C.V :=
  C.e (explicitH1AddEquivContinuousCohomology N C.M (fiberCocycle hf h0 g))

variable {C} {f : G × G → C.M}

/-- `edgeValue` is a crossed homomorphism for the action of `G` through `G ⧸ N`. -/
theorem edgeValue_mul (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) (g h : G) :
    edgeValue C hf h0 (g * h) = edgeValue C hf h0 g + (g : G ⧸ N) • edgeValue C hf h0 h := by
  rw [edgeValue, mk_fiberCocycle_mul, map_add, map_add, ← explicitConj1_apply_eq_smul,
    ← conj_apply, C.e_conj]
  rfl

/-- `edgeValue` vanishes on `N`. -/
theorem edgeValue_coe (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) (n : N) :
    edgeValue C hf h0 n = 0 := by
  rw [edgeValue, fiberCocycle_coe]
  simp

/-- `edgeValue` is constant on the cosets of `N`. -/
theorem edgeValue_mul_coe (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) (g : G) (n : N) :
    edgeValue C hf h0 (g * n) = edgeValue C hf h0 g := by
  rw [edgeValue_mul, edgeValue_coe, smul_zero, add_zero]

/-- `edgeValue` is continuous: it is constant on the cosets of an open subgroup. -/
theorem continuous_edgeValue [CompactSpace G] (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) :
    Continuous (edgeValue C hf h0) := by
  obtain ⟨V, hV, hVc⟩ := exists_isOpen_fiberCocycle_mul hf h0
  have : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology hV
  have heq : edgeValue C hf h0 =
      fun g : G => (fun q : G ⧸ V => edgeValue C hf h0 q.out) (g : G ⧸ V) := by
    funext g
    have hx : (g : G ⧸ V).out⁻¹ * g ∈ V := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have := hVc (g : G ⧸ V).out ⟨_, hx⟩
    simp only [mul_inv_cancel_left] at this
    simp only [edgeValue, this]
  rw [heq]
  exact (continuous_of_discreteTopology (f := fun q : G ⧸ V => edgeValue C hf h0 q.out)).comp
    QuotientGroup.continuous_mk

variable (C)

/-- The crossed homomorphism `G ⧸ N → V` attached to a normalized cocycle. -/
noncomputable def edgeFun (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) : G ⧸ N → C.V :=
  fun q => Quotient.liftOn' q (edgeValue C hf h0) fun a b hab => by
    have hab' : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.1 hab
    have := edgeValue_mul_coe hf h0 a ⟨_, hab'⟩
    simp only [mul_inv_cancel_left] at this
    exact this.symm

variable {C}

/-- The value of `edgeFun` at the class of `g`. -/
@[simp]
theorem edgeFun_mk (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) (g : G) :
    edgeFun C hf h0 (g : G ⧸ N) = edgeValue C hf h0 g := rfl

variable (C)

/-- The `1`-cocycle on `G ⧸ N` with values in `V` attached to a normalized cocycle. -/
noncomputable def edgeCocycle [CompactSpace G] (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) :
    Z1 (G ⧸ N) C.V :=
  ⟨edgeFun C hf h0, mem_Z1_iff.2 ⟨(QuotientGroup.isQuotientMap_mk N).continuous_iff.2
      (continuous_edgeValue hf h0), fun q r => by
    induction q using QuotientGroup.induction_on with
    | H g =>
      induction r using QuotientGroup.induction_on with
      | H h =>
        rw [← QuotientGroup.mk_mul, edgeFun_mk, edgeFun_mk, edgeFun_mk, edgeValue_mul,
          add_comm]⟩⟩

/-- The value of `edgeCocycle` at the class of `g`. -/
@[simp]
theorem edgeCocycle_apply [CompactSpace G] (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f)
    (g : G) : (edgeCocycle C hf h0 : G ⧸ N → C.V) g = edgeValue C hf h0 g := rfl

end Classes

section Choices

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {N : Subgroup G} [N.Normal] {C : EdgeCoefficients G N}

/-- Two normalized cocycles that differ by the coboundary of a continuous cochain give the same
class in `H¹(G ⧸ N, V)`. -/
theorem mk_edgeCocycle_eq {f f' : G × G → C.M} (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f)
    (hf' : f' ∈ Z2 G C.M) (h0' : IsNormalized N f') (c : G → C.M) (hc : Continuous c)
    (hcf : ∀ g h, f' (g, h) = f (g, h) + (g • c h - c (g * h) + c g)) :
    (edgeCocycle C hf' h0' : H1 (G ⧸ N) C.V) = edgeCocycle C hf h0 := by
  have hcn : ∀ (g : G) (n : N), c (g * n) = c g + g • c n := fun g n => by
    have := hcf g n
    rw [h0' g n, h0 g n, zero_add] at this
    linear_combination (norm := abel) this
  let cN : Z1 N C.M := ⟨fun n : N => c n, mem_Z1_iff.2 ⟨hc.comp continuous_subtype_val,
    fun n n' => by
      change c ((n : G) * n') = (n : G) • c n' + c n
      rw [hcn, add_comm]⟩⟩
  have hcN : ∀ n : N, (cN : N → C.M) n = c n := fun _ => rfl
  have hcls : ∀ g : G, (fiberCocycle hf' h0' g : H1 N C.M) =
      (fiberCocycle hf h0 g : H1 N C.M) - (g • (cN : H1 N C.M) - (cN : H1 N C.M)) := by
    intro g
    rw [smul_mk, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, H1pi_eq_iff, mem_B1_iff]
    refine ⟨c g, fun n => ?_⟩
    have h1 := hcf n g
    have h2 := hcn g (conjInv g n)
    rw [mul_coe_conjInv] at h2
    simp only [Pi.sub_apply, AddSubgroup.coe_sub, fiberCocycle_apply, cocyclesMap1_apply,
      DistribSMul.toAddMonoidHom_apply, inverseConjugationHom_eq_conjInv, hcN,
      Subgroup.smul_def]
    rw [h1, h2]
    abel
  rw [H1pi_eq_iff, mem_B1_iff]
  refine ⟨-C.e (explicitH1AddEquivContinuousCohomology N C.M cN), fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    simp only [Pi.sub_apply, edgeCocycle_apply, edgeValue]
    rw [hcls, ← explicitConj1_apply_eq_smul]
    simp only [map_sub]
    rw [← conj_apply, C.e_conj, smul_neg]
    abel

end Choices

section Normalization

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M]

/-- A continuous `2`-cocycle plus the coboundary of a continuous cochain. -/
def addCoboundary (f : Z2 G M) (b : G → M) (hb : Continuous b) : Z2 G M :=
  ⟨f + d1 G M b, add_mem f.2 (B2_le_Z2 G M (mem_B2_iff.2 ⟨b, hb, rfl⟩))⟩

/-- The values of `addCoboundary`. -/
@[simp]
theorem addCoboundary_apply (f : Z2 G M) (b : G → M) (hb : Continuous b) (g h : G) :
    (addCoboundary f b hb : G × G → M) (g, h) =
      (f : G × G → M) (g, h) + (g • b h - b (g * h) + b g) := rfl

/-- Adding a coboundary does not change the class. -/
theorem mk_addCoboundary (f : Z2 G M) (b : G → M) (hb : Continuous b) :
    (addCoboundary f b hb : H2 G M) = (f : H2 G M) := by
  rw [H2pi_eq_iff]
  exact mem_B2_iff.2 ⟨b, hb, by ext q; simp [addCoboundary]⟩

variable [CompactSpace G] [TotallyDisconnectedSpace G] {N : Subgroup G} [N.Normal]

/-- **Normalization.** A class in the kernel of restriction to a closed normal subgroup `N` has a
representative that is normalized along `N`. -/
theorem exists_isNormalized (hN : IsClosed (N : Set G)) (x : H2 G M)
    (hx : explicitRes2 G M N x = 0) :
    ∃ f : Z2 G M, IsNormalized N (f : G × G → M) ∧ (f : H2 G M) = x := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
  change explicitRes2 G M N (f : H2 G M) = 0 at hx
  rw [explicitRes2_mk, H2pi_eq_zero_iff, mem_B2_iff'] at hx
  obtain ⟨a, ha, hfa⟩ := hx
  obtain ⟨s, hs_cont, hs, hs1⟩ := exists_continuous_section N hN
  have hsq : Continuous fun g : G => s g := hs_cont.comp QuotientGroup.continuous_mk
  have hsN : ∀ n : N, s (n : G) = 1 := fun n => by
    rw [← hs1]
    congr 1
    exact (QuotientGroup.eq_one_iff _).2 n.2
  have hkN : ∀ g : G, (s g)⁻¹ * g ∈ N := fun g => QuotientGroup.eq.1 (hs g)
  -- the offset `g ↦ (s (g N))⁻¹ g ∈ N`
  let k : G → N := fun g => ⟨(s g)⁻¹ * g, hkN g⟩
  have hk : Continuous k := continuous_induced_rng.2 (hsq.inv.mul continuous_id)
  have hkn : ∀ n : N, k n = n := fun n => Subtype.ext (by simp [k, hsN])
  -- first step: kill the restriction to `N × N`
  let f₁ := addCoboundary f (fun g => -a (k g)) (ha.comp hk).neg
  have hf₁ : ∀ n n' : N, (f₁ : G × G → M) (n, n') = 0 := fun n n' => by
    have h := hfa n n'
    have hkm : k ((n : G) * n') = n * n' := by
      rw [← Subgroup.coe_mul, hkn]
    simp only [f₁, addCoboundary_apply, hkn, hkm, smul_neg, Subgroup.smul_def] at h ⊢
    simp only [cocyclesMap2_apply, ContinuousMonoidHom.subgroupSubtype_apply,
      AddMonoidHom.id_apply] at h
    rw [← h]
    abel
  -- second step: make it vanish on `G × N`
  have hf₁c := (mem_Z2_iff.1 f₁.2).2
  let b₂ : G → M := fun g => (f₁ : G × G → M) (s g, (s g)⁻¹ * g)
  have hb₂ : Continuous b₂ := (mem_Z2_iff.1 f₁.2).1.comp (hsq.prodMk (hsq.inv.mul continuous_id))
  refine ⟨addCoboundary f₁ b₂ hb₂, fun g n => ?_, by rw [mk_addCoboundary, mk_addCoboundary]⟩
  have hbn : b₂ n = 0 := by
    simp only [b₂, hsN, inv_one, one_mul]
    simpa using hf₁ 1 n
  have hsg : s ((g * n : G) : G ⧸ N) = s g := by rw [QuotientGroup.mk_mul_of_mem g n.2]
  have hc := hf₁c (s g) ((s g)⁻¹ * g) n
  rw [mul_inv_cancel_left] at hc
  have h0 : (f₁ : G × G → M) ((s g)⁻¹ * g, n) = 0 := hf₁ ⟨_, hkN g⟩ n
  rw [h0, smul_zero, mul_assoc] at hc
  simp only [addCoboundary_apply, hbn, smul_zero, zero_sub]
  simp only [b₂, hsg]
  linear_combination (norm := abel) hc

end Normalization

section Edge

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {N : Subgroup G} [N.Normal]

variable (C : EdgeCoefficients G N) in
open Classical in
/-- The map `H²(G, M)₁ → H¹(G ⧸ N, V)` on the explicit model: the class of the edge cocycle of a
normalized representative, and `0` on classes without one. -/
noncomputable def edgeExplicit (x : H2 G C.M) : H1 (G ⧸ N) C.V :=
  if h : ∃ f : Z2 G C.M, IsNormalized N (f : G × G → C.M) ∧ (f : H2 G C.M) = x then
    (edgeCocycle C h.choose.2 h.choose_spec.1 : H1 (G ⧸ N) C.V)
  else 0

variable {C : EdgeCoefficients G N}

/-- On the class of a normalized cocycle, `edgeExplicit` is the class of its edge cocycle. -/
theorem edgeExplicit_mk (f : Z2 G C.M) (h0 : IsNormalized N (f : G × G → C.M)) :
    edgeExplicit C (f : H2 G C.M) = (edgeCocycle C f.2 h0 : H1 (G ⧸ N) C.V) := by
  have h : ∃ f' : Z2 G C.M, IsNormalized N (f' : G × G → C.M) ∧
      (f' : H2 G C.M) = (f : H2 G C.M) := ⟨f, h0, rfl⟩
  simp only [edgeExplicit, h, ↓reduceDIte]
  have hcl := h.choose_spec.2
  rw [H2pi_eq_iff, mem_B2_iff'] at hcl
  obtain ⟨c, hc, hcf⟩ := hcl
  refine mk_edgeCocycle_eq f.2 h0 h.choose.2 h.choose_spec.1 c hc fun g k => ?_
  have := hcf g k
  simp only [Pi.sub_apply] at this
  rw [this]
  abel

/-- `edgeExplicit` is additive on classes with normalized representatives. -/
theorem edgeExplicit_add (f f' : Z2 G C.M) (h0 : IsNormalized N (f : G × G → C.M))
    (h0' : IsNormalized N (f' : G × G → C.M)) :
    edgeExplicit C ((f : H2 G C.M) + f') = edgeExplicit C f + edgeExplicit C f' := by
  have h0'' : IsNormalized N ((f + f' : Z2 G C.M) : G × G → C.M) := fun g n => by
    simp [h0 g n, h0' g n]
  rw [← QuotientAddGroup.mk_add, edgeExplicit_mk _ h0'', edgeExplicit_mk _ h0,
    edgeExplicit_mk _ h0', ← QuotientAddGroup.mk_add]
  congr 1
  refine Subtype.ext (funext fun q => ?_)
  induction q using QuotientGroup.induction_on with
  | H g =>
    change edgeValue C _ h0'' g = edgeValue C _ h0 g + edgeValue C _ h0' g
    simp only [edgeValue, ← map_add, ← QuotientAddGroup.mk_add]
    rfl

end Edge

section Kernel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M] {N : Subgroup G} [N.Normal]

omit [ContinuousSMul G M] [N.Normal] in
/-- **A continuous choice of primitives.** If, for a jointly continuous family `Φ g` of functions
on a compact normal subgroup `N`, each `Φ g` is a coboundary, the primitives can be chosen to
depend continuously on `g`. -/
theorem exists_continuous_primitive [CompactSpace N] {Φ : G → N → M}
    (hΦ : Continuous fun p : N × G => Φ p.2 p.1)
    (h : ∀ g : G, ∃ m : M, ∀ n : N, Φ g n = (n : G) • m - m) :
    ∃ F : G → M, Continuous F ∧ ∀ (g : G) (n : N), Φ g n = (n : G) • F g - F g := by
  let ψ : N × G → M := fun p => Φ p.2 p.1
  have hloc : IsLocallyConstant ψ := (IsLocallyConstant.iff_continuous ψ).2 hΦ
  let V : Subgroup G := (rightTranslationStabilizer ψ).comap (MonoidHom.inr N G)
  have hV : IsOpen (V : Set G) :=
    (isOpen_rightTranslationStabilizer hloc).preimage (continuous_const.prodMk continuous_id)
  have hψV : ∀ (x : G) (v : V) (n : N), Φ (x * v) n = Φ x n := fun x v n => by
    simpa [ψ] using (mem_rightTranslationStabilizer.1 (Subgroup.mem_comap.1 v.2)) (n, x)
  have : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology hV
  choose m hm using h
  refine ⟨fun g => m (g : G ⧸ V).out,
    (continuous_of_discreteTopology (f := fun q : G ⧸ V => m q.out)).comp
      QuotientGroup.continuous_mk, fun g n => ?_⟩
  have hx : (g : G ⧸ V).out⁻¹ * g ∈ V := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hψ := hψV (g : G ⧸ V).out ⟨_, hx⟩ n
  simp only [mul_inv_cancel_left] at hψ
  rw [hψ]
  exact hm _ n

omit [CompactSpace G] in
/-- A normalized cocycle that also vanishes when its first argument lies in `N` is inflated from
`G ⧸ N`. -/
theorem mem_range_explicitInfl2 (f : Z2 G M) (h0 : IsNormalized N (f : G × G → M))
    (h1 : ∀ (n : N) (g : G), (f : G × G → M) (n, g) = 0) :
    (f : H2 G M) ∈ (explicitInfl2 G M N).range := by
  have hc := (mem_Z2_iff.1 f.2).2
  have hright : ∀ (g h : G) (n n' : N),
      (f : G × G → M) (g * n, h * n') = (f : G × G → M) (g, h) := fun g h n n' => by
    rw [h0.apply_mul_coe hc, h0.mul_coe_apply hc, h1, smul_zero, zero_add,
      h0.coe_mul_apply hc]
  have hfixed : ∀ (n : N) (g h : G), n • (f : G × G → M) (g, h) = (f : G × G → M) (g, h) :=
    fun n g h => by
      have := hc n g h
      rw [h1, h1, add_zero, add_zero, ← mul_coe_conjInv] at this
      have h2 := hright g h (conjInv g n) 1
      rw [OneMemClass.coe_one, mul_one] at h2
      rw [h2] at this
      exact this.symm
  exact ⟨_, explicitInfl2_descendZ2 f hright hfixed⟩

end Kernel

section EdgeKernel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {N : Subgroup G} [N.Normal] {C : EdgeCoefficients G N}

/-- Inflated classes have zero edge class. -/
theorem edgeExplicit_explicitInfl2 (z : H2 (G ⧸ N) (FixedPoints.addSubgroup N C.M)) :
    edgeExplicit C (explicitInfl2 G C.M N z) = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
  let z' := addCoboundary z
    (fun _ => -(z : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N C.M) (1, 1))
    continuous_const
  have hz' : (z' : H2 (G ⧸ N) (FixedPoints.addSubgroup N C.M)) = z := mk_addCoboundary _ _ _
  change edgeExplicit C (explicitInfl2 G C.M N (z : H2 (G ⧸ N) _)) = 0
  rw [← hz', explicitInfl2_mk]
  set f := cocyclesMap2 (G ⧸ N) (FixedPoints.addSubgroup N C.M) G C.M
    (ContinuousMonoidHom.quotientMk N) (FixedPoints.addSubgroup N C.M).subtype
    (continuous_fixedPoints_addSubgroup_subtype G C.M N) (subtype_quotientMk_smul G C.M N) z'
  have hz1 : ∀ q, (z' : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N C.M) (q, 1) = 0 := fun q => by
    simp only [z', addCoboundary_apply, smul_neg]
    rw [map_one_snd_of_mem_Z2 z.2]
    abel
  have hz2 : ∀ q, (z' : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N C.M) (1, q) = 0 := fun q => by
    rw [map_one_fst_of_mem_Z2 z'.2, hz1]
  have hf : ∀ g h : G, (f : G × G → C.M) (g, h) =
      ((z' : (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N C.M) (g, h) : C.M) := fun _ _ => rfl
  have hN : ∀ n : N, ((n : G) : G ⧸ N) = 1 := fun n => (QuotientGroup.eq_one_iff _).2 n.2
  have h0 : IsNormalized N (f : G × G → C.M) := fun g n => by
    rw [hf]
    rw [hN, hz1, ZeroMemClass.coe_zero]
  rw [edgeExplicit_mk f h0, H1pi_eq_zero_iff, mem_B1_iff]
  refine ⟨0, fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H g =>
    have : fiberCocycle f.2 h0 g = 0 := Subtype.ext (funext fun n => by
      rw [fiberCocycle_apply, hf]
      rw [hN, hz2, ZeroMemClass.coe_zero]
      rfl)
    simp [edgeValue, this]


/-- **Exactness at `H²(G, M)₁`.** A class with a normalized representative and zero edge class is
inflated from `G ⧸ N`. -/
theorem mem_range_of_edgeExplicit_eq_zero [TotallyDisconnectedSpace G]
    (hN : IsClosed (N : Set G)) (f : Z2 G C.M) (h0 : IsNormalized N (f : G × G → C.M))
    (hx : edgeExplicit C (f : H2 G C.M) = 0) :
    (f : H2 G C.M) ∈ (explicitInfl2 G C.M N).range := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have hfc := (mem_Z2_iff.1 f.2).2
  rw [edgeExplicit_mk f h0, H1pi_eq_zero_iff, mem_B1_iff] at hx
  obtain ⟨w, hw⟩ := hx
  obtain ⟨y, rfl⟩ := C.e.surjective w
  obtain ⟨y, rfl⟩ := (explicitH1AddEquivContinuousCohomology N C.M).surjective y
  obtain ⟨c₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hc₀ := mem_Z1_iff.1 c₀.2
  -- the classes of the fiber cocycles are the coboundaries of `[c₀]`
  have hcls : ∀ g : G, (fiberCocycle f.2 h0 g : H1 N C.M) =
      g • ((c₀ : Z1 N C.M) : H1 N C.M) - (c₀ : H1 N C.M) := fun g => by
    have h := hw g
    rw [edgeCocycle_apply, edgeValue, ← C.e_conj, conj_apply, ← map_sub, ← map_sub] at h
    rw [← explicitConj1_apply_eq_smul]
    exact ((explicitH1AddEquivContinuousCohomology N C.M).injective (C.e.injective h)).symm
  let Φ : G → N → C.M := fun g n =>
    (f : G × G → C.M) (n, g) - (g • (c₀ : N → C.M) (conjInv g n) - (c₀ : N → C.M) n)
  have hconj : Continuous fun p : N × G => conjInv p.2 p.1 :=
    continuous_induced_rng.2 (by simp only [Function.comp_def, coe_conjInv]; fun_prop)
  have hΦc : Continuous fun p : N × G => Φ p.2 p.1 :=
    ((mem_Z2_iff.1 f.2).1.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)).sub ((continuous_snd.smul (hc₀.1.comp hconj)).sub
        (hc₀.1.comp continuous_fst))
  have hΦ : ∀ g : G, ∃ m : C.M, ∀ n : N, Φ g n = (n : G) • m - m := fun g => by
    have h := hcls g
    rw [smul_mk, ← QuotientAddGroup.mk_sub, H1pi_eq_iff, mem_B1_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, fun n => ?_⟩
    have := hm n
    simp only [Pi.sub_apply, AddSubgroup.coe_sub, fiberCocycle_apply, cocyclesMap1_apply,
      DistribSMul.toAddMonoidHom_apply, inverseConjugationHom_eq_conjInv,
      Subgroup.smul_def] at this
    rw [this]
  obtain ⟨F, hF, hFΦ⟩ := exists_continuous_primitive hΦc hΦ
  have hconj1 : ∀ n : N, conjInv 1 n = n := fun n => Subtype.ext (by simp)
  have hF1 : ∀ n : N, (n : G) • F 1 = F 1 := fun n => by
    have h01 : (f : G × G → C.M) (n, 1) = 0 := by simpa using h0 (n : G) 1
    have := hFΦ 1 n
    simp only [Φ, hconj1, one_smul, sub_self, h01] at this
    exact sub_eq_zero.1 this.symm
  let F' : G → C.M := fun g => F g - F 1
  have hF'Φ : ∀ (g : G) (n : N), Φ g n = (n : G) • F' g - F' g := fun g n => by
    simp only [F', smul_sub, hF1, hFΦ g n]
    abel
  have hF'1 : F' 1 = 0 := sub_self _
  -- the continuous section and the correcting cochain
  obtain ⟨s, hs_cont, hs, hs1⟩ := exists_continuous_section N hN
  have hsq : Continuous fun g : G => s g := hs_cont.comp QuotientGroup.continuous_mk
  have hsN : ∀ n : N, s (n : G) = 1 := fun n => by
    rw [← hs1]
    congr 1
    exact (QuotientGroup.eq_one_iff _).2 n.2
  have hkN : ∀ g : G, (s g)⁻¹ * g ∈ N := fun g => QuotientGroup.eq.1 (hs g)
  let k : G → N := fun g => ⟨(s g)⁻¹ * g, hkN g⟩
  have hk : Continuous k := continuous_induced_rng.2 (hsq.inv.mul continuous_id)
  have hkN' : ∀ n : N, k n = n := fun n => Subtype.ext (by simp [k, hsN])
  have hsk : ∀ g : G, s g * (k g : G) = g := fun g => by simp [k]
  let c : G → C.M := fun g => -F' (s g) + s g • (c₀ : N → C.M) (k g)
  have hcc : Continuous c := ((hF.comp hsq).sub continuous_const).neg.add
    (hsq.smul (hc₀.1.comp hk))
  have hcN : ∀ n : N, c n = (c₀ : N → C.M) n := fun n => by
    simp only [c, hsN, hkN', hF'1, neg_zero, zero_add, one_smul]
  have hcmul : ∀ (g : G) (n : N), c (g * n) = c g + g • (c₀ : N → C.M) n := fun g n => by
    have hsg : s ((g * n : G) : G ⧸ N) = s g := by rw [QuotientGroup.mk_mul_of_mem g n.2]
    have hkmul : k (g * n) = k g * n := Subtype.ext (by simp [k, mul_assoc])
    simp only [c]
    rw [hkmul, hsg, hc₀.2, smul_add, Subgroup.smul_def, smul_smul, hsk]
    abel
  let f' := addCoboundary f c hcc
  have h0' : IsNormalized N (f' : G × G → C.M) := fun g n => by
    simp only [f', addCoboundary_apply, h0 g n, hcmul, hcN]
    abel
  -- `f'` vanishes at `(n, t)` for `t` in the image of the section
  have hst : ∀ (n : N) (q : G ⧸ N), (f' : G × G → C.M) (n, s q) = 0 := fun n q => by
    have hsq' : s ((s q : G) : G ⧸ N) = s q := by rw [hs]
    have hk1 : k (s q) = 1 := Subtype.ext (by simp [k, hsq'])
    have hct : c (s q) = -F' (s q) := by
      simp only [c, hsq', hk1, map_one_of_mem_Z1 c₀.2, smul_zero, add_zero]
    have hnt : c ((n : G) * s q) = c (s q) + s q • (c₀ : N → C.M) (conjInv (s q) n) := by
      rw [← mul_coe_conjInv, hcmul]
    have := hF'Φ (s q) n
    simp only [Φ] at this
    simp only [f', addCoboundary_apply, hnt, hcN, hct, smul_neg]
    linear_combination (norm := abel) this
  -- hence everywhere, by the crossed-homomorphism identity
  have h1' : ∀ (n : N) (g : G), (f' : G × G → C.M) (n, g) = 0 := fun n g => by
    have h := h0'.apply_mul (mem_Z2_iff.1 f'.2).2 (s g) (k g) n
    rw [hsk, h0' _ (k g), h0' (s g) (k g), hst, smul_zero] at h
    simpa using h
  have hmem := mem_range_explicitInfl2 f' h0' h1'
  rwa [show (f' : H2 G C.M) = f from mk_addCoboundary _ _ _] at hmem

end EdgeKernel

section Naturality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {N : Subgroup G} [N.Normal] {C C' : EdgeCoefficients G N}

/-- The `G`-equivariant coefficient map of a morphism of edge coefficients. -/
def EdgeCoefficients.Hom.fHom (φ : C.Hom C') : C.M →+[G] C'.M :=
  { φ.f with map_smul' := φ.f_smul }

/-- The same coefficient map, as an `N`-equivariant map. -/
def EdgeCoefficients.Hom.fHomN (φ : C.Hom C') : C.M →+[N] C'.M :=
  { φ.f with map_smul' := fun n m => φ.f_smul n m }

/-- The `G ⧸ N`-equivariant map of a morphism of edge coefficients. -/
def EdgeCoefficients.Hom.uHom (φ : C.Hom C') : C.V →+[G ⧸ N] C'.V :=
  { φ.u with map_smul' := φ.u_smul }

/-- **Naturality on the explicit model.** -/
theorem edgeExplicit_explicitCoeff2 (φ : C.Hom C') (f : Z2 G C.M)
    (h0 : IsNormalized N (f : G × G → C.M)) :
    edgeExplicit C' (explicitCoeff2 G C.M φ.fHom continuous_of_discreteTopology (f : H2 G C.M)) =
      explicitCoeff1 (G ⧸ N) C.V φ.uHom continuous_of_discreteTopology
        (edgeExplicit C (f : H2 G C.M)) := by
  set f' := cocyclesMap2 G C.M G C'.M (ContinuousMonoidHom.id G) φ.fHom
    continuous_of_discreteTopology (fun g m => φ.fHom.map_smul g m) f
  have h0' : IsNormalized N (f' : G × G → C'.M) := fun g n => by
    change φ.f ((f : G × G → C.M) (g, n)) = 0
    rw [h0 g n, map_zero]
  rw [explicitCoeff2_mk, edgeExplicit_mk f' h0', edgeExplicit_mk f h0, explicitCoeff1_mk]
  congr 1
  refine Subtype.ext (funext fun q => ?_)
  induction q using QuotientGroup.induction_on with
  | H g =>
    change C'.e (explicitH1AddEquivContinuousCohomology N C'.M (fiberCocycle f'.2 h0' g)) =
      φ.u (C.e (explicitH1AddEquivContinuousCohomology N C.M (fiberCocycle f.2 h0 g)))
    rw [φ.e_comm]
    have := explicitH1AddEquivContinuousCohomology_coeffMap N C.M C'.M φ.fHomN
      (fiberCocycle f.2 h0 g : H1 N C.M)
    erw [this, explicitCoeff1_mk]
    rfl

end Naturality

section Canonical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {N : Subgroup G} [N.Normal]

variable (C : EdgeCoefficients G N) in
/-- **The Hochschild–Serre map** `H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))`, with `H¹(N, M)` read as `V`
through `C.e`, on Mathlib's `continuousCohomology`. It is the class of the cocycle
`gN ↦ e [n ↦ f (n, g)]` for a representative `f` normalized so that `f (g, n) = 0` for `n ∈ N`;
on classes outside `H²(G, M)₁` it is `0`. -/
noncomputable def edge (x : continuousCohomology 2 (ofDiscreteModule ℤ G C.M)) :
    continuousCohomology 1 (ofDiscreteModule ℤ (G ⧸ N) C.V) :=
  explicitH1AddEquivContinuousCohomology _ _
    (edgeExplicit C ((explicitH2AddEquivContinuousCohomology G C.M).symm x))

variable {C : EdgeCoefficients G N}

/-- Classes of `H²(G, M)₁` have normalized representatives. -/
theorem exists_isNormalized_of_mem (hN : IsClosed (N : Set G))
    {x : continuousCohomology 2 (ofDiscreteModule ℤ G C.M)}
    (hx : x ∈ restrictionKernel G C.M N) :
    ∃ f : Z2 G C.M, IsNormalized N (f : G × G → C.M) ∧
      explicitH2AddEquivContinuousCohomology G C.M f = x := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  obtain ⟨y, rfl⟩ := (explicitH2AddEquivContinuousCohomology G C.M).surjective x
  change restriction G C.M N 2 _ = 0 at hx
  rw [restriction_two_apply, AddEquivClass.map_eq_zero_iff] at hx
  obtain ⟨f, h0, rfl⟩ := exists_isNormalized hN y hx
  exact ⟨f, h0, rfl⟩

omit [TotallyDisconnectedSpace G] in
/-- `edge` on the class of a normalized cocycle. -/
theorem edge_apply (f : Z2 G C.M) (h0 : IsNormalized N (f : G × G → C.M)) :
    edge C (explicitH2AddEquivContinuousCohomology G C.M f) =
      explicitH1AddEquivContinuousCohomology _ _ (edgeCocycle C f.2 h0 : H1 (G ⧸ N) C.V) := by
  rw [edge, AddEquiv.symm_apply_apply, edgeExplicit_mk f h0]

/-- `edge` is additive on `H²(G, M)₁`. -/
theorem edge_add (hN : IsClosed (N : Set G))
    {x y : continuousCohomology 2 (ofDiscreteModule ℤ G C.M)}
    (hx : x ∈ restrictionKernel G C.M N) (hy : y ∈ restrictionKernel G C.M N) :
    edge C (x + y) = edge C x + edge C y := by
  obtain ⟨f, h0, rfl⟩ := exists_isNormalized_of_mem hN hx
  obtain ⟨f', h0', rfl⟩ := exists_isNormalized_of_mem hN hy
  rw [edge, edge, edge, ← map_add, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply, edgeExplicit_add f f' h0 h0', map_add]

/-- **Exactness at `H²(G, M)₁`.** A class of `H²(G, M)₁` has zero edge class exactly when it is
inflated from `H²(G ⧸ N, M ^ N)`. -/
theorem edge_eq_zero_iff (hN : IsClosed (N : Set G))
    {x : continuousCohomology 2 (ofDiscreteModule ℤ G C.M)}
    (hx : x ∈ restrictionKernel G C.M N) :
    edge C x = 0 ↔ ∃ z, inflation G C.M N 2 z = x := by
  obtain ⟨f, h0, rfl⟩ := exists_isNormalized_of_mem hN hx
  rw [edge, AddEquiv.symm_apply_apply, AddEquivClass.map_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := mem_range_of_edgeExplicit_eq_zero hN f h0 h
    exact ⟨explicitH2AddEquivContinuousCohomology _ _ z, by rw [inflation_two_apply, hz]⟩
  · rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).surjective z
    rw [inflation_two_apply, EmbeddingLike.apply_eq_iff_eq] at hz
    rw [← hz, edgeExplicit_explicitInfl2]

/-- **Naturality.** `edge` commutes with the maps induced by a morphism of edge coefficients. -/
theorem edge_coeffMap (hN : IsClosed (N : Set G)) {C' : EdgeCoefficients G N} (φ : C.Hom C')
    {x : continuousCohomology 2 (ofDiscreteModule ℤ G C.M)}
    (hx : x ∈ restrictionKernel G C.M N) :
    edge C' (ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap φ.f.toIntLinearMap fun g m ↦ φ.f_smul g m) 2 x) =
      ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap φ.u.toIntLinearMap fun q v ↦ φ.u_smul q v) 1 (edge C x) := by
  obtain ⟨f, h0, rfl⟩ := exists_isNormalized_of_mem hN hx
  have h2 := explicitH2AddEquivContinuousCohomology_coeffMap G C.M C'.M φ.fHom (f : H2 G C.M)
  have h1 := explicitH1AddEquivContinuousCohomology_coeffMap (G ⧸ N) C.V C'.V φ.uHom
    (edgeExplicit C (f : H2 G C.M))
  rw [edge, edge, AddEquiv.symm_apply_apply]
  erw [h2, h1, AddEquiv.symm_apply_apply, edgeExplicit_explicitCoeff2 φ f h0]

variable (C) in
/-- **Standard result (Hochschild–Serre; goal).** The map `edge` is onto `H¹(G ⧸ N, H¹(N, M))`
when `H³(G ⧸ N, M ^ N) = 0`: in the exact sequence

```text
H²(G ⧸ N, M ^ N) → H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M)) → H³(G ⧸ N, M ^ N)
```

the last map is the differential `d₂` of the spectral sequence. This is the only part of the
low-degree sequence that needs degree three. Step G3 uses it in `splitglobal.tex` l.164–169 ("On
the kernel of geometric degree the edge map is onto the middle term … the only possible outgoing
target in degree three of `G_{K,S}` vanishes"). G. Hochschild and J.-P. Serre, *Cohomology of group
extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134; J. Neukirch, A. Schmidt and
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Thm. 2.4.1; K. Dekimpe,
M. Hartl and S. Wauters, *A seven-term exact sequence for the cohomology of a group extension*,
J. Algebra 369 (2012), 70–95. -/
theorem edge_surjective (hN : IsClosed (N : Set G))
    (h3 : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N C.M))))
    (w : continuousCohomology 1 (ofDiscreteModule ℤ (G ⧸ N) C.V)) :
    ∃ x ∈ restrictionKernel G C.M N, edge C x = w := by
  sorry

/-- **The Hochschild–Serre map in low degrees.** For a closed normal subgroup `N` of a profinite
group `G` there is a map `ρ : H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` on the kernel `H²(G, M)₁` of
restriction to `N`, natural in the coefficients, such that

```text
H²(G ⧸ N, M ^ N) → H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M)) → H³(G ⧸ N, M ^ N)
```

is exact at `H²(G, M)₁`, and `ρ` is onto when `H³(G ⧸ N, M ^ N) = 0`. It continues the five-term
sequence of `HochschildSerre.lean`. Here `H¹(N, M)` is replaced by `V` through `C.e`, and `ρ C` is
a function on all of `H²(G, M)` that matters only on `H²(G, M)₁`, where it is additive. The map
is `edge`; only the surjectivity rests on the goal `edge_surjective`.

This is the edge map that step G3 of the plan of `metrotower` uses (`splitglobal.tex`
l.156–172: "We can thus take their canonical Hochschild–Serre edge classes … On the kernel of
geometric degree the edge map is onto the middle term"), with `G = Π`, `N` the geometric group
and `G ⧸ N = G_{K,S}`; the norm compatibility of the classes `c_n` is the naturality. -/
theorem exists_edge (hN : IsClosed (N : Set G)) :
    ∃ ρ : (C : EdgeCoefficients G N) → continuousCohomology 2 (ofDiscreteModule ℤ G C.M) →
        continuousCohomology 1 (ofDiscreteModule ℤ (G ⧸ N) C.V),
      (∀ C : EdgeCoefficients G N, ∀ x ∈ restrictionKernel G C.M N,
        ∀ y ∈ restrictionKernel G C.M N, ρ C (x + y) = ρ C x + ρ C y) ∧
      (∀ C : EdgeCoefficients G N, ∀ x ∈ restrictionKernel G C.M N,
        ρ C x = 0 ↔ ∃ z, inflation G C.M N 2 z = x) ∧
      (∀ C : EdgeCoefficients G N, Subsingleton (continuousCohomology 3
          (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N C.M))) →
        ∀ w, ∃ x ∈ restrictionKernel G C.M N, ρ C x = w) ∧
      (∀ (C C' : EdgeCoefficients G N) (φ : C.Hom C'), ∀ x ∈ restrictionKernel G C.M N,
        ρ C' (ContinuousCohomology.coeffMap
            (ofDiscreteModuleMap φ.f.toIntLinearMap fun g m ↦ φ.f_smul g m) 2 x) =
          ContinuousCohomology.coeffMap
            (ofDiscreteModuleMap φ.u.toIntLinearMap fun q v ↦ φ.u_smul q v) 1 (ρ C x)) :=
  ⟨fun C => edge C, fun _ _ hx _ hy => edge_add hN hx hy, fun _ _ hx => edge_eq_zero_iff hN hx,
    fun C h3 w => edge_surjective C hN h3 w, fun _ _ φ _ hx => edge_coeffMap hN φ hx⟩

end Canonical

end SectionConjecture.Foundations.HochschildSerre
