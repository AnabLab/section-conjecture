import SectionConjecture.Foundations.HochschildSerre

/-!
# The map `H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))`

WIP.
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

@[simp]
theorem coe_conjInv (g : G) (n : N) : (conjInv g n : G) = g⁻¹ * n * g := rfl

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
@[simp]
theorem fiberCocycle_apply (hf : f ∈ Z2 G M) (h0 : IsNormalized N f) (g : G) (n : N) :
    (fiberCocycle hf h0 g : N → M) n = f (n, g) := rfl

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

theorem edgeValue_mul (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) (g h : G) :
    edgeValue C hf h0 (g * h) = edgeValue C hf h0 g + (g : G ⧸ N) • edgeValue C hf h0 h := by
  rw [edgeValue, mk_fiberCocycle_mul, map_add, map_add, ← explicitConj1_apply_eq_smul,
    ← conj_apply, C.e_conj]
  rfl

theorem edgeValue_coe (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) (n : N) :
    edgeValue C hf h0 n = 0 := by
  rw [edgeValue, fiberCocycle_coe]
  simp

theorem edgeValue_mul_coe (hf : f ∈ Z2 G C.M) (h0 : IsNormalized N f) (g : G) (n : N) :
    edgeValue C hf h0 (g * n) = edgeValue C hf h0 g := by
  rw [edgeValue_mul, edgeValue_coe, smul_zero, add_zero]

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

@[simp]
theorem addCoboundary_apply (f : Z2 G M) (b : G → M) (hb : Continuous b) (g h : G) :
    (addCoboundary f b hb : G × G → M) (g, h) =
      (f : G × G → M) (g, h) + (g • b h - b (g * h) + b g) := rfl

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

end SectionConjecture.Foundations.HochschildSerre
