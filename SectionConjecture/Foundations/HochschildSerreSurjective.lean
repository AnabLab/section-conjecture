import SectionConjecture.Foundations.ContinuousCohomologyThree
import SectionConjecture.Foundations.HochschildSerreEdge

/-!
# Surjectivity of the Hochschild–Serre map

Let `N` be a closed normal subgroup of a profinite group `G` and `M` a discrete `G`-module. This
file proves that the map `edge : H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` of
`SectionConjecture/Foundations/HochschildSerreEdge.lean` is onto when `H³(G ⧸ N, M ^ N) = 0`
(`edge_surjective`), and collects the properties of `edge` in `exists_edge`. This finishes step
HS of the plan of `metrotower`, for step G3 (`manuscript/splitglobal.tex` l.156–172).

## The construction

It is the classical cochain construction (Hochschild–Serre). Let `s` be a continuous section of
`G → G ⧸ N` with `s 1 = 1`, and write `g = s (g N) · k(g)` with `k(g) ∈ N` (`offset`).

* A continuous `1`-cocycle `α` on `G ⧸ N` with values in `V ≃ H¹(N, M)` gives a jointly
  continuous family `ψ_q` of `1`-cocycles on `N` with `[ψ_q] = α q` and `ψ_1 = 0`.
* The classes satisfy `[ψ_{ab}] = [ψ_a] + s(a) • [ψ_b]`, so the defect
  `s(a) • ψ_b (s(a)⁻¹ n s(a)) + ψ_a n - ψ_{ab} n` is the coboundary of some `u (a, b)`, and `u`
  can be chosen continuous (`exists_continuous_primitive_family`) and zero on `1 × G ⧸ N` and
  `G ⧸ N × 1`.
* The cochain `f (g, h) = u (g N, h N) + s (g N) • ψ_{h N} (k(g))` (`liftCochain`) satisfies the
  identities of a normalized cocycle with fibers `ψ`, up to its coboundary `d f`. These identities
  alone force `d f` to depend only on the classes mod `N` and to take values in `M ^ N`
  (`coboundaryTwo_mul_coe_left`, `smul_coboundaryTwo`), so it is inflated from a continuous
  `3`-cocycle `z` on `G ⧸ N` with values in `M ^ N`.
* If `H³(G ⧸ N, M ^ N) = 0`, then `z = d β` for a continuous `β`
  (`exists_continuous_d2_eq`), and `f - β + d (const)` is a normalized `2`-cocycle with fibers `ψ`.
  Its class lies in `H²(G, M)₁`, and its edge class is `[α]`.

## References

* G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
  (1953), 110–134.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
  2008, Thm. 2.4.1.
-/

namespace SectionConjecture.Foundations.HochschildSerre

open CategoryTheory TauCeti TauCeti.ContCohomology groupCohomology

section Primitive

variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
  {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction N M]

/-- **A continuous choice of primitives over a compact parameter group.** If, for a jointly
continuous family `Φ x` of functions on a compact group `N`, each `Φ x` is a coboundary, the
primitives can be chosen to depend continuously on `x`. -/
theorem exists_continuous_primitive_family {Φ : X → N → M}
    (hΦ : Continuous fun p : N × X => Φ p.2 p.1)
    (h : ∀ x : X, ∃ m : M, ∀ n : N, Φ x n = n • m - m) :
    ∃ F : X → M, Continuous F ∧ ∀ (x : X) (n : N), Φ x n = n • F x - F x := by
  let ψ : N × X → M := fun p => Φ p.2 p.1
  have hloc : IsLocallyConstant ψ := (IsLocallyConstant.iff_continuous ψ).2 hΦ
  let V : Subgroup X := (rightTranslationStabilizer ψ).comap (MonoidHom.inr N X)
  have hV : IsOpen (V : Set X) :=
    (isOpen_rightTranslationStabilizer hloc).preimage (continuous_const.prodMk continuous_id)
  have hψV : ∀ (x : X) (v : V) (n : N), Φ (x * v) n = Φ x n := fun x v n => by
    simpa [ψ] using (mem_rightTranslationStabilizer.1 (Subgroup.mem_comap.1 v.2)) (n, x)
  have : DiscreteTopology (X ⧸ V) := QuotientGroup.discreteTopology hV
  choose m hm using h
  refine ⟨fun x => m (x : X ⧸ V).out,
    (continuous_of_discreteTopology (f := fun q : X ⧸ V => m q.out)).comp
      QuotientGroup.continuous_mk, fun x n => ?_⟩
  have hx : (x : X ⧸ V).out⁻¹ * x ∈ V := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hψ := hψV (x : X ⧸ V).out ⟨_, hx⟩ n
  simp only [mul_inv_cancel_left] at hψ
  rw [hψ]
  exact hm _ n

end Primitive

section Descent

variable {G : Type} [Group G] {M : Type} [AddCommGroup M] [DistribMulAction G M]
  {N : Subgroup G} [N.Normal]

/-- The coboundary `g • f (h, j) - f (g h, j) + f (g, h j) - f (g, h)` of a `2`-cochain. -/
def coboundaryTwo (f : G × G → M) (g h j : G) : M :=
  g • f (h, j) - f (g * h, j) + f (g, h * j) - f (g, h)

/-- The coboundary of a `2`-cochain is a `3`-cocycle. -/
theorem coboundaryTwo_cocycle (f : G × G → M) (g h j l : G) :
    g • coboundaryTwo f h j l - coboundaryTwo f (g * h) j l + coboundaryTwo f g (h * j) l -
      coboundaryTwo f g h (j * l) + coboundaryTwo f g h j = 0 := by
  simp only [coboundaryTwo, smul_add, smul_sub, smul_smul, mul_assoc]
  abel

/-- For a `1`-cocycle `φ` on `N`, `m • φ (m⁻¹ x m) = φ x + x • φ m - φ m`. -/
theorem smul_apply_conjInv {φ : N → M} (hφ : IsCocycle₁ φ) (m x : N) :
    (m : G) • φ (conjInv (m : G) x) = φ x + (x : G) • φ m - φ m := by
  have h1 := hφ m (conjInv (m : G) x)
  have e : m * conjInv (m : G) x = x * m := Subtype.ext (mul_coe_conjInv (m : G) x)
  rw [e, hφ x m] at h1
  simp only [Subgroup.smul_def] at h1
  linear_combination (norm := abel) -h1

variable {f : G × G → M} {ψ : G → N → M}
  (h1 : ∀ (g h : G) (n : N), f (g, h * n) = f (g, h))
  (h2 : ∀ (g h : G) (n : N), f (g * n, h) = f (g, h) + g • ψ h n)
  (h3 : ∀ (h j : G) (n : N), ψ (h * j) n =
    h • ψ j (conjInv h n) + ψ h n - ((n : G) • f (h, j) - f (h, j)))
  (h4 : ∀ h : G, f (1, h) = 0)

omit [N.Normal] in
include h1 in
/-- The coboundary is invariant under right translation of its third argument by `N`. -/
theorem coboundaryTwo_mul_coe_right (g h j : G) (n : N) :
    coboundaryTwo f g h (j * n) = coboundaryTwo f g h j := by
  simp only [coboundaryTwo, ← mul_assoc, h1]

include h1 h2 in
/-- The coboundary is invariant under right translation of its second argument by `N`. -/
theorem coboundaryTwo_mul_coe_mid (g h j : G) (n : N) :
    coboundaryTwo f g (h * n) j = coboundaryTwo f g h j := by
  have e : h * n * j = h * j * (conjInv j n : G) := by
    rw [mul_assoc h j, mul_coe_conjInv, mul_assoc]
  have e' : g * (h * n) = g * h * n := (mul_assoc _ _ _).symm
  simp only [coboundaryTwo]
  rw [h2 h j n, e', h2 (g * h) j n, e, h1, h1, smul_add, smul_smul]
  abel

include h2 h3 in
/-- The coboundary is invariant under right translation of its first argument by `N`. -/
theorem coboundaryTwo_mul_coe_left (g h j : G) (n : N) :
    coboundaryTwo f (g * n) h j = coboundaryTwo f g h j := by
  have e : g * n * h = g * h * (conjInv h n : G) := by
    rw [mul_assoc g h, mul_coe_conjInv, mul_assoc]
  simp only [coboundaryTwo]
  rw [e, h2 (g * h) j, h2 g (h * j), h2 g h, h3 h j n]
  simp only [smul_add, smul_sub, mul_smul]
  abel

include h4 in
/-- The coboundary vanishes when its first argument is `1`. -/
theorem coboundaryTwo_one (h j : G) : coboundaryTwo f 1 h j = 0 := by
  simp [coboundaryTwo, h4]

include h2 h3 h4 in
/-- The coboundary vanishes when its first argument lies in `N`. -/
theorem coboundaryTwo_coe (n : N) (h j : G) : coboundaryTwo f n h j = 0 := by
  have := coboundaryTwo_mul_coe_left h2 h3 1 h j n
  rw [one_mul] at this
  rw [this, coboundaryTwo_one h4]

include h2 h3 h4 in
/-- The coboundary takes values in `M ^ N`. -/
theorem smul_coboundaryTwo (n : N) (g h j : G) :
    (n : G) • coboundaryTwo f g h j = coboundaryTwo f g h j := by
  have := coboundaryTwo_cocycle f n g h j
  have e : (n : G) * g = g * (conjInv g n : G) := (mul_coe_conjInv g n).symm
  rw [e, coboundaryTwo_mul_coe_left h2 h3, coboundaryTwo_coe h2 h3 h4,
    coboundaryTwo_coe h2 h3 h4, coboundaryTwo_coe h2 h3 h4] at this
  linear_combination (norm := abel) this

end Descent

section Lift

variable {G : Type} [Group G] {M : Type} [AddCommGroup M] [DistribMulAction G M]
  {N : Subgroup G} [N.Normal] (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q)

/-- The element `s (g N)⁻¹ g` of `N`, for a section `s` of `G → G ⧸ N`. -/
def offset (g : G) : N := ⟨(s g)⁻¹ * g, QuotientGroup.eq.1 (hs g)⟩

omit [N.Normal] in
/-- `s (g N) (s (g N)⁻¹ g) = g`. -/
@[simp]
theorem mul_offset (g : G) : s g * (offset s hs g : G) = g := by
  simp [offset]

omit [N.Normal] in
/-- `offset (g n) = offset g * n`. -/
theorem offset_mul_coe (g : G) (n : N) : offset s hs (g * n) = offset s hs g * n := by
  exact Subtype.ext (by simp [offset, mul_assoc])

variable {s hs}

/-- The offset of an element of `N` is itself, when `s 1 = 1`. -/
theorem offset_coe (hs1 : s 1 = 1) (n : N) : offset s hs n = n := by
  have : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
  exact Subtype.ext (by simp [offset, this, hs1])

include hs in
/-- The coboundary of a cochain with the invariance properties is determined on the section. -/
theorem coboundaryTwo_eq_section {f : G × G → M} {ψ : G → N → M}
    (h1 : ∀ (g h : G) (n : N), f (g, h * n) = f (g, h))
    (h2 : ∀ (g h : G) (n : N), f (g * n, h) = f (g, h) + g • ψ h n)
    (h3 : ∀ (h j : G) (n : N), ψ (h * j) n =
      h • ψ j (conjInv h n) + ψ h n - ((n : G) • f (h, j) - f (h, j))) (g h j : G) :
    coboundaryTwo f g h j = coboundaryTwo f (s g) (s h) (s j) := by
  calc coboundaryTwo f g h j = coboundaryTwo f (s g * offset s hs g) (s h * offset s hs h)
        (s j * offset s hs j) := by simp only [mul_offset]
    _ = coboundaryTwo f (s g) (s h) (s j) := by
      rw [coboundaryTwo_mul_coe_left h2 h3, coboundaryTwo_mul_coe_mid h1 h2,
        coboundaryTwo_mul_coe_right h1]

variable (s hs)

/-- The `2`-cochain `(g, h) ↦ u (g N, h N) + s (g N) • ψ_{h N} (s (g N)⁻¹ g)` built from a family
`ψ` of `1`-cochains on `N` and a correction `u`. -/
def liftCochain (ψ : G ⧸ N → N → M) (u : G ⧸ N → G ⧸ N → M) : G × G → M :=
  fun p => u p.1 p.2 + s p.1 • ψ p.2 (offset s hs p.1)

variable {ψ : G ⧸ N → N → M} {u : G ⧸ N → G ⧸ N → M}

omit [N.Normal] in
/-- `liftCochain` is invariant under right translation of its second argument by `N`. -/
theorem liftCochain_mul_coe (g h : G) (n : N) :
    liftCochain s hs ψ u (g, h * n) = liftCochain s hs ψ u (g, h) := by
  simp only [liftCochain, QuotientGroup.mk_mul_of_mem h n.2]

omit [N.Normal] in
/-- `liftCochain (g n, h) = liftCochain (g, h) + g • ψ_{h N} n`. -/
theorem liftCochain_mul_coe_left (hψ : ∀ q, IsCocycle₁ (ψ q)) (g h : G) (n : N) :
    liftCochain s hs ψ u (g * n, h) = liftCochain s hs ψ u (g, h) + g • ψ h n := by
  simp only [liftCochain, QuotientGroup.mk_mul_of_mem g n.2, offset_mul_coe, hψ _ _ n,
    smul_add, Subgroup.smul_def, smul_smul, mul_offset]
  abel

/-- The crossed-homomorphism identity for `liftCochain`, from the defining property of `u`. -/
theorem liftCochain_crossed (hψ : ∀ q, IsCocycle₁ (ψ q))
    (hu : ∀ (a b : G ⧸ N) (n : N), s a • ψ b (conjInv (s a) n) + ψ a n - ψ (a * b) n =
      (n : G) • u a b - u a b) (h j : G) (n : N) :
    ψ ((h * j : G) : G ⧸ N) n = h • ψ j (conjInv h n) + ψ h n -
      ((n : G) • liftCochain s hs ψ u (h, j) - liftCochain s hs ψ u (h, j)) := by
  set m := offset s hs h
  set x := conjInv (s h) n
  have hconj : conjInv h n = conjInv (m : G) x := Subtype.ext (by
    simp only [coe_conjInv, m, x]
    change h⁻¹ * n * h = ((s h)⁻¹ * h)⁻¹ * ((s h)⁻¹ * n * s h) * ((s h)⁻¹ * h)
    group)
  have E1 : h • ψ j (conjInv h n) =
      s h • ψ j x + s h • ((x : G) • ψ j m) - s h • ψ j m := by
    have hh : ∀ y : M, h • y = s h • ((m : G) • y) := fun y => by
      rw [← mul_smul, mul_offset]
    rw [hconj, hh, smul_apply_conjInv (hψ _), smul_sub, smul_add]
  have E2 : (n : G) • liftCochain s hs ψ u (h, j) =
      (n : G) • u h j + s h • ((x : G) • ψ j m) := by
    simp only [liftCochain]
    rw [smul_add, smul_smul (n : G) (s h), ← mul_coe_conjInv (s h) n, mul_smul]
  have hu' := hu h j n
  rw [QuotientGroup.mk_mul, E1, E2]
  simp only [liftCochain]
  linear_combination (norm := abel) -hu'

variable {s hs}

/-- On `N × G`, `liftCochain` is the family `ψ`. -/
theorem liftCochain_coe_apply (hs1 : s 1 = 1) (hu1 : ∀ b, u 1 b = 0) (n : N) (g : G) :
    liftCochain s hs ψ u (n, g) = ψ g n := by
  have : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
  simp only [liftCochain, offset_coe hs1, this, hu1, hs1, one_smul, zero_add]

/-- `liftCochain` vanishes on `G × N`. -/
theorem liftCochain_apply_coe (hψ1 : ψ 1 = 0) (hu1 : ∀ a, u a 1 = 0) (g : G) (n : N) :
    liftCochain s hs ψ u (g, n) = 0 := by
  have : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
  simp [liftCochain, this, hu1, hψ1]

/-- `liftCochain` vanishes on `1 × G`. -/
theorem liftCochain_one_apply (hψ : ∀ q, IsCocycle₁ (ψ q)) (hs1 : s 1 = 1)
    (hu1 : ∀ b, u 1 b = 0) (h : G) : liftCochain s hs ψ u (1, h) = 0 := by
  have ho : offset s hs 1 = 1 := by simpa using offset_coe (hs := hs) hs1 1
  simp only [liftCochain, QuotientGroup.mk_one, hu1, hs1, one_smul, zero_add, ho]
  exact map_one_of_isCocycle₁ (hψ _)

end Lift

section Surjective

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {N : Subgroup G} [N.Normal]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The action of `G ⧸ N` on `M ^ N`, read in `M`. -/
theorem coe_smul_fixedPoints {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] (g : G)
    (m : FixedPoints.addSubgroup N M) :
    (((g : G ⧸ N) • m : FixedPoints.addSubgroup N M) : M) = g • (m : M) :=
  subtype_quotientMk_smul G M N g m

variable (C : EdgeCoefficients G N) in
/-- **Surjectivity of the Hochschild–Serre map.** The map `edge` is onto `H¹(G ⧸ N, H¹(N, M))`
when `H³(G ⧸ N, M ^ N) = 0`: in the exact sequence

```text
H²(G ⧸ N, M ^ N) → H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M)) → H³(G ⧸ N, M ^ N)
```

the last map is the differential `d₂` of the spectral sequence. Step G3 uses it in
`splitglobal.tex` l.164–169 ("On the kernel of geometric degree the edge map is onto the middle
term … the only possible outgoing target in degree three of `G_{K,S}` vanishes").
G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
(1953), 110–134; J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Thm. 2.4.1. -/
theorem edge_surjective (hN : IsClosed (N : Set G))
    (h3 : Subsingleton (continuousCohomology 3
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N C.M))))
    (w : continuousCohomology 1 (ofDiscreteModule ℤ (G ⧸ N) C.V)) :
    ∃ x ∈ restrictionKernel G C.M N, edge C x = w := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  -- a cocycle representing `w`
  obtain ⟨α, rfl⟩ := (explicitH1AddEquivContinuousCohomology (G ⧸ N) C.V).surjective w
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective α
  have hα := mem_Z1_iff.1 α.2
  -- representatives of the classes `e⁻¹ (α q)`, as a jointly continuous family
  let R : C.V → Z1 N C.M := fun v =>
    (QuotientAddGroup.mk_surjective
      ((explicitH1AddEquivContinuousCohomology N C.M).symm (C.e.symm v))).choose
  have hR : ∀ v, C.e (explicitH1AddEquivContinuousCohomology N C.M (R v : H1 N C.M)) = v :=
    fun v => by
      rw [(QuotientAddGroup.mk_surjective
        ((explicitH1AddEquivContinuousCohomology N C.M).symm (C.e.symm v))).choose_spec]
      simp
  let ψ : G ⧸ N → N → C.M := fun a => ((R ((α : G ⧸ N → C.V) a) - R 0 : Z1 N C.M) : N → C.M)
  have hψmem : ∀ a, ψ a ∈ Z1 N C.M := fun a => (R _ - R 0).2
  have hψ : ∀ a, IsCocycle₁ (ψ a) := fun a => (mem_Z1_iff.1 (hψmem a)).2
  have hψ1 : ψ 1 = 0 := by
    simp only [ψ, map_one_of_mem_Z1 α.2, sub_self]
    rfl
  have hψc : Continuous fun p : N × (G ⧸ N) => ψ p.2 p.1 := by
    have : Continuous fun p : N × C.V => ((R p.2 - R 0 : Z1 N C.M) : N → C.M) p.1 :=
      continuous_prod_of_discrete_right.2 fun v => (mem_Z1_iff.1 (R v - R 0).2).1
    exact this.comp (continuous_fst.prodMk (hα.1.comp continuous_snd))
  have hψcls : ∀ a, C.e (explicitH1AddEquivContinuousCohomology N C.M
      ((⟨ψ a, hψmem a⟩ : Z1 N C.M) : H1 N C.M)) = (α : G ⧸ N → C.V) a := fun a => by
    have : (⟨ψ a, hψmem a⟩ : Z1 N C.M) = R ((α : G ⧸ N → C.V) a) - R 0 := rfl
    rw [this, QuotientAddGroup.mk_sub, map_sub, map_sub, hR, hR, sub_zero]
  -- a continuous section
  obtain ⟨s, hs_cont, hs, hs1⟩ := exists_continuous_section N hN
  have hs1' : s 1 = 1 := by simpa using hs1
  have hconj1 : ∀ n : N, conjInv (1 : G) n = n := fun n => Subtype.ext (by simp)
  -- the defect of `ψ` is a coboundary on `N`
  have hcls : ∀ a b : G ⧸ N, ∃ m : C.M, ∀ n : N,
      s a • ψ b (conjInv (s a) n) + ψ a n - ψ (a * b) n = n • m - m := by
    intro a b
    have key : ((⟨ψ (a * b), hψmem _⟩ : Z1 N C.M) : H1 N C.M) =
        (⟨ψ a, hψmem a⟩ : Z1 N C.M) + s a • ((⟨ψ b, hψmem b⟩ : Z1 N C.M) : H1 N C.M) := by
      apply (explicitH1AddEquivContinuousCohomology N C.M).injective
      apply C.e.injective
      rw [hψcls, map_add, map_add, hψcls, ← explicitConj1_apply_eq_smul, ← conj_apply,
        C.e_conj, hψcls, hs, hα.2 a b, add_comm]
    rw [smul_mk, ← QuotientAddGroup.mk_add, H1pi_eq_iff, mem_B1_iff] at key
    obtain ⟨m, hm⟩ := key
    refine ⟨-m, fun n => ?_⟩
    have := hm n
    simp only [AddSubgroup.coe_add, Pi.sub_apply, Pi.add_apply, cocyclesMap1_apply,
      DistribSMul.toAddMonoidHom_apply, inverseConjugationHom_eq_conjInv,
      Subgroup.smul_def] at this
    rw [smul_neg, Subgroup.smul_def]
    linear_combination (norm := abel) this
  -- a continuous correction `u`
  have hconjc : Continuous fun q : N × ((G ⧸ N) × (G ⧸ N)) => conjInv (s q.2.1) q.1 :=
    continuous_induced_rng.2 (by simp only [Function.comp_def, coe_conjInv]; fun_prop)
  have hΦc : Continuous fun q : N × ((G ⧸ N) × (G ⧸ N)) =>
      s q.2.1 • ψ q.2.2 (conjInv (s q.2.1) q.1) + ψ q.2.1 q.1 - ψ (q.2.1 * q.2.2) q.1 := by
    have c0 : Continuous fun q : N × ((G ⧸ N) × (G ⧸ N)) => q.1 := by fun_prop
    have c1 : Continuous fun q : N × ((G ⧸ N) × (G ⧸ N)) => q.2.1 := by fun_prop
    have c2 : Continuous fun q : N × ((G ⧸ N) × (G ⧸ N)) => q.2.2 := by fun_prop
    have hA := (hs_cont.comp c1).smul (hψc.comp (hconjc.prodMk c2))
    have hB := hψc.comp (c0.prodMk c1)
    have hC := hψc.comp (c0.prodMk (c1.mul c2))
    exact (hA.add hB).sub hC
  obtain ⟨u₀, hu₀c, hu₀⟩ := exists_continuous_primitive_family
    (Φ := fun (p : (G ⧸ N) × (G ⧸ N)) (n : N) =>
      s p.1 • ψ p.2 (conjInv (s p.1) n) + ψ p.1 n - ψ (p.1 * p.2) n)
    hΦc (fun p => hcls p.1 p.2)
  have hfix1 : ∀ (b : G ⧸ N) (n : N), (n : G) • u₀ (1, b) = u₀ (1, b) := fun b n => by
    have := hu₀ (1, b) n
    simp only [hs1', hconj1, one_smul, hψ1, one_mul, Pi.zero_apply, add_zero, sub_self] at this
    exact (sub_eq_zero.1 this.symm)
  have hfix2 : ∀ (a : G ⧸ N) (n : N), (n : G) • u₀ (a, 1) = u₀ (a, 1) := fun a n => by
    have := hu₀ (a, 1) n
    simp only [hψ1, mul_one, Pi.zero_apply, smul_zero, zero_add, sub_self] at this
    exact (sub_eq_zero.1 this.symm)
  let u : G ⧸ N → G ⧸ N → C.M := fun a b => u₀ (a, b) - u₀ (1, b) - u₀ (a, 1) + u₀ (1, 1)
  have hu : ∀ (a b : G ⧸ N) (n : N), s a • ψ b (conjInv (s a) n) + ψ a n - ψ (a * b) n =
      (n : G) • u a b - u a b := fun a b n => by
    refine (hu₀ (a, b) n).trans ?_
    simp only [u, smul_add, smul_sub, hfix1, hfix2, Subgroup.smul_def]
    abel
  have hu1 : ∀ b, u 1 b = 0 := fun b => by simp only [u]; abel
  have hu1' : ∀ a, u a 1 = 0 := fun a => by simp only [u]; abel
  have huc : Continuous fun p : (G ⧸ N) × (G ⧸ N) => u p.1 p.2 :=
    ((hu₀c.sub (hu₀c.comp (continuous_const.prodMk continuous_snd))).sub
      (hu₀c.comp (continuous_fst.prodMk continuous_const))).add continuous_const
  -- the lifted cochain and its coboundary
  let f := liftCochain s hs ψ u
  have hoff : Continuous (offset s hs) :=
    continuous_induced_rng.2 ((hs_cont.comp QuotientGroup.continuous_mk).inv.mul continuous_id)
  have hmk1 : Continuous fun p : G × G => ((p.1 : G ⧸ N)) :=
    QuotientGroup.continuous_mk.comp continuous_fst
  have hmk2 : Continuous fun p : G × G => ((p.2 : G ⧸ N)) :=
    QuotientGroup.continuous_mk.comp continuous_snd
  have hfc : Continuous f :=
    (huc.comp (hmk1.prodMk hmk2)).add ((hs_cont.comp hmk1).smul
      (hψc.comp ((hoff.comp continuous_fst).prodMk hmk2)))
  have P1 := liftCochain_mul_coe s hs (ψ := ψ) (u := u)
  have P2 := liftCochain_mul_coe_left s hs (u := u) hψ
  have P3 := liftCochain_crossed s hs hψ hu
  have P4 := liftCochain_one_apply (hs := hs) hψ hs1' hu1
  have hsec := coboundaryTwo_eq_section (hs := hs) (ψ := fun g => ψ g) P1 P2 P3
  have hfix : ∀ (g h j : G) (n : N), (n : G) • coboundaryTwo f g h j = coboundaryTwo f g h j :=
    fun g h j n => smul_coboundaryTwo (ψ := fun g => ψ g) P2 P3 P4 n g h j
  -- the obstruction, a `3`-cocycle on `G ⧸ N` with values in `M ^ N`
  let z : (G ⧸ N) × (G ⧸ N) × (G ⧸ N) → FixedPoints.addSubgroup N C.M := fun p =>
    ⟨coboundaryTwo f (s p.1) (s p.2.1) (s p.2.2), fun n => hfix _ _ _ n⟩
  have hFc : Continuous fun p : G × G × G => coboundaryTwo f p.1 p.2.1 p.2.2 := by
    simp only [coboundaryTwo]
    fun_prop
  have hzc : Continuous z := continuous_induced_rng.2
    (hFc.comp ((hs_cont.comp continuous_fst).prodMk ((hs_cont.comp
      (continuous_fst.comp continuous_snd)).prodMk (hs_cont.comp
        (continuous_snd.comp continuous_snd)))) :)
  have hsm : ∀ (a : G ⧸ N) (y : FixedPoints.addSubgroup N C.M), ((a • y : _) : C.M) =
      s a • (y : C.M) := fun a y => by
    rw [← coe_smul_fixedPoints, hs]
  have hmul : ∀ a b c d : G ⧸ N, coboundaryTwo f (s a * s b) (s c) (s d) =
      coboundaryTwo f (s (a * b)) (s c) (s d) := fun a b c d => by
    rw [hsec]
    simp only [QuotientGroup.mk_mul, hs]
    rfl
  have hmul2 : ∀ a b c d : G ⧸ N, coboundaryTwo f (s a) (s b * s c) (s d) =
      coboundaryTwo f (s a) (s (b * c)) (s d) := fun a b c d => by
    rw [hsec]
    simp only [QuotientGroup.mk_mul, hs]
    rfl
  have hmul3 : ∀ a b c d : G ⧸ N, coboundaryTwo f (s a) (s b) (s c * s d) =
      coboundaryTwo f (s a) (s b) (s (c * d)) := fun a b c d => by
    rw [hsec]
    simp only [QuotientGroup.mk_mul, hs]
    rfl
  have hzcoc : ∀ a b c d : G ⧸ N, a • z (b, c, d) - z (a * b, c, d) + z (a, b * c, d) -
      z (a, b, c * d) + z (a, b, c) = 0 := fun a b c d => by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, hsm, ZeroMemClass.coe_zero]
    change s a • coboundaryTwo f (s b) (s c) (s d) - coboundaryTwo f (s (a * b)) (s c) (s d) +
      coboundaryTwo f (s a) (s (b * c)) (s d) - coboundaryTwo f (s a) (s b) (s (c * d)) +
      coboundaryTwo f (s a) (s b) (s c) = 0
    rw [← hmul, ← hmul2, ← hmul3]
    exact coboundaryTwo_cocycle f _ _ _ _
  obtain ⟨β, hβc, hβ⟩ := exists_continuous_d2_eq h3 z hzc hzcoc
  -- the corrected cocycle
  let c : C.M := (β (1, 1) : C.M)
  have hcfix : ∀ n : N, (n : G) • c = c := fun n => (β (1, 1)).2 n
  let f' : G × G → C.M := fun p => f p - (β ((p.1 : G ⧸ N), (p.2 : G ⧸ N)) : C.M) + p.1 • c
  have hβz : ∀ g h j : G, coboundaryTwo f g h j = g • (β ((h : G ⧸ N), (j : G ⧸ N)) : C.M) -
      (β (((g * h : G) : G ⧸ N), (j : G ⧸ N)) : C.M) +
      (β ((g : G ⧸ N), ((h * j : G) : G ⧸ N)) : C.M) -
      (β ((g : G ⧸ N), (h : G ⧸ N)) : C.M) := fun g h j => by
    have := congrArg Subtype.val (hβ (g : G ⧸ N) (h : G ⧸ N) (j : G ⧸ N))
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, coe_smul_fixedPoints,
      ← QuotientGroup.mk_mul] at this
    rw [this, hsec]
  have hf'c : Continuous f' :=
    (hfc.sub (continuous_subtype_val.comp (hβc.comp (hmk1.prodMk hmk2)))).add
      (continuous_fst.smul continuous_const)
  have hf'Z2 : f' ∈ Z2 G C.M := mem_Z2_iff.2 ⟨hf'c, fun g h j => by
    have key := hβz g h j
    simp only [coboundaryTwo] at key
    simp only [f', smul_add, smul_sub, mul_smul]
    linear_combination (norm := abel) -key⟩
  -- normalization and fibers of the corrected cocycle
  have hf1 : ∀ x : G, f (x, 1) = 0 := fun x => by
    simpa using liftCochain_apply_coe (s := s) (hs := hs) hψ1 hu1' x 1
  have hβ1 : ∀ g : G, (β ((g : G ⧸ N), 1) : C.M) = g • c := fun g => by
    have hz : z ((g : G ⧸ N), 1, 1) = 0 := Subtype.ext (by
      change coboundaryTwo f (s g) (s 1) (s 1) = 0
      simp [coboundaryTwo, hs1', hf1])
    have := congrArg Subtype.val (hβ (g : G ⧸ N) 1 1)
    simp only [hz, mul_one, AddSubgroup.coe_add, AddSubgroup.coe_sub, coe_smul_fixedPoints,
      ZeroMemClass.coe_zero] at this
    linear_combination (norm := abel) -this
  have hβ1' : ∀ b : G ⧸ N, (β (1, b) : C.M) = c := fun b => by
    have hz : z (1, 1, b) = 0 := Subtype.ext (by
      change coboundaryTwo f (s 1) (s 1) (s b) = 0
      rw [hs1']
      exact coboundaryTwo_one P4 _ _)
    have := congrArg Subtype.val (hβ 1 1 b)
    simp only [hz, one_mul, one_smul, AddSubgroup.coe_add, AddSubgroup.coe_sub,
      ZeroMemClass.coe_zero] at this
    linear_combination (norm := abel) this
  have hN1 : ∀ n : N, ((n : G) : G ⧸ N) = 1 := fun n => (QuotientGroup.eq_one_iff _).2 n.2
  have h0' : IsNormalized N f' := fun g n => by
    simp only [f', hN1, hβ1]
    rw [show f (g, n) = 0 from liftCochain_apply_coe hψ1 hu1' g n]
    abel
  have hfib : ∀ (n : N) (g : G), f' (n, g) = ψ g n := fun n g => by
    simp only [f', hN1, hβ1', hcfix]
    rw [show f (n, g) = ψ g n from liftCochain_coe_apply hs1' hu1 n g]
    abel
  -- the class
  let F2 : Z2 G C.M := ⟨f', hf'Z2⟩
  refine ⟨explicitH2AddEquivContinuousCohomology G C.M F2, ?_, ?_⟩
  · change restriction G C.M N 2 _ = 0
    rw [restriction_two_apply, AddEquivClass.map_eq_zero_iff, explicitRes2_mk, H2pi_eq_zero_iff]
    convert zero_mem (B2 N C.M)
    funext p
    exact h0' p.1 p.2
  · rw [edge_apply F2 h0']
    congr 2
    apply Subtype.ext
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [edgeCocycle_apply, edgeValue]
      have : fiberCocycle F2.2 h0' g = ⟨ψ g, hψmem _⟩ :=
        Subtype.ext (funext fun n => hfib n g)
      rw [this, hψcls]

/-- **The Hochschild–Serre map in low degrees.** For a closed normal subgroup `N` of a profinite
group `G` there is a map `ρ : H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` on the kernel `H²(G, M)₁` of
restriction to `N`, natural in the coefficients, such that

```text
H²(G ⧸ N, M ^ N) → H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M)) → H³(G ⧸ N, M ^ N)
```

is exact at `H²(G, M)₁`, and `ρ` is onto when `H³(G ⧸ N, M ^ N) = 0`. It continues the five-term
sequence of `HochschildSerre.lean`. Here `H¹(N, M)` is replaced by `V` through `C.e`, and `ρ C` is
a function on all of `H²(G, M)` that matters only on `H²(G, M)₁`, where it is additive. The map
is `edge`; its surjectivity is `edge_surjective`.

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

end Surjective

end SectionConjecture.Foundations.HochschildSerre
