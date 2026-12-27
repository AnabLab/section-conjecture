import SectionConjecture.Foundations.DegreeZeroClass
import SectionConjecture.Standard.ExtCoinduced

/-!
# `Ext` along a surjection whose kernel is acyclic up to `n`

Let `φ : H → D` be a continuous surjection of profinite groups with kernel `N`, `B` a discrete
`H`-module and `A` a discrete `D`-module killed by `n`. If multiplication by `n` is bijective on
`Hⁱ(N, B)` for all `i ≥ 1`, then `Extʳ_D(A, B ^ N) → Extʳ_H(A, B)` is bijective for all `r`
(`bijective_extRes_of_surjective`). Nothing is assumed about the divisibility of `B ^ N`.

The proof is by dimension shifting along `0 → B → I → Q → 0` with `I = C(H, -)` injective. Let `C`
be the image of `I ^ N` in `Q ^ N`. Then `0 → B ^ N → I ^ N → C → 0` is exact with `I ^ N`
injective, and `Q ^ N ⧸ C = H¹(N, B)`, on which `n` is bijective, so that `A` has no `Ext` into it.
Hence `C` can be replaced by `Q ^ N` in the induction.

Together with Shapiro's lemma for closed subgroups this gives `bijective_extRes_of_coinduced`:
`Ext` into a product of modules coinduced along homomorphisms with such kernels is the product of
the `Ext` groups over the sources.
-/

namespace SectionConjecture.Standard

open CategoryTheory Limits Abelian TauCeti TauCeti.ContCohomology

namespace DiscreteMod

section Divisible

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

private theorem mk₀_nsmul' {A B : DiscreteMod D} (n : ℕ) (f : A ⟶ B) :
    Ext.mk₀ (n • f) = n • Ext.mk₀ f :=
  map_nsmul (Ext.addEquiv₀ (X := A) (Y := B)).symm n f

/-- If `n` kills `A` and is bijective on `E`, then `Extʳ(A, E) = 0`. -/
theorem ext_eq_zero_of_bijective_nsmul {n : ℕ} {A : DiscreteMod D} (hA : n • 𝟙 A = 0)
    (E : Type) [AddCommGroup E] [TopologicalSpace E] [DiscreteTopology E] [DistribMulAction D E]
    [ContinuousSMul D E] (hE : Function.Bijective fun x : E ↦ n • x) {r : ℕ}
    (e : Ext A (of D E) r) : e = 0 := by
  have hkill (e : Ext A (of D E) r) : n • e = 0 := by
    have h : (Ext.mk₀ (n • 𝟙 A)).comp e (zero_add r) = n • e := by
      rw [mk₀_nsmul']
      refine ((((Ext.bilinearComp A A (of D E) 0 r r (zero_add r)).flip e).map_nsmul _ _)).trans ?_
      exact congrArg (n • ·) (Ext.mk₀_id_comp e)
    rw [← h, hA, Ext.mk₀_zero, Ext.zero_comp]
  let m : E ≃+ E := AddEquiv.ofBijective (nsmulAddMonoidHom n) hE
  have hm (x : E) : n • m.symm x = x := m.apply_symm_apply x
  let k : E →+[D] E := { m.symm.toAddMonoidHom with
    map_smul' := fun d x ↦ hE.1 (by
      change n • m.symm (d • x) = n • d • m.symm x
      rw [hm, smul_comm n d, hm]) }
  have hk : n • ofHom k = 𝟙 (of D E) :=
    (smooth D).ι.map_injective (by ext x; exact hm x)
  calc e = e.comp (Ext.mk₀ (n • ofHom k)) (add_zero r) := by rw [hk, Ext.comp_mk₀_id]
    _ = n • e.comp (Ext.mk₀ (ofHom k)) (add_zero r) := by
      rw [mk₀_nsmul']
      exact ((Ext.bilinearComp A (of D E) (of D E) r 0 r (add_zero r)) e).map_nsmul _ _
    _ = 0 := hkill _

/-- In `0 → C → F → E → 0` with `n` killing `A` and bijective on `E`, the map
`Extʳ(A, C) → Extʳ(A, F)` is bijective. -/
theorem bijective_comp_incl {n : ℕ} {A : DiscreteMod D} (hA : n • 𝟙 A = 0)
    {C F E : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction D C] [ContinuousSMul D C] [AddCommGroup F] [TopologicalSpace F]
    [DiscreteTopology F] [DistribMulAction D F] [ContinuousSMul D F] [AddCommGroup E]
    [TopologicalSpace E] [DiscreteTopology E] [DistribMulAction D E] [ContinuousSMul D E]
    (S : DiscreteShortExact D C F E) (hE : Function.Bijective fun x : E ↦ n • x) (r : ℕ) :
    Function.Bijective fun e : Ext A (of D C) r ↦
      e.comp (Ext.mk₀ (ofHom ({ S.incl with map_smul' := S.incl_equivariant } : C →+[D] F)))
        (add_zero r) := by
  constructor
  · refine (injective_iff_map_eq_zero ((Ext.mk₀ (shortComplexOf S).f).postcomp A
      (add_zero r))).mpr fun x hx ↦ ?_
    cases r with
    | zero =>
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      have : Mono (shortComplexOf S).f := (shortExact_shortComplexOf S).mono_f
      exact Ext.postcomp_mk₀_injective_of_mono A (shortComplexOf S).f
        (hx.trans (_root_.map_zero ((Ext.mk₀ (shortComplexOf S).f).postcomp A (add_zero 0))).symm)
    | succ r =>
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ (shortExact_shortComplexOf S) x hx rfl
      have hy : y = 0 := ext_eq_zero_of_bijective_nsmul hA E hE y
      rw [hy, Ext.zero_comp]
  · exact fun x ↦ Ext.covariant_sequence_exact₂ _ (shortExact_shortComplexOf S) x
      (ext_eq_zero_of_bijective_nsmul hA E hE _)

end Divisible

section Connecting

open TauCeti.ContinuousCohomology

variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
  {B I Q : Type} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction N B] [ContinuousSMul N B] [AddCommGroup I] [TopologicalSpace I]
  [DiscreteTopology I] [DistribMulAction N I] [ContinuousSMul N I] [AddCommGroup Q]
  [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction N Q] [ContinuousSMul N Q]

omit [IsTopologicalGroup N] [CompactSpace N] [ContinuousSMul N Q] in
private lemma degreeZeroClass_sub_nsmul [IsTopologicalGroup N] (q q' : Q)
    (hq : ∀ g : N, g • q = q) (hq' : ∀ g : N, g • q' = q') (n : ℕ)
    (hs : ∀ g : N, g • (q - n • q') = q - n • q') :
    degreeZeroClass (ofDiscreteModule ℤ N Q) (q - n • q') hs =
      degreeZeroClass (ofDiscreteModule ℤ N Q) q hq -
        n • degreeZeroClass (ofDiscreteModule ℤ N Q) q' hq' := by
  simp only [degreeZeroClass]
  rw [← map_nsmul, ← map_sub]
  rfl

omit [IsTopologicalGroup N] [CompactSpace N] [ContinuousSMul N Q] in
private lemma degreeZeroClass_nsmul [IsTopologicalGroup N] (q : Q) (hq : ∀ g : N, g • q = q)
    (n : ℕ) (hs : ∀ g : N, g • (n • q) = n • q) :
    degreeZeroClass (ofDiscreteModule ℤ N Q) (n • q) hs =
      n • degreeZeroClass (ofDiscreteModule ℤ N Q) q hq := by
  simp only [degreeZeroClass]
  rw [← map_nsmul]
  rfl

omit [ContinuousSMul N B] [ContinuousSMul N Q] in
/-- For `0 → B → I → Q → 0` with `H¹(N, I) = 0` and `n` bijective on `H¹(N, B)`, multiplication by
`n` is bijective on the cokernel `H¹(N, B)` of `I ^ N → Q ^ N`. -/
theorem nsmul_invariants_of_bijective (S : DiscreteShortExact N B I Q) {n : ℕ}
    (hn : Function.Bijective fun x : continuousCohomology 1 (ofDiscreteModule ℤ N B) ↦ n • x)
    [Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ N I))] :
    (∀ q : Q, (∀ g : N, g • q = q) → ∀ x : I, (∀ g : N, g • x = x) → S.proj x = n • q →
      ∃ y : I, (∀ g : N, g • y = y) ∧ S.proj y = q) ∧
    ∀ q : Q, (∀ g : N, g • q = q) → ∃ q' : Q, (∀ g : N, g • q' = q') ∧
      ∃ y : I, (∀ g : N, g • y = y) ∧ S.proj y = q - n • q' := by
  have hlift (q : Q) (hq : ∀ g : N, g • q = q)
      (h : S.delta 0 (degreeZeroClass (ofDiscreteModule ℤ N Q) q hq) = 0) :
      ∃ y : I, (∀ g : N, g • y = y) ∧ S.proj y = q := by
    obtain ⟨y, hy⟩ := (S.longExact_exact₃ 0 _).1 h
    exact Foundations.exists_eq_of_degreeZeroClass_eq_coeffMap _ hy
  have hdiff (q q' : Q) (hq : ∀ g : N, g • q = q) (hq' : ∀ g : N, g • q' = q') :
      ∀ g : N, g • (q - n • q') = q - n • q' := fun g ↦ by
    rw [smul_sub, smul_comm g n, hq, hq']
  constructor
  · intro q hq x hx hxq
    refine hlift q hq (hn.1 ?_)
    have hnq (g : N) : g • n • q = n • q := by rw [smul_comm g n, hq]
    have hz : S.delta 0 (degreeZeroClass (ofDiscreteModule ℤ N Q) (n • q) hnq) = 0 := by
      refine (S.longExact_exact₃ 0 _).2 ⟨degreeZeroClass (ofDiscreteModule ℤ N I) x hx, ?_⟩
      refine (map_degreeZeroClass (X := ofDiscreteModule ℤ N I) (ContinuousMonoidHom.id N) _ x
        hx).trans ?_
      congr 1
    rw [degreeZeroClass_nsmul q hq n hnq, map_nsmul] at hz
    exact hz.trans (smul_zero n).symm
  · intro q hq
    obtain ⟨z, hz⟩ := hn.2 (S.delta 0 (degreeZeroClass (ofDiscreteModule ℤ N Q) q hq))
    obtain ⟨w, rfl⟩ := (S.longExact_exact₁ 0 z).1 (Subsingleton.elim _ _)
    obtain ⟨q', hq', rfl⟩ := exists_degreeZeroClass_eq w
    refine ⟨q', hq', hlift _ (hdiff q q' hq hq') ?_⟩
    rw [degreeZeroClass_sub_nsmul q q' hq hq', map_sub, map_nsmul]
    exact sub_eq_zero.mpr hz.symm

end Connecting

section Invariants

variable {H D : Type} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]

/-- The invariants `B ^ N` of a discrete `H`-module under the kernel `N` of a surjection
`φ : H → D`, as a discrete `D`-module. -/
def KerInv (φ : H →ₜ* D) (_ : Function.Surjective φ) (B : Type) [AddCommGroup B]
    [DistribMulAction H B] : Type :=
  FixedPoints.addSubgroup (φ : H →* D).ker B

namespace KerInv

variable (φ : H →ₜ* D) (hφ : Function.Surjective φ) (B : Type) [AddCommGroup B]
    [DistribMulAction H B]

instance : AddCommGroup (KerInv φ hφ B) :=
  inferInstanceAs (AddCommGroup (FixedPoints.addSubgroup (φ : H →* D).ker B))

instance : TopologicalSpace (KerInv φ hφ B) := ⊥

instance : DiscreteTopology (KerInv φ hφ B) := ⟨rfl⟩

/-- The inclusion `B ^ N → B`. -/
def val : KerInv φ hφ B →+ B := (FixedPoints.addSubgroup (φ : H →* D).ker B).subtype

lemma val_injective : Function.Injective (val φ hφ B) := Subtype.val_injective

variable {B}

/-- An element fixed by the kernel. -/
def mk (b : B) (hb : ∀ h : H, φ h = 1 → h • b = b) : KerInv φ hφ B :=
  ⟨b, fun h ↦ hb h.1 h.2⟩

@[simp]
lemma val_mk (b : B) (hb : ∀ h : H, φ h = 1 → h • b = b) : val φ hφ B (mk φ hφ b hb) = b := rfl

variable {φ hφ}

lemma smul_val (x : KerInv φ hφ B) (h : H) (hh : φ h = 1) : h • val φ hφ B x = val φ hφ B x :=
  x.2 ⟨h, hh⟩

lemma smul_val_congr (x : KerInv φ hφ B) {h h' : H} (hh : φ h = φ h') :
    h • val φ hφ B x = h' • val φ hφ B x := by
  have h1 : φ (h'⁻¹ * h) = 1 := by rw [map_mul, map_inv, hh, inv_mul_cancel]
  have h2 := smul_val x _ h1
  rw [mul_smul, inv_smul_eq_iff] at h2
  exact h2

lemma smul_smul_val (x : KerInv φ hφ B) (h k : H) (hk : φ k = 1) :
    k • h • val φ hφ B x = h • val φ hφ B x := by
  rw [← mul_smul]
  exact smul_val_congr x (by rw [map_mul, hk, one_mul])

noncomputable instance : SMul D (KerInv φ hφ B) where
  smul d x := mk φ hφ (Function.surjInv hφ d • val φ hφ B x) fun k hk ↦ smul_smul_val x _ k hk

lemma val_smul (h : H) (x : KerInv φ hφ B) : val φ hφ B (φ h • x) = h • val φ hφ B x :=
  smul_val_congr x (Function.surjInv_eq hφ _)

noncomputable instance : DistribMulAction D (KerInv φ hφ B) where
  one_smul x := val_injective φ hφ B (by
    have h := val_smul (1 : H) x
    rwa [map_one, one_smul] at h)
  mul_smul d e x := by
    obtain ⟨h, rfl⟩ := hφ d
    obtain ⟨k, rfl⟩ := hφ e
    refine val_injective φ hφ B ?_
    rw [← map_mul, val_smul, val_smul, val_smul, mul_smul]
  smul_zero d := by
    obtain ⟨h, rfl⟩ := hφ d
    refine val_injective φ hφ B ?_
    rw [val_smul, _root_.map_zero, smul_zero]
  smul_add d x y := by
    obtain ⟨h, rfl⟩ := hφ d
    refine val_injective φ hφ B ?_
    rw [val_smul, _root_.map_add, _root_.map_add, val_smul, val_smul, smul_add]

instance [CompactSpace H] [T2Space D] [IsTopologicalGroup D] [TopologicalSpace B]
    [DiscreteTopology B] [ContinuousSMul H B] : ContinuousSMul D (KerInv φ hφ B) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun x ↦ ?_
  have hq : Topology.IsQuotientMap φ :=
    φ.continuous_toFun.isClosedMap.isQuotientMap φ.continuous_toFun hφ
  refine hq.isOpen_preimage.mp ?_
  convert stabilizer_isOpen H (val φ hφ B x) using 1
  ext h
  refine Iff.trans (Iff.symm (val_injective φ hφ B).eq_iff) ?_
  rw [val_smul]
  rfl

variable (φ hφ)

/-- Functoriality of the invariants. -/
def map {B' : Type} [AddCommGroup B'] [DistribMulAction H B'] (p : B →+ B')
    (hp : ∀ (h : H) (b : B), p (h • b) = h • p b) : KerInv φ hφ B →+[D] KerInv φ hφ B' where
  toFun x := mk φ hφ (p (val φ hφ B x)) fun h hh ↦ by rw [← hp, smul_val x h hh]
  map_zero' := val_injective φ hφ B' ((congrArg p (_root_.map_zero _)).trans (_root_.map_zero p))
  map_add' x y := val_injective φ hφ B'
    ((congrArg p (_root_.map_add _ _ _)).trans (_root_.map_add p _ _))
  map_smul' d x := by
    obtain ⟨h, rfl⟩ := hφ d
    refine val_injective φ hφ B' ?_
    change p (val φ hφ B (φ h • x)) = val φ hφ B' (φ h • _)
    rw [val_smul, val_smul, hp]
    rfl

@[simp]
lemma val_map {B' : Type} [AddCommGroup B'] [DistribMulAction H B'] (p : B →+ B')
    (hp : ∀ (h : H) (b : B), p (h • b) = h • p b) (x : KerInv φ hφ B) :
    val φ hφ B' (map φ hφ p hp x) = p (val φ hφ B x) := rfl

/-- `B ^ N` is coinduced from `B` along `H → D`. -/
theorem isCoinducedFamily [TopologicalSpace B] :
    IsCoinducedFamily (fun _ : Unit ↦ φ) fun _ ↦ val φ hφ B := by
  intro c hc hcφ
  refine ⟨mk φ hφ (c () 1) fun h hh ↦ ?_, fun _ d ↦ ?_, fun y hy ↦ val_injective φ hφ B ?_⟩
  · rw [← hcφ, hh, mul_one]
  · obtain ⟨h, rfl⟩ := hφ d
    rw [val_smul, val_mk, ← hcφ, mul_one]
  · have h := hy () 1
    rw [one_smul] at h
    exact h

end KerInv

end Invariants

section Surjection

variable {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H] [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [CompactSpace D] [T2Space D]

private theorem subsingleton_continuousCohomology_injCoind (N : Subgroup H)
    (hN : IsClosed (N : Set H)) (B : Type) [AddCommGroup B] (i : ℕ) :
    Subsingleton (continuousCohomology (i + 1) (ofDiscreteModule ℤ N (InjCoind H B))) := by
  let : TopologicalSpace (InjHull B) := ⊥
  have : DiscreteTopology (InjHull B) := ⟨rfl⟩
  let : DistribMulAction H (InjHull B) :=
    { smul := fun _ d ↦ d
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl }
  exact HochschildSerreFinite.subsingleton_continuousCohomology_restrict_discreteCoind N
    (X := InjHull B) hN i

omit [CompactSpace D] in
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
  have hNc : IsClosed ((φ : H →* D).ker : Set H) :=
    isClosed_singleton.preimage φ.continuous_toFun
  have : CompactSpace (φ : H →* D).ker := isCompact_iff_compactSpace.mp hNc.isCompact
  have hunit {X Y : Type _} (f : X → Y) :
      Function.Bijective f ↔ Function.Bijective fun x (_ : Unit) ↦ f x :=
    ((Equiv.funUnique Unit Y).symm.bijective.of_comp_iff' f).symm
  induction r generalizing F B with
  | zero =>
    refine (hunit _).2 (IsCoinducedFamily.bijective_extRes_zero (φ := fun _ : Unit ↦ φ)
      (π := fun _ ↦ j) (fun _ ↦ hj) (fun c hc hcφ ↦ ?_) A)
    obtain ⟨x, hx⟩ := hfix (c () 1) fun h hh ↦ by rw [← hcφ, hh, mul_one]
    refine ⟨x, fun _ d ↦ ?_, fun y hy ↦ hinj ?_⟩
    · obtain ⟨h, rfl⟩ := hφ d
      rw [hj, hx, ← hcφ, mul_one]
    · have h := hy () 1
      rw [one_smul] at h
      exact h.trans hx.symm
  | succ r ih =>
    let T := injCoindShortExact H B
    let R := T.restrict (φ : H →* D).ker
    have hI (i : ℕ) := subsingleton_continuousCohomology_injCoind (φ : H →* D).ker hNc B i
    have hnI (i : ℕ) : Function.Bijective fun x : continuousCohomology (i + 1)
        (ofDiscreteModule ℤ (φ : H →* D).ker (InjCoind H B)) ↦ n • x :=
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    have hnQ (i : ℕ) : Function.Bijective fun x : continuousCohomology (i + 1)
        (ofDiscreteModule ℤ (φ : H →* D).ker (InjCoindQuotient H B)) ↦ n • x := by
      have := R.isIso_delta (i + 1)
      have hb : Function.Bijective (R.delta (i + 1)) :=
        ConcreteCategory.bijective_of_isIso (R.delta (i + 1))
      refine (Function.Bijective.of_comp_iff' hb _).1 ?_
      convert (hn (i + 1)).comp hb using 1
      funext x
      exact map_nsmul (R.delta (i + 1)).hom n x
    let p := KerInv.map φ hφ T.proj T.proj_equivariant
    let C : AddSubgroup (KerInv φ hφ (InjCoindQuotient H B)) := p.toAddMonoidHom.range
    have hC : ∀ d : D, ∀ x ∈ C, d • x ∈ C := by
      rintro d _ ⟨x, rfl⟩
      exact ⟨d • x, map_smul p d x⟩
    let := C.restrictDistribMulAction hC
    let := C.quotientDistribMulAction hC
    have : ContinuousSMul D C := C.restrictDistribMulAction_continuousSMul hC
    have : ContinuousSMul D (KerInv φ hφ (InjCoindQuotient H B) ⧸ C) :=
      C.quotientDistribMulAction_continuousSMul hC
    let U : DiscreteShortExact D C (KerInv φ hφ (InjCoindQuotient H B))
      (KerInv φ hφ (InjCoindQuotient H B) ⧸ C) := DiscreteShortExact.ofAddSubgroup C hC
    -- multiplication by `n` is bijective on the cokernel of `I ^ N → Q ^ N`
    have hE : Function.Bijective fun x : KerInv φ hφ (InjCoindQuotient H B) ⧸ C ↦ n • x := by
      obtain ⟨h1, h2⟩ := nsmul_invariants_of_bijective R (hn 0)
      constructor
      · refine (injective_iff_map_eq_zero (nsmulAddMonoidHom n :
          KerInv φ hφ (InjCoindQuotient H B) ⧸ C →+ _)).2 fun x hx ↦ ?_
        obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff (n • q)).1 hx
        obtain ⟨z, hz, hzq⟩ := h1 _ (fun g ↦ KerInv.smul_val q g g.2) _
          (fun g ↦ KerInv.smul_val y g g.2) (congrArg (KerInv.val φ hφ _) hy)
        exact (QuotientAddGroup.eq_zero_iff q).2
          ⟨KerInv.mk φ hφ z fun h hh ↦ hz ⟨h, hh⟩, KerInv.val_injective φ hφ _ hzq⟩
      · intro x
        obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨q', hq', z, hz, hzq⟩ := h2 _ (fun g ↦ KerInv.smul_val q g g.2)
        let q₁ := KerInv.mk φ hφ q' fun h hh ↦ hq' ⟨h, hh⟩
        refine ⟨(q₁ : KerInv φ hφ (InjCoindQuotient H B) ⧸ C), ?_⟩
        refine (QuotientAddGroup.eq (a := n • q₁)).2 ?_
        refine ⟨KerInv.mk φ hφ z fun h hh ↦ hz ⟨h, hh⟩, KerInv.val_injective φ hφ _ ?_⟩
        exact hzq.trans (sub_eq_neg_add _ _)
    -- the sequence `0 → F → I ^ N → C → 0`
    let S : DiscreteShortExact D F (KerInv φ hφ (InjCoind H B)) C :=
      { incl := AddMonoidHom.mk' (fun x ↦ KerInv.mk φ hφ (T.incl (j x)) fun h hh ↦ by
          rw [← T.incl_equivariant, ← hj, hh, one_smul]) fun x y ↦ KerInv.val_injective φ hφ _
            ((congrArg T.incl (_root_.map_add j x y)).trans (_root_.map_add T.incl _ _))
        proj := p.toAddMonoidHom.rangeRestrict
        incl_equivariant := fun d x ↦ by
          obtain ⟨h, rfl⟩ := hφ d
          refine KerInv.val_injective φ hφ _ ?_
          refine Eq.trans ?_ (KerInv.val_smul h _).symm
          exact (congrArg T.incl (hj h x)).trans (T.incl_equivariant h (j x))
        proj_equivariant := fun d x ↦ Subtype.ext (map_smul p d x)
        incl_injective := fun x y hxy ↦
          hinj (T.incl_injective (congrArg (KerInv.val φ hφ _) hxy))
        proj_surjective := p.toAddMonoidHom.rangeRestrict_surjective
        exact := fun x ↦ by
          constructor
          · intro hx
            obtain ⟨b, hb⟩ := (T.exact (KerInv.val φ hφ _ x)).1
              (congrArg (fun y : C ↦ KerInv.val φ hφ _ y.1) hx)
            obtain ⟨y, hy⟩ := hfix b fun h hh ↦ T.incl_injective (by
              rw [T.incl_equivariant, hb, KerInv.smul_val x h hh])
            exact ⟨y, KerInv.val_injective φ hφ _ ((congrArg T.incl hy).trans hb)⟩
          · rintro ⟨y, rfl⟩
            exact Subtype.ext (KerInv.val_injective φ hφ _ (T.proj_incl (j y))) }
    have hIinj : Injective (of D (KerInv φ hφ (InjCoind H B))) :=
      (KerInv.isCoinducedFamily φ hφ).injective (φ := fun _ : Unit ↦ φ)
        (Y := fun _ ↦ InjCoind H B) fun _ h x ↦ KerInv.val_smul h x
    have hfixInv (X : Type) [AddCommGroup X] [DistribMulAction H X] (b : X)
        (hb : ∀ h : H, φ h = 1 → h • b = b) : ∃ x, KerInv.val φ hφ X x = b :=
      ⟨KerInv.mk φ hφ b hb, rfl⟩
    have hcI := ih (KerInv φ hφ (InjCoind H B)) (InjCoind H B) (KerInv.val φ hφ _)
      (fun h x ↦ KerInv.val_smul h x) (KerInv.val_injective φ hφ _) (hfixInv _) hnI
    have hcQ := ih (KerInv φ hφ (InjCoindQuotient H B)) (InjCoindQuotient H B) (KerInv.val φ hφ _)
      (fun h x ↦ KerInv.val_smul h x) (KerInv.val_injective φ hφ _) (hfixInv _) hnQ
    let c : C →+ InjCoindQuotient H B := (KerInv.val φ hφ _).comp C.subtype
    have hc (h : H) (x : C) : c (φ h • x) = h • c x := KerInv.val_smul h x.1
    have hcC : Function.Bijective (extRes φ A c hc r) := by
      convert hcQ.comp (bijective_comp_incl hA U hE r) using 1
      funext e
      exact (extRes_comp_ofHom φ A _ (KerInv.val φ hφ _) (fun h x ↦ KerInv.val_smul h x) c hc
        (fun _ ↦ rfl) e).symm
    refine (hunit _).2 (bijective_extRes_succ (fun _ : Unit ↦ φ) S (fun _ ↦ T) (fun _ ↦ j)
      (fun _ ↦ KerInv.val φ hφ _) (fun _ ↦ c) (fun _ ↦ hj) (fun _ h x ↦ KerInv.val_smul h x)
      (fun _ ↦ hc) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) A r ((hunit _).1 hcI).2 ((hunit _).1 hcC))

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
  let D (j) : Subgroup G := (φ j : H j →* G).range
  have hD (j) : IsClosed (D j : Set G) := by
    have h : IsCompact (Set.range (φ j)) := isCompact_range (φ j).continuous_toFun
    exact h.isClosed
  have : ∀ j, CompactSpace (D j) := fun j ↦ isCompact_iff_compactSpace.mp (hD j).isCompact
  -- `φ j` as a surjection onto its image
  let ψ (j) : H j →ₜ* D j :=
    { (φ j : H j →* G).rangeRestrict with
      continuous_toFun := (φ j).continuous_toFun.subtype_mk _ }
  have hψ (j) : Function.Surjective (ψ j) := (φ j : H j →* G).rangeRestrict_surjective
  have hψφ (j) (h : H j) : ((ψ j h : D j) : G) = φ j h := rfl
  have hker (j) : (ψ j : H j →* D j).ker = (φ j : H j →* G).ker :=
    (φ j : H j →* G).ker_rangeRestrict
  let W (j) := KerInv (ψ j) (hψ j) (Y j)
  let v (j) : W j →+ Y j := KerInv.val (ψ j) (hψ j) (Y j)
  have hv (j) (h : H j) (x : W j) : v j (ψ j h • x) = h • v j x := KerInv.val_smul h x
  have hvi (j) : Function.Injective (v j) := KerInv.val_injective _ _ _
  let ρ (j) : X →+ W j := AddMonoidHom.mk' (fun x ↦ KerInv.mk (ψ j) (hψ j) (π j x) fun h hh ↦ by
      have hh' : φ j h = 1 := congrArg Subtype.val hh
      rw [← hπ, hh', one_smul]) fun x y ↦ hvi j (_root_.map_add (π j) x y)
  have hvρ (j) (x : X) : v j (ρ j x) = π j x := rfl
  have hρ (j) (h : D j) (x : X) :
      ρ j (ContinuousMonoidHom.subgroupSubtype (D j) h • x) = h • ρ j x := by
    obtain ⟨h, rfl⟩ := hψ j h
    refine hvi j ?_
    rw [hv, hvρ, hvρ, ← hπ]
    rfl
  have hXD : IsCoinducedFamily (fun j ↦ ContinuousMonoidHom.subgroupSubtype (D j)) ρ := by
    intro c hc hcD
    obtain ⟨x, hx, hu⟩ := hX (fun j g ↦ v j (c j g)) (fun j ↦ (hc j).comp (v j)) fun j h g ↦ by
      rw [← hv, ← hcD]
      rfl
    exact ⟨x, fun j g ↦ hvi j (hx j g), fun y hy ↦ hu y fun j g ↦ congrArg (v j) (hy j g)⟩
  have h1 := bijective_extRes_of_subgroups D hD A r X W ρ hρ hXD
  have h2 (j) : Function.Bijective (extRes (ψ j)
      ((res (ContinuousMonoidHom.subgroupSubtype (D j))).obj A) (v j) (hv j) r) := by
    refine bijective_extRes_of_surjective (ψ j) (hψ j) (n := n) _ ?_ r (W j) (Y j) (v j) (hv j)
      (hvi j) (fun b hb ↦ ⟨KerInv.mk _ _ b hb, rfl⟩) ?_
    · rw [← (res (ContinuousMonoidHom.subgroupSubtype (D j))).map_id, ← Functor.map_nsmul, hA,
        Functor.map_zero]
    · rw [hker]
      exact hn j
  refine (congrArg Function.Bijective (funext fun e ↦ funext fun j ↦ ?_)).mpr
    ((Function.Bijective.piMap h2).comp h1)
  exact (extRes_extRes (ContinuousMonoidHom.subgroupSubtype (D j)) (ψ j) A (ρ j) (hρ j) (v j) (hv j)
    (π j) (hπ j) (fun _ ↦ rfl) e).symm

end Main

end DiscreteMod

end SectionConjecture.Standard
