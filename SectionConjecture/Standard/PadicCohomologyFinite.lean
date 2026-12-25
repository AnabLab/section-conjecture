import SectionConjecture.Standard.TwistCohomologyFinite

/-!
# Integral cohomology of a `p`-adic representation is finitely generated

Let `G` be a compact group and `X` a representation of `G` on a `ℤ_p`-module with the `p`-adic
topology (`IsPadicTop`), with continuous orbit maps and finite `X / p X`; for example `ℤ_p^ι` for
a finite type `ι` (`isPadicTop_pi`, `finite_quotient_pi`). If `Hⁱ(G, M)` is finite for every
finite discrete `G`-module `M` killed by `p`, then the continuous cohomology `Hⁱ(G, X)` is a
finitely generated `ℤ_p`-module (`finite_continuousCohomology_of_isPadicTop`). This holds for a
profinite group with finite `p`-primary cohomology
(`finite_continuousCohomology_of_hasFinitePCohomology`). J. Tate, *Relations between `K₂` and
Galois cohomology*, Invent. Math. 36 (1976), Proposition 2.2; J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Corollary 2.7.6.

The proof is that of `Standard/TwistCohomologyFinite.lean` for `ℤ_p(ψ)`, with the reduction
`X → X / p X` (`modPRep`) in place of `ℤ_p(ψ) → 𝔽_p(ψ)`:

* the reduction has the equivariant continuous family of sections `σ(h, z) = h · s(h⁻¹ · z)`
  for any set-theoretic section `s` (`modPSect`), so a class of `Hⁱ(G, X)` that vanishes in
  `Hⁱ(G, X / p X)` is divisible by `p` (`exists_smul_eq_of_map_eq_zero`);
* hence `Hⁱ(G, X) / p` is finite (`finite_quotient_of_finite_modP`), and Nakayama's lemma on the
  `p`-adically complete cochains (`finite_homology_of_finite_quotient`) concludes.
-/

noncomputable section

open IsLocalRing CategoryTheory Filter Topology Set

namespace SectionConjecture.Standard.PadicCochains

variable {p : ℕ} [Fact p.Prime]

/-! ### Modules with the `p`-adic topology -/

section PadicTop

/-- **Multiplication by `p` is an embedding** on a module with the `p`-adic topology: it is
injective, continuous and open, the image of `x + p^m V` being `p x + p^(m + 1) V`. -/
theorem IsPadicTop.isEmbedding_smul {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℤ_[p] V]
    (hV : IsPadicTop p V) : IsEmbedding fun v : V ↦ (p : ℤ_[p]) • v := by
  refine (IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_const_smul _)
    (fun a b h ↦ sub_eq_zero.1 (hV.torsionFree _ (by rw [smul_sub, h, sub_self])))
    fun U hU ↦ isOpen_iff_mem_nhds.2 ?_).isEmbedding
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨m, hm⟩ := hV.mem_nhds_iff (hU.mem_nhds hx)
  have hopen : IsOpen {y : V | y - (p : ℤ_[p]) • x ∈
      ((maximalIdeal ℤ_[p]) ^ (m + 1) • ⊤ : Submodule ℤ_[p] V)} :=
    (hV.isOpen (m + 1)).preimage (continuous_id.sub continuous_const)
  refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun y hy ↦ ?_
  obtain ⟨b, hb⟩ := (mem_pow_smul_top_iff _ _).1 hy
  refine ⟨x + (p : ℤ_[p]) ^ m • b, hm _ (by simpa using pow_smul_mem m b), ?_⟩
  change (p : ℤ_[p]) • (x + (p : ℤ_[p]) ^ m • b) = y
  rw [smul_add, smul_smul, ← pow_succ', hb]
  abel

/-- The multiples of `p^k` in `ℤ_p^ι` are the functions with values in `p^k ℤ_p`. -/
theorem mem_pow_smul_top_pi_iff {ι : Type*} (k : ℕ) (v : ι → ℤ_[p]) :
    v ∈ ((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] (ι → ℤ_[p])) ↔
      ∀ i, v i ∈ ((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] ℤ_[p]) := by
  simp only [mem_pow_smul_top_iff]
  refine ⟨fun ⟨y, hy⟩ i ↦ ⟨y i, by rw [← hy]; rfl⟩, fun h ↦ ?_⟩
  choose y hy using h
  exact ⟨y, funext hy⟩

/-- **`ℤ_p^ι` has the `p`-adic topology** for a finite type `ι`. -/
theorem isPadicTop_pi (ι : Type*) [Finite ι] : IsPadicTop p (ι → ℤ_[p]) := by
  have hS (k : ℕ) : (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] (ι → ℤ_[p])) :
      Set (ι → ℤ_[p])) = ⋂ i, (fun v : ι → ℤ_[p] ↦ v i) ⁻¹'
        (((maximalIdeal ℤ_[p]) ^ k • ⊤ : Submodule ℤ_[p] ℤ_[p]) : Set ℤ_[p]) := by
    ext v
    simp only [SetLike.mem_coe, mem_pow_smul_top_pi_iff, mem_iInter, mem_preimage]
  refine ⟨fun v hv ↦ funext fun i ↦ isPadicTop_padicInt.torsionFree _ (congrFun hv i),
    fun k ↦ ?_, fun U hU ↦ ?_, inferInstance, isPrecomplete_pi ι⟩
  · rw [hS]
    exact isOpen_iInter_of_finite fun i ↦
      (isPadicTop_padicInt.isOpen k).preimage (continuous_apply i)
  · have := Fintype.ofFinite ι
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨I, t, ht, htU⟩ := hU
    choose k hk using fun i ↦ isPadicTop_padicInt.basis (p := p) (t i) (ht i)
    refine ⟨∑ i, k i, fun v hv ↦ htU fun i _ ↦ hk i ?_⟩
    have hle : ((maximalIdeal ℤ_[p]) ^ (∑ j, k j) • ⊤ : Submodule ℤ_[p] ℤ_[p]) ≤
        (maximalIdeal ℤ_[p]) ^ k i • ⊤ :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right
        (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)))
    exact hle ((mem_pow_smul_top_pi_iff _ v).1 hv i)

/-- `ℤ_p^ι / p` is finite for a finite type `ι`: the reductions of the coordinates modulo `p`
determine the class. -/
theorem finite_quotient_pi (ι : Type*) [Finite ι] :
    Finite ((ι → ℤ_[p]) ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] (ι → ℤ_[p]))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (Fp p) := inferInstanceAs (Finite (ZMod p))
  refine Finite.of_surjective (fun φ : ι → Fp p ↦ Submodule.mkQ _ fun i ↦ liftFp (φ i))
    fun q ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
  refine ⟨fun i ↦ toFp (v i), ?_⟩
  change Submodule.mkQ _ (fun i ↦ liftFp (toFp (v i))) = Submodule.mkQ _ v
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    ← pow_one (maximalIdeal ℤ_[p]), mem_pow_smul_top_pi_iff]
  intro i
  have h0 : toFp (liftFp (toFp (v i)) - v i) = 0 := by rw [map_sub, toFp_liftFp, sub_self]
  rw [← RingHom.mem_ker, ker_toFp, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton'] at h0
  obtain ⟨a, ha⟩ := h0
  exact (mem_pow_smul_top_iff _ _).2 ⟨a, by rw [pow_one, smul_eq_mul, mul_comm]; exact ha⟩

end PadicTop

/-! ### Reduction modulo `p` -/

section Reduction

variable {G : Type} [Group G] (X : TopRep.{0} ℤ_[p] G)

/-- `X / p X` with the discrete topology, the carrier of `modPRep`. -/
@[nolint unusedArguments]
def ModP : Type := X.V ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] X.V)

instance : AddCommGroup (ModP X) :=
  inferInstanceAs (AddCommGroup (X.V ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] X.V)))

instance : TopologicalSpace (ModP X) := ⊥

instance : DiscreteTopology (ModP X) := ⟨rfl⟩

instance : IsTopologicalAddGroup (ModP X) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

instance : ContinuousSMul ℤ (ModP X) := ⟨continuous_of_discreteTopology⟩

/-- The reduction `X → X / p X`. -/
def toModP : X.V →+ ModP X :=
  (Submodule.mkQ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] X.V)).toAddMonoidHom

/-- The reduction is onto. -/
theorem toModP_surjective : Function.Surjective (toModP X) :=
  Submodule.mkQ_surjective _

/-- The kernel of the reduction consists of the multiples of `p`. -/
theorem toModP_eq_zero_iff (v : X.V) :
    toModP X v = 0 ↔ ∃ w, (p : ℤ_[p]) • w = v := by
  rw [← pow_one (p : ℤ_[p]), ← mem_pow_smul_top_iff, pow_one]
  exact Submodule.Quotient.mk_eq_zero _

/-- The action of `g` on `X / p X`, induced by its action on `X`. -/
def modPMap (g : G) : ModP X →+ ModP X :=
  (Submodule.mapQ _ _ (X.ρ g).toLinearMap
    (Submodule.smul_top_le_comap_smul_top _ _)).toAddMonoidHom

/-- The reduction is equivariant. -/
theorem modPMap_toModP (g : G) (v : X.V) : modPMap X g (toModP X v) = toModP X (X.ρ g v) :=
  rfl

/-- The unit acts trivially on `X / p X`. -/
theorem modPMap_one (z : ModP X) : modPMap X 1 z = z := by
  obtain ⟨v, rfl⟩ := toModP_surjective X z
  rw [modPMap_toModP, map_one]
  rfl

/-- The action on `X / p X` is multiplicative. -/
theorem modPMap_mul (g h : G) (z : ModP X) :
    modPMap X (g * h) z = modPMap X g (modPMap X h z) := by
  obtain ⟨v, rfl⟩ := toModP_surjective X z
  rw [modPMap_toModP, modPMap_toModP, modPMap_toModP, map_mul]
  rfl

/-- The action of `G` on `X / p X`. -/
def modPAction : G →* (ModP X →L[ℤ] ModP X) where
  toFun g := ⟨(modPMap X g).toIntLinearMap, continuous_of_discreteTopology⟩
  map_one' := ContinuousLinearMap.ext fun z ↦ modPMap_one X z
  map_mul' g h := ContinuousLinearMap.ext fun z ↦ modPMap_mul X g h z

/-- **`X / p X`**, the reduction modulo `p` of `X`, as a discrete representation over `ℤ`. -/
abbrev modPRep : TopRep ℤ G :=
  TopRep.of (ContRepresentation.ofMonoidHom (modPAction X))

variable {X} in
/-- A set-theoretic section of the reduction `X → X / p X`. -/
def liftModP (z : ModP X) : X.V :=
  (toModP_surjective X z).choose

variable {X} in
/-- `liftModP` is a section of the reduction. -/
theorem toModP_liftModP (z : ModP X) : toModP X (liftModP z) = z :=
  (toModP_surjective X z).choose_spec

/-- `X` as a representation over `ℤ`: `TopRep.restrictScalarsInt.obj X` written out. -/
abbrev intRep : TopRep ℤ G :=
  TopRep.of (ContRepresentation.restrictScalarsInt X.ρ)

/-- Multiplication by `p` on `X`. -/
def modPMul : intRep X ⟶ intRep X :=
  TopRep.ofHom
    { toContinuousLinearMap := (p : ℤ) • ContinuousLinearMap.id ℤ _
      isIntertwining' := fun g ↦ by
        ext v
        change (p : ℤ) • X.ρ g v = X.ρ g ((p : ℤ) • v)
        rw [map_zsmul] }

/-- `modPMul` is multiplication by `p`. -/
theorem modPMul_apply (v : X.V) : (modPMul X).hom v = (p : ℤ_[p]) • v := by
  change (p : ℤ) • v = _
  rw [← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_natCast]

variable {X} (hX : IsPadicTop p X.V)
include hX

/-- The reduction is continuous, `p X` being open. -/
theorem continuous_toModP : Continuous (toModP X) := by
  refine continuous_discrete_rng.2 fun q ↦ ?_
  obtain ⟨v, rfl⟩ := toModP_surjective X q
  have h : toModP X ⁻¹' {toModP X v} = (fun w ↦ w - v) ⁻¹'
      (((maximalIdeal ℤ_[p]) ^ 1 • ⊤ : Submodule ℤ_[p] X.V) : Set X.V) := by
    ext w
    rw [mem_preimage, mem_singleton_iff, mem_preimage, pow_one, SetLike.mem_coe]
    exact Submodule.Quotient.eq _
  rw [h]
  exact (hX.isOpen 1).preimage (continuous_id.sub continuous_const)

/-- The reduction `X → X / p X` as a map of representations over `ℤ`. -/
def modPRed : intRep X ⟶ modPRep X :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨(toModP X).toIntLinearMap, continuous_toModP hX⟩
      isIntertwining' := fun _ ↦ rfl }

/-- `modPRed` is the reduction. -/
theorem modPRed_apply (v : X.V) : (modPRed hX).hom v = toModP X v :=
  rfl

/-- Multiplication by `p` on `X` is an embedding. -/
theorem isEmbedding_modPMul : IsEmbedding (modPMul X).hom := by
  have h : ⇑(modPMul X).hom = fun v : X.V ↦ (p : ℤ_[p]) • v := funext (modPMul_apply X)
  rw [h]
  exact hX.isEmbedding_smul

/-- `0 → X → X → X / p X → 0`, multiplication by `p` then reduction, is exact in the middle. -/
theorem exact_modPMul_modPRed : Function.Exact (modPMul X).hom (modPRed hX).hom := by
  intro v
  rw [modPRed_apply, toModP_eq_zero_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (modPMul_apply X w).trans hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, (modPMul_apply X w).symm.trans hw⟩⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (hXc : ∀ v : X.V, Continuous fun g : G ↦ X.ρ g v)
include hXc

omit [IsTopologicalGroup G] in
/-- The orbit maps of `X / p X` are continuous. -/
theorem continuous_modPMap (z : ModP X) : Continuous fun g : G ↦ modPMap X g z := by
  obtain ⟨v, rfl⟩ := toModP_surjective X z
  exact ((continuous_toModP hX).comp (hXc v)).congr fun g ↦ (modPMap_toModP X g v).symm

/-- A continuous family of sections of the reduction `X → X / p X`, equivariant in the sense of
`TauCeti.ContinuousCohomology.cochainsMap_id_f_surjective_of_section`:
`σ(h, z) = h · s(h⁻¹ · z)` for the set-theoretic section `s = liftModP`. -/
def modPSect : C(G × ModP X, X.V) where
  toFun q := X.ρ q.1 (liftModP (modPMap X q.1⁻¹ q.2))
  continuous_toFun := by
    have h : Continuous fun q : G × ModP X ↦ X.ρ q.1 (liftModP q.2) :=
      continuous_prod_of_discrete_right.2 fun z ↦ hXc (liftModP z)
    refine continuous_prod_of_discrete_right.2 fun z ↦ ?_
    exact h.comp (continuous_id.prodMk ((continuous_modPMap hX hXc z).comp continuous_inv))

/-- `modPSect` is a family of sections of the reduction. -/
theorem modPRed_sect (h : G) (z : (modPRep X).V) :
    (modPRed hX).hom (modPSect hX hXc (h, z)) = z := by
  change toModP X (X.ρ h (liftModP (modPMap X h⁻¹ z))) = z
  rw [← modPMap_toModP, toModP_liftModP, ← modPMap_mul, mul_inv_cancel, modPMap_one]

/-- `modPSect` is equivariant: `k · σ(h, z) = σ(k h, k · z)`. -/
theorem modPSect_equivariant (k h : G) (z : (modPRep X).V) :
    (intRep X).ρ k (modPSect hX hXc (h, z)) = modPSect hX hXc (k * h, (modPRep X).ρ k z) := by
  change X.ρ k (X.ρ h (liftModP (modPMap X h⁻¹ z))) =
    X.ρ (k * h) (liftModP (modPMap X (k * h)⁻¹ (modPMap X k z)))
  rw [← modPMap_mul, mul_inv_rev, inv_mul_cancel_right, map_mul]
  rfl

/-- **A class of `Hⁱ(G, X)` that vanishes in `Hⁱ(G, X / p X)` is divisible by `p`.** -/
theorem exists_smul_eq_of_map_modPRed_eq_zero [LocallyCompactSpace G] (i : ℕ)
    (x : continuousCohomology i (intRep X))
    (hx : (ContinuousCohomology.map (X := intRep X) (ContinuousMonoidHom.id G) (modPRed hX)
      i).hom x = 0) :
    ∃ y, (p : ℤ) • y = x :=
  exists_smul_eq_of_map_eq_zero (X := intRep X) (Z := modPRep X) (modPMul X) p (modPRed hX)
    (fun _ ↦ rfl) (isEmbedding_modPMul hX) (exact_modPMul_modPRed hX) (modPSect hX hXc)
    (modPRed_sect hX hXc) (modPSect_equivariant hX hXc) i x hx

/-- **`Hⁱ(G, X) / p` is finite when `Hⁱ(G, X / p X)` is.** -/
theorem finite_quotient_of_finite_modP [LocallyCompactSpace G] (i : ℕ)
    (hZ : Finite (continuousCohomology i (modPRep X))) :
    Finite (continuousCohomology i X ⧸
      (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] (continuousCohomology i X))) := by
  set H := continuousCohomology i X
  let e : continuousCohomology i (intRep X) ≃+ H :=
    TauCeti.ContCohomology.restrictScalarsIntEquiv X i
  let r := (ContinuousCohomology.map (X := intRep X) (ContinuousMonoidHom.id G) (modPRed hX) i).hom
  let F : Set.range r → H ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] H) :=
    fun c ↦ Submodule.mkQ _ (e c.2.choose)
  refine Finite.of_surjective F fun q ↦ ?_
  obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨a, rfl⟩ := e.surjective h
  refine ⟨⟨r a, a, rfl⟩, ?_⟩
  have hc := (⟨r a, a, rfl⟩ : Set.range r).2.choose_spec
  obtain ⟨y, hy⟩ := exists_smul_eq_of_map_modPRed_eq_zero hX hXc i
    ((⟨r a, a, rfl⟩ : Set.range r).2.choose - a) (by rw [map_sub, hc, sub_self])
  change Submodule.mkQ _ (e (⟨r a, a, rfl⟩ : Set.range r).2.choose) = Submodule.mkQ _ (e a)
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub, ← hy,
    map_zsmul, ← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_natCast]
  exact Submodule.smul_mem_smul p_mem_maximalIdeal Submodule.mem_top

/-- `X / p X` is a finite discrete representation when it is finite. -/
theorem isFiniteDiscreteRep_modPRep
    (hQ : Finite (X.V ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] X.V))) :
    IsFiniteDiscreteRep (modPRep X) where
  finite := hQ
  discrete := inferInstanceAs (DiscreteTopology (ModP X))
  continuous_action := continuous_prod_of_discrete_right.2 fun z ↦ continuous_modPMap hX hXc z

end Reduction

/-- `X / p X` is killed by `p`. -/
theorem nsmul_modP_eq_zero {G : Type} [Group G] (X : TopRep.{0} ℤ_[p] G) (z : ModP X) :
    p • z = 0 := by
  obtain ⟨v, rfl⟩ := toModP_surjective X z
  rw [← map_nsmul, toModP_eq_zero_iff]
  exact ⟨v, Nat.cast_smul_eq_nsmul ℤ_[p] p v⟩

/-! ### Finite generation -/

/-- **Integral cohomology of a `p`-adic representation is finitely generated.** Let `G` be a
compact group and `X` a representation of `G` on a `ℤ_p`-module with the `p`-adic topology, with
continuous orbit maps and finite `X / p X` (for example a finite free `ℤ_p`-module, `isPadicTop_pi`
and `finite_quotient_pi`). If `Hⁱ(G, M)` is finite for every finite discrete `G`-module `M` killed
by `p`, then `Hⁱ(G, X)` is a finitely generated `ℤ_p`-module (J. Tate, *Relations between `K₂` and
Galois cohomology*, Invent. Math. 36 (1976), Proposition 2.2; NSW, *Cohomology of Number Fields*,
2nd ed., Corollary 2.7.6). -/
theorem finite_continuousCohomology_of_isPadicTop {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (X : TopRep.{0} ℤ_[p] G)
    (hX : IsPadicTop p X.V) (hXc : ∀ v : X.V, Continuous fun g : G ↦ X.ρ g v)
    (hQ : Finite (X.V ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] X.V))) (i : ℕ)
    (hG : ∀ M : TopRep.{0} ℤ G, IsFiniteDiscreteRep M → (∀ z : M.V, p • z = 0) →
      Finite (continuousCohomology i M)) :
    Module.Finite ℤ_[p] (continuousCohomology i X) := by
  have := isPrecomplete_homogeneousCochains X hX ((ComplexShape.up ℕ).prev i)
  have := isHausdorff_homogeneousCochains X hX i
  exact finite_homology_of_finite_quotient (K := TopRep.homogeneousCochains X) (i := i) rfl
    (finite_quotient_of_finite_modP hX hXc i
      (hG _ (isFiniteDiscreteRep_modPRep hX hXc hQ) (nsmul_modP_eq_zero X)))

/-- **Integral cohomology is finitely generated for a group with finite `p`-primary cohomology**
(J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976),
Proposition 2.2; NSW, *Cohomology of Number Fields*, 2nd ed., Corollary 2.7.6). For a profinite
group `G` with finite `p`-primary cohomology on its open subgroups and a representation `X` of `G`
as in `finite_continuousCohomology_of_isPadicTop`, `Hⁱ(G, X)` is a finitely generated
`ℤ_p`-module. A finite module killed by `p` has `p`-power order, and its cohomology is finite on
the open subgroup `G` itself, restriction to it being injective. -/
theorem finite_continuousCohomology_of_hasFinitePCohomology {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (hG : PartI.HasFinitePCohomology p G) (X : TopRep.{0} ℤ_[p] G) (hX : IsPadicTop p X.V)
    (hXc : ∀ v : X.V, Continuous fun g : G ↦ X.ρ g v)
    (hQ : Finite (X.V ⧸ (maximalIdeal ℤ_[p] • ⊤ : Submodule ℤ_[p] X.V))) (i : ℕ) :
    Module.Finite ℤ_[p] (continuousCohomology i X) := by
  refine finite_continuousCohomology_of_isPadicTop X hX hXc hQ i fun M hM hpM ↦ ?_
  have : Finite M.V := hM.finite
  rcases i with _ | n
  · exact finite_continuousCohomology_zero_of_finite M
  obtain ⟨b, hb⟩ := hG
  let U : OpenSubgroup G := ⊤
  have hidx : U.toSubgroup.index = 1 := Subgroup.index_top
  have hcard : ∃ m : ℕ, Nat.card M.V = p ^ m := by
    have : IsPGroup p (Multiplicative M.V) := fun g ↦ ⟨1, by
      rw [pow_one, ← ofAdd_toAdd g, ← ofAdd_nsmul, hpM, ofAdd_zero]⟩
    exact (IsPGroup.iff_card (G := Multiplicative M.V)).1 this
  have hM' : IsFiniteDiscreteRep (TopRep.res (U.toSubgroup.subtype : U.toSubgroup →* G) M) :=
    { finite := hM.finite
      discrete := hM.discrete
      continuous_action := hM.continuous_action.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) }
  have hfin := (hb U _ hM' hcard (n + 1)).1
  have : U.toSubgroup.FiniteIndex := ⟨by rw [hidx]; exact one_ne_zero⟩
  refine Finite.of_injective (TauCeti.ContinuousCohomology.res U.toSubgroup M (n + 1)).hom
    fun x y hxy ↦ ?_
  have h := TauCeti.ContinuousCohomology.index_nsmul_eq_zero_of_res_eq_zero (X := M)
    U.isOpen (x := x - y) (by rw [map_sub, hxy, sub_self])
  rwa [hidx, one_smul, sub_eq_zero] at h

end SectionConjecture.Standard.PadicCochains
