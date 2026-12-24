import SectionConjecture.PartI.OuterPullbackFinite
import SectionConjecture.PartI.OuterGalS
import SectionConjecture.PartI.CohomologySpecialization
import SectionConjecture.Standard.OuterPullbackCohomology
import SectionConjecture.Standard.GaloisLocalization

/-!
# Finite dimensionality of the rational cohomology of open subgroups of `Π_v`

Input for `finiteDimensional_H2_twistOpen` (`LocalPDOpen.lean`, draft §5, splitglobal.tex
l.337–346). Let `k` be a finite extension of `ℚ_ℓ`, `Π_v` the pullback of a continuous outer
action `G_k → Out(Δ)` and `U` an open subgroup of `Π_v`. Then `Hⁿ(U, ℚ_p(φ^e))` is finite
dimensional for a character `φ` of `G_k` with values in `ℤ_p^×`.

* `PartI.HasFinitePCohomology.of_isOpen`: finite `p`-primary cohomology passes to open
  subgroups.
* `isOpenEmbedding_resolutionSpec`, `exists_smul_mem_range_resolutionSpec`: a continuous
  semilinear open embedding of coefficients `X → Y` whose image absorbs `Y` under the powers of a
  scalar `c` induces open embeddings on the coinduced resolutions, whose images absorb them, when
  the group is compact. For `ℤ_p ⊆ ℚ_p` and `c = p`: a continuous cochain with values in `ℚ_p` has
  compact, hence bounded, image, so `p^k` times it is integral.
* `span_range_cohomologySpecialization_eq_top`: then `Hⁿ(G, Y)` is spanned by the image of
  `Hⁿ(G, X)`. For `ℤ_p(ψ) ⊆ ℚ_p(ψ)` this is `Hⁿ(G, ℚ_p(ψ)) = Hⁿ(G, ℤ_p(ψ))[1/p]` (J. Tate,
  *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2).
* `finiteDimensional_continuousCohomology_twist_of_isOpen`: the finite dimensionality, from
  `hasFinitePCohomology_outerPullback_local` and `Standard.finite_continuousCohomology_twistRep`.
* `continuous_localOuter`: the local outer action `G_k → G_K → G → Out(Δ)` is continuous.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI TopRep Topology

section Transfer

variable {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Finite `p`-primary cohomology passes to open subgroups** of a compact group `G`. An open
subgroup `H` of an open subgroup `U` of `G` is an open subgroup of `G`, and the cohomology of a
finite discrete `H`-module injects into that of its transport to the image of `H` in `G`
(`injective_map_of_rightInverse`). -/
theorem PartI.HasFinitePCohomology.of_isOpen [CompactSpace G] (hG : HasFinitePCohomology p G)
    (U : Subgroup G) (hU : IsOpen (U : Set G)) : HasFinitePCohomology p U := by
  obtain ⟨b, hb⟩ := hG
  refine ⟨b, fun H M hM hcard i ↦ ?_⟩
  have hU' (x : G) (hx : x ∈ H.toSubgroup.map U.subtype) : x ∈ U := by
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  let H' : OpenSubgroup G :=
    { toSubgroup := H.toSubgroup.map U.subtype
      isOpen' := hU.isOpenMap_subtype_val _ H.isOpen }
  have hH (x : H'.toSubgroup) : (⟨x, hU' x x.2⟩ : U) ∈ H.toSubgroup := by
    obtain ⟨y, hy, hxy⟩ := x.2
    have : y = ⟨x, hU' x x.2⟩ := Subtype.ext hxy
    exact this ▸ hy
  let φ : H'.toSubgroup →ₜ* H.toSubgroup :=
    { toFun := fun x ↦ ⟨⟨x, hU' x x.2⟩, hH x⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk fun x ↦ hU' x x.2).subtype_mk hH }
  let ψ : H.toSubgroup →ₜ* H'.toSubgroup :=
    { toFun := fun y ↦ ⟨(y : U), Subgroup.mem_map_of_mem _ y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hφψ : ∀ g, φ (ψ g) = g := fun _ ↦ rfl
  have : DiscreteTopology M.V := hM.discrete
  have hX : IsSmoothDiscrete ℤ M := ⟨hM.discrete, fun x ↦ (isOpen_discrete {x}).preimage
    (hM.continuous_action.comp (continuous_id.prodMk continuous_const))⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have : CompactSpace H.toSubgroup :=
    isCompact_iff_compactSpace.mp (H.toSubgroup.isClosed_of_isOpen H.isOpen).isCompact
  have hinj := injective_map_of_rightInverse φ ψ hφψ M hX i
  have hM' : IsFiniteDiscreteRep (TopRep.res (φ : H'.toSubgroup →* H.toSubgroup) M) :=
    { finite := hM.finite
      discrete := hM.discrete
      continuous_action := hM.continuous_action.comp
        ((φ.continuous.comp continuous_fst).prodMk continuous_snd) }
  obtain ⟨hfin, hsub⟩ := hb H' _ hM' hcard i
  exact ⟨Finite.of_injective _ hinj, fun hi ↦ by
    have := hsub hi
    exact hinj.subsingleton⟩

end Transfer

section Comparison

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S] [TopologicalSpace R]
  [TopologicalSpace S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep R G} {Y : TopRep S G}

omit [Group G] [IsTopologicalGroup G] in
/-- A continuous map `G → B` with values in the image of an inducing map `e : A → B` lifts to a
continuous map `G → A`. -/
theorem ContinuousMap.exists_comp_eq_of_range_subset {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : C(A, B)) (he : IsInducing e) (y : C(G, B))
    (h : Set.range y ⊆ Set.range e) : ∃ x : C(G, A), e.comp x = y := by
  choose x hx using fun g ↦ h ⟨g, rfl⟩
  refine ⟨⟨x, he.continuous_iff.mpr ?_⟩, ContinuousMap.ext hx⟩
  convert y.continuous using 1
  funext g
  exact hx g

/-- **The coinduced resolutions embed openly.** For a compact group, a continuous semilinear open
embedding of coefficients induces open embeddings `resolutionSpec f i` in every degree: on
`C(G, -)` postcomposition with an open embedding is an embedding, with image the open set of maps
with values in the open image. -/
theorem isOpenEmbedding_resolutionSpec [CompactSpace G] (f : X →SL[algebraMap R S] Y)
    (hf : IsOpenEmbedding f) : ∀ i, IsOpenEmbedding (resolutionSpec f i)
  | 0 => hf
  | i + 1 => by
    have ih := isOpenEmbedding_resolutionSpec f hf i
    let e : C(resolutionX X i, resolutionX Y i) :=
      ⟨resolutionSpec f i, (resolutionSpec f i).continuous⟩
    have hfun : ⇑(resolutionSpec f (i + 1)) =
        (e.comp : C(G, resolutionX X i) → C(G, resolutionX Y i)) := by
      funext x
      exact ContinuousMap.ext fun g ↦ resolutionSpec_succ_apply f i x g
    have hrange : Set.range (e.comp : C(G, resolutionX X i) → C(G, resolutionX Y i)) =
        {y : C(G, resolutionX Y i) | Set.range y ⊆ Set.range e} := by
      ext y
      refine ⟨?_, fun h ↦ ContinuousMap.exists_comp_eq_of_range_subset e ih.isInducing y h⟩
      rintro ⟨x, rfl⟩ _ ⟨g, rfl⟩
      exact ⟨x g, rfl⟩
    rw [hfun]
    refine ⟨ContinuousMap.isEmbedding_postcomp e ih.isEmbedding, ?_⟩
    rw [hrange]
    exact ContinuousMap.isOpen_setOfPred_range_subset ih.isOpen_range

/-- **Bounded cochains.** For a compact group, if the image of a continuous semilinear open
embedding `f : X → Y` absorbs `Y` under the powers of `c`, then so does the image of
`resolutionSpec f i`. For `y : G → Y_i`, the sets `{g | c^k • y g ∈ im f_i}` are open and
increasing and cover `G`, so one of them is `G`. -/
theorem exists_smul_mem_range_resolutionSpec [CompactSpace G] (f : X →SL[algebraMap R S] Y)
    (hf : IsOpenEmbedding f) (c : R)
    (habs : ∀ y : Y, ∃ k : ℕ, algebraMap R S c ^ k • y ∈ Set.range f) :
    ∀ i (y : resolutionX Y i), ∃ k : ℕ, algebraMap R S c ^ k • y ∈ Set.range (resolutionSpec f i)
  | 0 => habs
  | i + 1 => fun y ↦ by
    have ih := exists_smul_mem_range_resolutionSpec f hf c habs i
    have hemb := isOpenEmbedding_resolutionSpec f hf i
    have hW (w : resolutionX Y i) (hw : w ∈ Set.range (resolutionSpec f i)) :
        algebraMap R S c • w ∈ Set.range (resolutionSpec f i) := by
      obtain ⟨x, rfl⟩ := hw
      exact ⟨c • x, (resolutionSpec f i).map_smulₛₗ c x⟩
    let y' : C(G, resolutionX Y i) := y
    let V : ℕ → Set G := fun k ↦
      {g | algebraMap R S c ^ k • y' g ∈ Set.range (resolutionSpec f i)}
    have hV (k : ℕ) : IsOpen (V k) :=
      hemb.isOpen_range.preimage ((continuous_const_smul _).comp y'.continuous)
    have hmono : Monotone V := monotone_nat_of_le_succ fun k g hg ↦ by
      change algebraMap R S c ^ (k + 1) • y' g ∈ Set.range (resolutionSpec f i)
      rw [pow_succ', mul_smul]
      exact hW _ hg
    obtain ⟨k, hk⟩ := isCompact_univ.elim_directed_cover V hV
      (fun g _ ↦ Set.mem_iUnion.mpr (ih (y' g))) hmono.directed_le
    let e : C(resolutionX X i, resolutionX Y i) :=
      ⟨resolutionSpec f i, (resolutionSpec f i).continuous⟩
    obtain ⟨x, hx⟩ := ContinuousMap.exists_comp_eq_of_range_subset e hemb.isInducing
      (algebraMap R S c ^ k • y') (by
        rintro _ ⟨g, rfl⟩
        exact hk (Set.mem_univ g))
    refine ⟨k, x, ?_⟩
    apply ContinuousMap.ext
    intro g
    rw [resolutionSpec_succ_apply]
    exact DFunLike.congr_fun hx g

/-- **Rational cohomology is spanned by integral classes** (J. Tate, *Relations between K₂ and
Galois cohomology*, Invent. Math. 36 (1976), §2). Let `G` be compact and `f : X → Y` a
continuous equivariant semilinear open embedding of coefficients whose image absorbs `Y` under the
powers of `c`, with `c` invertible in `S`. Then `Hⁿ(G, Y)` is spanned over `S` by the image of
`Hⁿ(G, X)`. A cocycle `z` with values in `Y` has `c^k • z` equal to the image of a cochain `x`
with values in `X` (`exists_smul_mem_range_resolutionSpec`), and `x` is an invariant cocycle as
`f` is injective, so `[z] = c^{-k} • f_*[x]`. -/
theorem span_range_cohomologySpecialization_eq_top [CompactSpace G] (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (hemb : IsOpenEmbedding f) (c : R)
    (hc : IsUnit (algebraMap R S c))
    (habs : ∀ y : Y, ∃ k : ℕ, algebraMap R S c ^ k • y ∈ Set.range f) (n : ℕ) :
    Submodule.span S (Set.range (cohomologySpecialization f hf n)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective (homogeneousCochains Y) n z
  let y := (homogeneousCochains Y).iCycles n z
  obtain ⟨k, x, hx⟩ := exists_smul_mem_range_resolutionSpec f hemb c habs (n + 1) y.val
  have hinj (j : ℕ) := (isOpenEmbedding_resolutionSpec f hemb j).injective
  have hxinv (g : G) : (resolutionX X (n + 1)).ρ g x = x := by
    apply hinj
    rw [resolutionSpec_equivariant f hf, hx, map_smul, y.prop g]
  let x' : (homogeneousCochains X).X n := ⟨x, hxinv⟩
  have hdy : (d Y (n + 1)).hom y.val = 0 := by
    have h := congrArg Subtype.val
      (HomologicalComplex.d_iCycles_apply (homogeneousCochains Y) (n + 1) z)
    rw [homogeneousCochains.d_apply] at h
    exact h
  have hd : ((homogeneousCochains X).d n (n + 1)).hom x' = 0 := by
    apply Subtype.ext
    rw [homogeneousCochains.d_apply]
    apply hinj
    change resolutionSpec f (n + 1 + 1) ((d X (n + 1)).hom x) = resolutionSpec f (n + 1 + 1) 0
    rw [resolutionSpec_comm_d, hx, map_smul, hdy, smul_zero, map_zero]
  let z' := (homogeneousCochains X).cyclesMkOfEq x' (n + 1) (by simp) hd
  have hz' : cocyclesSpecialization f hf n z' = algebraMap R S c ^ k • z := by
    apply HomologicalComplex.iCycles_injective (homogeneousCochains Y) n
    rw [iCycles_cocyclesSpecialization, HomologicalComplex.iCycles_cyclesMkOfEq, map_smul]
    exact Subtype.ext hx
  have hz : (homogeneousCochains Y).homologyπ n z =
      ((hc.unit⁻¹ : Sˣ) : S) ^ k • cohomologySpecialization f hf n
        (ContinuousCohomology.π X n z') := by
    rw [cohomologySpecialization_π, hz', map_smul, smul_smul, ← mul_pow,
      hc.val_inv_mul, one_pow, one_smul]
  rw [hz]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [TopologicalSpace R] [TopologicalSpace S] in
/-- The span of the image of a finitely generated module under a semilinear map is finitely
generated. -/
theorem Submodule.fg_span_range_semilinear {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [Module.Finite R M] (F : M →ₛₗ[algebraMap R S] N) :
    (Submodule.span S (Set.range F)).FG := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨s.image F, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_image]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    have hm : m ∈ Submodule.span R (s : Set M) := hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem F hx))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

end Comparison

section Local

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]

/-- The inclusion `ℤ_p(ψ) → ℚ_p(φ)` of twists of the trivial representation of `U`, for
characters with `φ = ψ` in `ℚ_p^×`. -/
def intRatTwistCLM {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    (ψ : U →* ℤ_[p]ˣ) (φ : U →* ℚ_[p]ˣ) :
    twistRep ψ (trivialRep ℤ_[p] ℤ_[p] U) →SL[algebraMap ℤ_[p] ℚ_[p]]
      twistRep φ (trivialRep ℚ_[p] ℚ_[p] U) where
  toFun x := algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])
  map_add' _ _ := map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_subtype_val

/-- **`Hⁿ(U, ℚ_p(φ^e))` is finite dimensional** (draft §5, splitglobal.tex l.337–346). Let `k` be
a finite extension of `ℚ_ℓ`, `ρ : G_k → Out(Δ)` a continuous outer action for a curve of genus
`g ≥ 2`, `U` an open subgroup of `Π_v = OuterPullback ρ`, and `φ` a character of `G_k` with
values in `ℤ_p^×`, through a continuous `ψ`. Then `Hⁿ(U, ℚ_p(φ^e))` is finite dimensional.

`Π_v`, hence `U`, has finite `p`-primary cohomology (`hasFinitePCohomology_outerPullback_local`,
`PartI.HasFinitePCohomology.of_isOpen`), so `Hⁿ(U, ℤ_p(ψ^e))` is a finitely generated
`ℤ_p`-module (`Standard.finite_continuousCohomology_twistRep`), and its image spans
`Hⁿ(U, ℚ_p(φ^e))` (`span_range_cohomologySpecialization_eq_top`). -/
theorem finiteDimensional_continuousCohomology_twist_of_isOpen (ℓ : ℕ) [Fact ℓ.Prime]
    (k : Type) [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {ρ : Field.absoluteGaloisGroup k →* ContinuousOut (GeomProP K F p)} (hρ : Continuous ρ)
    (ψ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ) (hψ : Continuous ψ)
    (φ : Field.absoluteGaloisGroup k →* ℚ_[p]ˣ)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((ψ σ : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback ρ)) (hU : IsOpen (U : Set (OuterPullback ρ))) (e n : ℕ) :
    FiniteDimensional ℚ_[p] (continuousCohomology n
      (twistRep ((φ ^ e).comp ((OuterPullback.proj ρ).comp U.subtype))
        (trivialRep ℚ_[p] ℚ_[p] U))) := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have := OuterPullback.compactSpace ρ hD hρ
  have := OuterPullback.t2Space ρ hD
  have := OuterPullback.totallyDisconnectedSpace ρ hD
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hfin := (hasFinitePCohomology_outerPullback_local p ℓ k hF hg hρ).of_isOpen U hU
  let ψU := (ψ ^ e).comp ((OuterPullback.proj ρ).comp U.subtype)
  let φU := (φ ^ e).comp ((OuterPullback.proj ρ).comp U.subtype)
  have hψU : Continuous ψU :=
    ((hψ.pow e).comp ((OuterPullback.continuous_proj ρ).comp continuous_subtype_val)).congr
      fun _ ↦ rfl
  have := Standard.finite_continuousCohomology_twistRep p hfin ψU hψU n
  let f := intRatTwistCLM p ψU φU
  have hf : ∀ g x, f ((twistRep ψU (trivialRep ℤ_[p] ℤ_[p] U)).ρ g x) =
      (twistRep φU (trivialRep ℚ_[p] ℚ_[p] U)).ρ g (f x) := fun g x ↦ by
    change algebraMap ℤ_[p] ℚ_[p] (((ψU g : ℤ_[p]ˣ) : ℤ_[p]) * (x : ℤ_[p])) =
      ((φU g : ℚ_[p]ˣ) : ℚ_[p]) * algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])
    rw [map_mul]
    congr 1
    change ((ψ (OuterPullback.proj ρ g) ^ e : ℤ_[p]ˣ) : ℤ_[p]) =
      ((φ (OuterPullback.proj ρ g) ^ e : ℚ_[p]ˣ) : ℚ_[p])
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hφ]
    exact PadicInt.coe_pow _ _
  have hemb : IsOpenEmbedding f := PadicInt.isOpenEmbedding_coe
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hc : IsUnit (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) := by
    rw [map_natCast]
    exact hp0.isUnit
  have habs (y : twistRep φU (trivialRep ℚ_[p] ℚ_[p] U)) :
      ∃ k : ℕ, algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) ^ k • y ∈ Set.range f := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖(y : ℚ_[p])‖
      (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)
    have hle : ‖(p : ℚ_[p]) ^ k * (y : ℚ_[p])‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast]
      have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) k
      rw [inv_mul_le_iff₀ hpk, mul_one]
      exact hk.le
    refine ⟨k, ⟨(p : ℚ_[p]) ^ k * (y : ℚ_[p]), hle⟩, ?_⟩
    rw [map_natCast]
    rfl
  have hspan := span_range_cohomologySpecialization_eq_top f hf hemb (p : ℤ_[p]) hc habs n
  have hfg := Submodule.fg_span_range_semilinear (cohomologySpecialization f hf n)
  rw [hspan] at hfg
  exact Module.finite_def.mpr hfg

omit [Fact p.Prime] in
/-- The local outer action `G_k → Out(Δ)` is continuous: the outer action of `G_K` is, since
`π₁(X) → G_K` is a quotient map, and so is the decomposition map. -/
theorem continuous_localOuter {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)}
    (π : GK K F →* G) (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
    (hF : IsCurveFunctionField K F) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p) :
    Continuous (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) := by
  have h1 : Continuous (ρ.comp π) := by
    refine (isQuotientMap_pi1Res hF).continuous_iff.mpr ?_
    have : Continuous (ρ.comp (π.comp (pi1Res K F))) := hπ ▸ continuous_outerPi1 K F p
    exact this
  exact h1.comp (Standard.decompHom ι).continuous

/-- **`Hⁿ(U, ℚ_p(φ^e))` is finite dimensional for the local group** (draft §5, splitglobal.tex
l.337–346): `finiteDimensional_continuousCohomology_twist_of_isOpen` for the local outer action
`G_k → G_K → G → Out(Δ)` (`continuous_localOuter`) and the cyclotomic character `φ` of `G_k`. -/
theorem finiteDimensional_continuousCohomology_twist_localOuter {G : Type} [Group G]
    {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G) (k : Type) [Field k]
    [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
    (φ : Field.absoluteGaloisGroup k →* ℚ_[p]ˣ) (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℚ_[ℓ] k]
    [FiniteDimensional ℚ_[ℓ] k] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))))
    (hU : IsOpen (U : Set (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)))))
    (e n : ℕ) :
    FiniteDimensional ℚ_[p] (continuousCohomology n
      (twistRep ((φ ^ e).comp
        ((OuterPullback.proj (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))).comp
          U.subtype)) (trivialRep ℚ_[p] ℚ_[p] U))) := by
  let ψ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ :=
    ((cyclotomicCharacter (Kbar K F) p).comp
      (MulSemiringAction.toRingAut (GK K F) (Kbar K F))).comp
      (Standard.decompHom ι).toMonoidHom
  have hψ : Continuous ψ :=
    (cyclotomicCharacter.continuous p K (Kbar K F)).comp (Standard.decompHom ι).continuous
  exact finiteDimensional_continuousCohomology_twist_of_isOpen p ℓ k hF hg
    (continuous_localOuter p π k ι hF hπ) ψ hψ φ hφ U hU e n

end Local

end SectionConjecture

end
