import SectionConjecture.PartI.MetroClasses
import SectionConjecture.PartI.LocalCycloH2
import SectionConjecture.PartI.GeomKernelFinite
import SectionConjecture.Standard.GaloisLocalization
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import SectionConjecture.PartI.LocalPDOpenFinite
import SectionConjecture.PartI.GeomProPOpenCohomology
import SectionConjecture.PartI.LocalPDOpenTop
import SectionConjecture.PartI.LocalCoverTate
import SectionConjecture.PartI.LocalPDOpenEdge
import SectionConjecture.PartI.GeomProPOpenDuality
import SectionConjecture.PartI.GeomProPOpenAction
import SectionConjecture.PartI.OuterGalS
import SectionConjecture.Standard.KernelH1Rep
import SectionConjecture.Standard.HochschildSerreTopRational
import SectionConjecture.Standard.HochschildSerreMiddleCup
import SectionConjecture.Standard.LocalDualityRationalOne

/-!
# Duality in the middle degree on an open subgroup of `Π_v`

Inputs for `localPD_of_isOpen` (`LocalPairing.lean`, draft §5, splitglobal.tex l.337–346). Let
`k` be a finite extension of `ℚ_ℓ` over `K`, `Π_v` the pullback of `Π` along `G_k → G_K → G`, and
`U` an open subgroup of `Π_v`, with image `G_L = H_U` in `G_k` and geometric part
`Δ_U = Δ ∩ U`. The coefficients are `ℚ_p(φ^e)` for a character `φ` of `G_k` that is the
cyclotomic character (in `LocalPairing.lean`, `φ = χ ∘ π ∘ decomp`).

The Hochschild–Serre filtration `F² ⊆ F¹ ⊆ H²(U, ℚ_p(1))` of `U → G_L` has `F¹` the kernel of
restriction to `Δ_U` (`resGeomTwist`) and `F²` the image of inflation from `H²(G_L, ℚ_p(1))`
(`inflTwist`). Its graded pieces are `H²(L, ℚ_p(1))`, `H¹(L, V_p J)` and `H⁰(L, ℚ_p)`, for `J` the
Jacobian of the curve over `L` with geometric pro-`p` fundamental group `Δ_U`.

* `two_le_genus_of_abelianSplitting`: an abelian splitting excludes genus one. In genus `≤ 1`
  the group `Δ` is commutative, so its image in `Π` is trivial, while the splitting restricts to
  the abelianization `Δ → Δ^ab = Δ`, and `Δ` is infinite.
* `LinearMap.injective_of_filtration`: the linear algebra of "perfection follows from the
  filtration" (l.346).
* `finiteDimensional_H2_twistOpen`: `H²(U, ℚ_p(1))` is finite dimensional
  (`LocalPDOpenFinite.lean`).
* `finrank_H4_twistOpen`: `H⁴(U, ℚ_p(2))` is a line, as `H⁴(U, ℚ_p(2)) ≅ H²(G_L, ℚ_p(1))`
  (`nonempty_linearEquiv_H4_twistOpen`, from the corner of Hochschild–Serre and the trace of
  `Δ_U`).
* `finrank_H2_twistImage` (`sorry`): `H²(G_L, ℚ_p(1))` is a line (local invariant).
* `exists_resGeomTwist_ne_zero`, `cup_inflTwist_ne_zero` (`sorry`): the outer pieces are lines
  and pair perfectly.
* `finrank_H2_rat_of_isOpen` (`sorry`): `H²(V, ℚ_p)` is a line for `V` open in `Δ`. Hence
  `H²(Δ_U, ℚ_p(1))` is a line (`finrank_H2_geomSub`), and so is the image of restriction to it
  (`finrank_range_resGeomTwist`).
* Restriction to `Δ_U` is onto `H²(Δ_U, ℚ_p(1))^{G_L}` (`exists_resGeomTwist_ne_zero`, by
  `Standard.exists_restriction_eq_of_forall_conjAction_eq`), as `H²(L, V_p J) = 0` (local duality,
  `Standard.subsingleton_continuousCohomology_two_of_hom_cyclotomic_eq_zero`, with the self-duality
  of `V_p J`) and `cd_p G_L = 2`. The inputs
  about `Δ_U` (`sorry`): `H¹(Δ_U, ℚ_p(1)) ≅ V_p J` is self-dual (`exists_H1_geomSub_selfDual`)
  without invariants (`eq_zero_of_forall_conjAction_H1_geomSub`), and `G_L` acts trivially on
  `H²(Δ_U, ℚ_p(1))` (`conjAction_H2_geomSub_eq_self`).
* `exists_cup_ne_zero_of_resGeomTwist_eq_zero`: the middle piece pairs perfectly, by the
  multiplicative Hochschild–Serre spectral sequence
  (`Standard.exists_cup_ne_zero_of_restriction_eq_zero`, `sorry`) and local Tate duality for
  `V_p J` with the Weil pairing (`Standard.exists_cup_ne_zero_of_cyclotomic_pairing`, `sorry`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

section Genus

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] {ρ : G →* ContinuousOut (GeomProP K F p)}

/-- **An abelian splitting excludes genus one** (draft §5, splitglobal.tex l.88–112). If the
curve has genus `g ≥ 1` and `Π → Δ^ab ⋊ G` is an abelian splitting, then `g ≥ 2`. Otherwise
`Δ ≅ SurfaceProP p g` is commutative (`isMulCommutative_geomProP`), so `Δ → Π`, `d ↦ (conj d, 1)`,
is trivial (`OuterPullback.ker_incl`), and so is its composite with the splitting, which is the
abelianization `Δ → Δ^ab = Δ`. But `Δ` is infinite (`infinite_surfaceProP`). -/
theorem two_le_genus_of_abelianSplitting (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (s : AbelianSplitting ρ) : 2 ≤ genus K F := by
  by_contra h
  have hg1 : genus K F ≤ 1 := by omega
  have := isMulCommutative_geomProP hF hg1 p
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
  have : Infinite (SurfaceProP p (genus K F)) := infinite_surfaceProP hg
  have hinf : Infinite (GeomProP K F p) := Infinite.of_injective _ e.symm.injective
  have htriv (d : GeomProP K F p) : d = 1 := by
    have h1 : OuterPullback.incl ρ d = 1 := by
      rw [← MonoidHom.mem_ker, OuterPullback.ker_incl, Subgroup.center_eq_top]
      trivial
    have h2 := s.toHom_incl d
    rw [h1, map_one] at h2
    have h3 : ((d : TopologicalAbelianization (GeomProP K F p))) = 1 :=
      SemidirectProduct.inl_injective h2.symm
    rw [QuotientGroup.eq_one_iff, commutator_eq_bot, ← SetLike.mem_coe,
      Subgroup.coe_topologicalClosure_bot] at h3
    simpa using h3
  exact not_subsingleton (GeomProP K F p) ⟨fun a b ↦ by rw [htriv a, htriv b]⟩

end Genus

/-- **Perfection from a filtration** (draft §5, splitglobal.tex l.338–346, "perfection follows
from the filtration"). Let `B : V × V → L` be bilinear, `r : V → R` and `i : W → V` linear (in the
application, restriction to the geometric part and inflation from the arithmetic quotient, so
that `F¹ = ker r ⊇ F² = im i`). Suppose that `W` and the image of `r` are nonzero, that every
nonzero class of `F²` pairs nontrivially, on either side, with every class outside `F¹` (the outer
pieces pair perfectly), and that every class of `F¹` outside `F²` pairs nontrivially with a class
of `F¹` (the middle piece pairs perfectly). Then `B` has zero left kernel. -/
theorem LinearMap.injective_of_filtration {R₀ V W Rr L : Type*} [CommRing R₀] [AddCommGroup V]
    [Module R₀ V] [AddCommGroup W] [Module R₀ W] [AddCommGroup Rr] [Module R₀ Rr]
    [AddCommGroup L] [Module R₀ L] (B : V →ₗ[R₀] V →ₗ[R₀] L) (r : V →ₗ[R₀] Rr) (i : W →ₗ[R₀] V)
    (hW : Nontrivial W) (hr : ∃ y, r y ≠ 0)
    (hout : ∀ w, w ≠ 0 → ∀ y, r y ≠ 0 → B y (i w) ≠ 0 ∧ B (i w) y ≠ 0)
    (hmid : ∀ x, r x = 0 → x ∉ LinearMap.range i → ∃ y, r y = 0 ∧ B x y ≠ 0) :
    Function.Injective B := by
  refine (injective_iff_map_eq_zero B).mpr fun x hx ↦ ?_
  have hB (y : V) : B x y = 0 := by rw [hx]; rfl
  by_contra hx0
  by_cases hrx : r x = 0
  · by_cases hxi : x ∈ LinearMap.range i
    · obtain ⟨w, rfl⟩ := hxi
      have hw : w ≠ 0 := by rintro rfl; exact hx0 (map_zero i)
      obtain ⟨y, hy⟩ := hr
      exact (hout w hw y hy).2 (hB y)
    · obtain ⟨y, -, hy⟩ := hmid x hrx hxi
      exact hy (hB y)
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact (hout w hw x hrx).1 (hB _)

section GeomTrace

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]

/-- **The rational top cohomology of an open subgroup of `Δ` is a line** (draft §5,
splitglobal.tex l.338–346, "`H²(Δ_x, ℚ_p(1)) ≅ ℚ_p`, the trace of the open pro-`p` surface
group"). Let the curve `X` with function field `F` have genus `g ≥ 1`, and let `V` be an open
subgroup of `Δ = GeomProP K F p`. Then `H²(V, ℚ_p)` is one dimensional.

Integrally, `H²(V, ℤ_p) ≅ ℤ_p`: by Shapiro's lemma (`Standard.bijective_shapiroMap`) it is
`H²(Δ, ℤ_p[Δ/V])`, the trace `ℤ_p[Δ/V] → ℤ_p` induces an isomorphism onto `H²(Δ, ℤ_p)`
(`bijective_sum_two`), and `H²(Δ, ℤ_p) ≅ ℤ_p` (`exists_H2_equiv`). Rationally,
`H²(V, ℚ_p) = H²(V, ℤ_p) ⊗ ℚ_p`: `V` is compact, so a continuous cochain `Vⁿ → ℚ_p` has
bounded denominators, the continuous cochains with values in `ℚ_p` are those with values in
`ℤ_p` tensored with `ℚ_p`, and `⊗ ℚ_p` is exact (J. Tate, *Relations between K₂ and Galois
cohomology*, Invent. Math. 36 (1976), 257–274, §2). Needs further decomposition. -/
theorem finrank_H2_rat_of_isOpen (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (V : Subgroup (GeomProP K F p)) (hV : IsOpen (V : Set (GeomProP K F p))) :
    Module.finrank ℚ_[p] (continuousCohomology 2 (trivialRep ℚ_[p] ℚ_[p] V)) = 1 := by
  have : CompactSpace V :=
    isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have : Finite (GeomProP K F p ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨e, -⟩ := exists_H2_equiv (K := K) (F := F) p hF hg
  let shapiro := LinearEquiv.ofBijective (shapiroMap ℤ_[p] ℤ_[p] V 2).hom.toLinearMap
    (bijective_shapiroMap ℤ_[p] ℤ_[p] V hV 2)
  let trace := LinearEquiv.ofBijective (ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (X := permRep ℤ_[p] ℤ_[p] V) (permRep.sum V) 2).hom.toLinearMap
    (bijective_sum_two p hF hg V hV)
  let f : trivialRep ℤ_[p] ℤ_[p] V →SL[algebraMap ℤ_[p] ℚ_[p]] trivialRep ℚ_[p] ℚ_[p] V :=
    { toFun := fun x ↦ ((x : ℤ_[p]) : ℚ_[p])
      map_add' := PadicInt.coe_add
      map_smul' := PadicInt.coe_mul
      cont := continuous_subtype_val }
  refine finrank_continuousCohomology_eq_one_of_linearEquiv f (fun _ _ ↦ rfl)
    PadicInt.isOpenEmbedding_coe (fun y ↦ ?_) 2 (shapiro.symm.trans (trace.trans e))
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖(y : ℚ_[p])‖ hp
  have hle : ‖(p : ℚ_[p]) ^ m * (y : ℚ_[p])‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast,
      inv_mul_le_iff₀ (pow_pos (by linarith) _), mul_one]
    exact hm.le
  exact ⟨m, ⟨_, hle⟩, rfl⟩

end GeomTrace

section Bilinear

/-- **A bilinear map of finite dimensional Hausdorff spaces is jointly continuous**: it is a sum
of products of coordinate functions and linear maps, which are continuous
(`LinearMap.continuous_of_finiteDimensional`). -/
theorem continuous_bilinear_of_finiteDimensional {𝕜 E F' G' : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] [AddCommGroup F'] [Module 𝕜 F']
    [TopologicalSpace F'] [IsTopologicalAddGroup F'] [ContinuousSMul 𝕜 F'] [T2Space F']
    [FiniteDimensional 𝕜 F'] [AddCommGroup G'] [Module 𝕜 G'] [TopologicalSpace G']
    [IsTopologicalAddGroup G'] [ContinuousSMul 𝕜 G'] (B : E →ₗ[𝕜] F' →ₗ[𝕜] G') :
    Continuous fun q : E × F' ↦ B q.1 q.2 := by
  let b := Module.finBasis 𝕜 E
  have h (q : E × F') : B q.1 q.2 = ∑ i, b.coord i q.1 • B (b i) q.2 := by
    calc B q.1 q.2 = B (∑ i, b.repr q.1 i • b i) q.2 := by rw [b.sum_repr]
      _ = ∑ i, b.coord i q.1 • B (b i) q.2 := by
        simp only [map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, Module.Basis.coord_apply]
  simp_rw [h]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (((b.coord i).continuous_of_finiteDimensional).comp continuous_fst).smul
    (((B (b i)).continuous_of_finiteDimensional).comp continuous_snd)

end Bilinear

section Local

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
  (φ : Field.absoluteGaloisGroup k →* ℚ_[p]ˣ)

variable (ρ) in
/-- The local group `Π_v`, the pullback of `Π` along `G_k → G_K → G`: the group
`OuterPullback (localOuter p π k ι)` of `LocalPairing.lean`. -/
abbrev LocalGroup : Type := OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))

/-- The representation `ℚ_p(φ^e)` of an open subgroup `U` of `Π_v`, through `U → G_k`. -/
abbrev twistOpen (U : Subgroup (LocalGroup p ρ π k ι)) (e : ℕ) : TopRep ℚ_[p] U :=
  twistRep ((φ ^ e).comp ((OuterPullback.proj _).comp U.subtype))
    (trivialRep ℚ_[p] ℚ_[p] U)

/-- The representation `ℚ_p(φ^e)` of a subgroup `H` of `G_k`. -/
abbrev twistSub (H : Subgroup (Field.absoluteGaloisGroup k)) (e : ℕ) : TopRep ℚ_[p] H :=
  twistRep ((φ ^ e).comp H.subtype) (trivialRep ℚ_[p] ℚ_[p] H)

/-- **The product** `ℚ_p(φ) × ℚ_p(φ) → ℚ_p(φ²)` on an open subgroup `U` of `Π_v`. -/
def twistOpenPairing (U : Subgroup (LocalGroup p ρ π k ι)) :
    TopPairing (twistOpen p π k ι φ U 1) (twistOpen p π k ι φ U 1) (twistOpen p π k ι φ U 2) where
  bil := LinearMap.mul ℚ_[p] ℚ_[p]
  cont := continuous_mul
  equivariant g a b := by
    change (((φ ^ 1) (OuterPullback.proj _ (g : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • a *
        ((((φ ^ 1) (OuterPullback.proj _ (g : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • b) =
      (((φ ^ 2) (OuterPullback.proj _ (g : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • (a * b)
    simp only [smul_eq_mul, pow_two, pow_one, Units.val_mul, MonoidHom.mul_apply]
    ring

/-- The image `H_U = G_L` of `U` in `G_k`. -/
abbrev imageSub (U : Subgroup (LocalGroup p ρ π k ι)) : Subgroup (Field.absoluteGaloisGroup k) :=
  U.map (OuterPullback.proj _)

/-- The geometric part `Δ_U = Δ ∩ U` of `U`, as a subgroup of `Δ`. -/
abbrev geomSub (U : Subgroup (LocalGroup p ρ π k ι)) : Subgroup (GeomProP K F p) :=
  U.comap (OuterPullback.incl _)

/-- The projection `U → H_U = G_L`. -/
def projOpen (U : Subgroup (LocalGroup p ρ π k ι)) : U →ₜ* imageSub p π k ι U where
  toFun u := ⟨OuterPullback.proj _ (u : LocalGroup p ρ π k ι), Subgroup.mem_map_of_mem _ u.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (((OuterPullback.continuous_proj _).comp continuous_subtype_val).subtype_mk _)

/-- The inclusion `Δ_U → U`. -/
def inclOpen (U : Subgroup (LocalGroup p ρ π k ι)) : geomSub p π k ι U →ₜ* U where
  toFun d := ⟨OuterPullback.incl _ (d : GeomProP K F p), d.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun :=
    (((OuterPullback.continuous_incl _).comp continuous_subtype_val).subtype_mk _)

/-- `ℚ_p(φ)` on `H_U`, restricted to `U`, is `ℚ_p(φ)` on `U`. -/
def twistInflCoeff (U : Subgroup (LocalGroup p ρ π k ι)) :
    TopRep.res (projOpen p π k ι U : U →* imageSub p π k ι U)
        (twistSub p k φ (imageSub p π k ι U) 1)
      ⟶ twistOpen p π k ι φ U 1 :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
      isIntertwining' := fun _ ↦ rfl }

/-- **Inflation** `H²(G_L, ℚ_p(1)) → H²(U, ℚ_p(1))` along `U → G_L`. Its image is the bottom step
`F²` of the Hochschild–Serre filtration. -/
def inflTwist (U : Subgroup (LocalGroup p ρ π k ι)) :
    continuousCohomology 2 (twistSub p k φ (imageSub p π k ι U) 1) →ₗ[ℚ_[p]]
      continuousCohomology 2 (twistOpen p π k ι φ U 1) :=
  (ContinuousCohomology.map (projOpen p π k ι U) (twistInflCoeff p π k ι φ U) 2).hom.toLinearMap

/-- **Restriction** `H²(U, ℚ_p(1)) → H²(Δ_U, ℚ_p(1))` to the geometric part. Its kernel is the
step `F¹` of the Hochschild–Serre filtration. -/
def resGeomTwist (U : Subgroup (LocalGroup p ρ π k ι)) :
    continuousCohomology 2 (twistOpen p π k ι φ U 1) →ₗ[ℚ_[p]]
      continuousCohomology 2 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
        (twistOpen p π k ι φ U 1)) :=
  (ContinuousCohomology.map (inclOpen p π k ι U) (X := twistOpen p π k ι φ U 1) (𝟙 _)
    2).hom.toLinearMap

omit [NumberField K] [CharZero F] [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The image in `G_k` of an open subgroup of the compact group `Π_v` is open: it is compact,
hence closed, and of finite index. -/
theorem isOpen_imageSub [CompactSpace (LocalGroup p ρ π k ι)] (U : Subgroup (LocalGroup p ρ π k ι))
    (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    IsOpen (imageSub p π k ι U : Set (Field.absoluteGaloisGroup k)) := by
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have := Subgroup.quotient_finite_of_isOpen U hU
  have hfi : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hd : (imageSub p π k ι U).index ∣ U.index :=
    Subgroup.index_map_dvd (H := U) (OuterPullback.proj_surjective _)
  have : (imageSub p π k ι U).FiniteIndex :=
    ⟨fun h ↦ hfi.index_ne_zero (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have hc : IsClosed (imageSub p π k ι U : Set (Field.absoluteGaloisGroup k)) := by
    rw [Subgroup.coe_map]
    exact ((U.isClosed_of_isOpen hU).isCompact.image (OuterPullback.continuous_proj _)).isClosed
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc

omit [NumberField K] [CharZero F] [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The projection `U → H_U` is onto, by definition of `H_U`. -/
theorem surjective_projOpen (U : Subgroup (LocalGroup p ρ π k ι)) :
    Function.Surjective (projOpen p π k ι U) := by
  rintro ⟨σ, u, hu, rfl⟩
  exact ⟨⟨u, hu⟩, rfl⟩

omit [NumberField K] [CharZero F] [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `Δ_U` is the kernel of `U → H_U`: an element of `Π_v` maps to `1` in `G_k` exactly when it
comes from `Δ` (`OuterPullback.ker_proj`). -/
theorem range_inclOpen_eq_ker_projOpen (U : Subgroup (LocalGroup p ρ π k ι)) :
    (inclOpen p π k ι U : geomSub p π k ι U →* U).range =
      (projOpen p π k ι U : U →* imageSub p π k ι U).ker := by
  ext u
  constructor
  · rintro ⟨d, rfl⟩
    exact MonoidHom.mem_ker.mpr (Subtype.ext (OuterPullback.proj_incl _ _))
  · intro hu
    have h : (u : LocalGroup p ρ π k ι) ∈ (OuterPullback.proj _).ker :=
      MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))
    rw [OuterPullback.ker_proj] at h
    obtain ⟨d, hd⟩ := h
    exact ⟨⟨d, show OuterPullback.incl _ d ∈ U from hd ▸ u.2⟩, Subtype.ext hd⟩

omit [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `Δ_U → U` is injective for genus `g ≥ 2`, as `Δ` has trivial centre
(`center_geomProP_eq_bot`). -/
theorem injective_inclOpen (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (U : Subgroup (LocalGroup p ρ π k ι)) : Function.Injective (inclOpen p π k ι U) :=
  fun _ _ h ↦ Subtype.ext (OuterPullback.incl_injective _ (center_geomProP_eq_bot hF hg p)
    (congrArg Subtype.val h))

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `U` acts continuously on `ℚ_p(φ)`, for the cyclotomic character `φ` of `G_k`. -/
theorem continuous_twistOpen
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) :
    Continuous fun x : U × (twistOpen p π k ι φ U 1).V ↦ (twistOpen p π k ι φ U 1).ρ x.1 x.2 := by
  have hc : Continuous fun g : GK K F ↦
      ((cyclotomicCharacter (Kbar K F) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous p K (Kbar K F))
  have hφc : Continuous fun u : U ↦
      ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) := by
    simp_rw [hφ]
    exact continuous_subtype_val.comp (hc.comp ((Standard.decompHom ι).continuous.comp
      ((OuterPullback.continuous_proj _).comp continuous_subtype_val)))
  change Continuous fun x : U × ℚ_[p] ↦
    (((φ ^ 1) (OuterPullback.proj _ (x.1 : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x.2
  simp only [pow_one, smul_eq_mul]
  exact (hφc.comp continuous_fst).mul continuous_snd

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `U` acts continuously on `ℚ_p(φ^e)`, for the cyclotomic character `φ` of `G_k`. -/
theorem continuous_twistOpen_pow
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (e : ℕ) :
    Continuous fun x : U × (twistOpen p π k ι φ U e).V ↦ (twistOpen p π k ι φ U e).ρ x.1 x.2 := by
  have hc : Continuous fun g : GK K F ↦
      ((cyclotomicCharacter (Kbar K F) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous p K (Kbar K F))
  have hφc : Continuous fun u : U ↦
      ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) := by
    simp_rw [hφ]
    exact continuous_subtype_val.comp (hc.comp ((Standard.decompHom ι).continuous.comp
      ((OuterPullback.continuous_proj _).comp continuous_subtype_val)))
  change Continuous fun x : U × ℚ_[p] ↦
    (((φ ^ e) (OuterPullback.proj _ (x.1 : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x.2
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, smul_eq_mul]
  exact ((hφc.pow e).comp continuous_fst).mul continuous_snd

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `G_L` acts continuously on `ℚ_p(φ)`, for the cyclotomic character `φ` of `G_k`. -/
theorem continuous_twistSub
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (H : Subgroup (Field.absoluteGaloisGroup k)) :
    Continuous fun x : H × (twistSub p k φ H 1).V ↦ (twistSub p k φ H 1).ρ x.1 x.2 := by
  have hc : Continuous fun g : GK K F ↦
      ((cyclotomicCharacter (Kbar K F) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous p K (Kbar K F))
  have hφc : Continuous fun h : H ↦ ((φ (h : Field.absoluteGaloisGroup k) : ℚ_[p]ˣ) : ℚ_[p]) := by
    simp_rw [hφ]
    exact continuous_subtype_val.comp (hc.comp ((Standard.decompHom ι).continuous.comp
      continuous_subtype_val))
  change Continuous fun x : H × ℚ_[p] ↦
    (((φ ^ 1) (x.1 : Field.absoluteGaloisGroup k) : ℚ_[p]ˣ) : ℚ_[p]) • x.2
  simp only [pow_one, smul_eq_mul]
  exact (hφc.comp continuous_fst).mul continuous_snd

variable (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k]

include ℓ in
/-- **`H²(U, ℚ_p(1))` is finite dimensional** (draft §5, splitglobal.tex l.337–346). Let the curve
have genus `g ≥ 2`, let `φ` be the cyclotomic character of `G_k`, and let `U` be an open subgroup
of `Π_v`, with image `G_L` in `G_k`. Then `H²(U, ℚ_p(1))` is finite dimensional.

`Δ_U = Δ ∩ U` is open in the pro-`p` surface group `Δ`, so it is a pro-`p` surface group of
genus `g_U = 1 + (g − 1)[Δ : Δ_U]` (the geometric pro-`p` fundamental group of a cover `C` of
`X_L`), with `H^b(Δ_U, ℚ_p(1))` equal to `ℚ_p(1)`, `V_p J_C` and `ℚ_p` for `b = 0, 1, 2`, and `0`
for `b ≥ 3`. In the Hochschild–Serre spectral sequence of `U → G_L` the terms
`H^a(L, H^b(Δ_U, ℚ_p(1)))` are finite dimensional (J. Neukirch, A. Schmidt, K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1 for the spectral sequence; J.-P. Serre,
*Galois Cohomology*, Ch. II, §5.2, for the finiteness of local cohomology with finite
coefficients; for `ℚ_p`-coefficients pass to the limit over `ℤ/p^n`, U. Jannsen, *Continuous
étale cohomology*, Math. Ann. 280 (1988), 207–245, §2).

The proof here avoids the spectral sequence: `U` has finite `p`-primary cohomology, so
`H²(U, ℤ_p(1))` is a finitely generated `ℤ_p`-module, and its image spans `H²(U, ℚ_p(1))`
(`finiteDimensional_continuousCohomology_twist_localOuter`). -/
theorem finiteDimensional_H2_twistOpen (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    FiniteDimensional ℚ_[p] (continuousCohomology 2 (twistOpen p π k ι φ U 1)) :=
  finiteDimensional_continuousCohomology_twist_localOuter p π k ι φ ℓ hF hg hπ hφ U hU 1 2

include ℓ in
/-- **`H²(G_L, ℚ_p(1))` is a line** (draft §5, splitglobal.tex l.333–334, "the local invariant").
Let `φ` be the cyclotomic character of `G_k` and `H` an open subgroup of `G_k`, so `H = G_L` for
a finite extension `L` of `k`. Then `H²(H, ℚ_p(1))` is one dimensional.

By Kummer theory `H²(L, μ_{p^n}) = Br(L)[p^n]`, which the local invariant identifies with
`ℤ/p^n`, compatibly in `n`, so `H²(L, ℤ_p(1)) ≅ ℤ_p` and `H²(L, ℚ_p(1)) ≅ ℚ_p` (J.-P. Serre,
*Local Fields*, Ch. XIII, §3; J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number
Fields*, 2nd ed., Ch. VII, §1 and Theorem 7.2.6; for `ℚ_p`-coefficients, U. Jannsen, *Continuous
étale cohomology*, Math. Ann. 280 (1988), 207–245, §2). The invariant of `μ_n`-classes is
`Standard.inv` and its `ℤ_p(1)`-version `Standard.cycloInv`; neither is stated for
`ℚ_p`-coefficients. -/
theorem finrank_H2_twistSub
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k))) :
    Module.finrank ℚ_[p] (continuousCohomology 2 (twistSub p k φ H 1)) = 1 := by
  have hp := (Fact.out : p.Prime).pos
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
  have : NeZero (p : k) := ⟨Nat.cast_ne_zero.2 hp.ne'⟩
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have (n : ℕ) : HasEnoughRootsOfUnity (Kbar K F) (p ^ n) := by
    have : NeZero ((p ^ n : ℕ) : Kbar K F) := ⟨by exact_mod_cast (pow_pos hp n).ne'⟩
    infer_instance
  refine finrank_H2_twist_of_isOpen p ℓ k H hH _ fun σ ↦ ?_
  have h1 : ((φ ^ 1).comp H.subtype) σ = φ σ := by simp
  rw [h1, hφ]
  exact congrArg (fun u : ℤ_[p]ˣ ↦ ((u : ℤ_[p]) : ℚ_[p]))
    (cyclotomicCharacter_eq_of_comm ι.toRingHom _ _ fun x ↦ (decompHom_spec ι σ.1 x).symm)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `H²(Δ_U, ℚ_p(1))` is a line, for `U` open in `Π_v` and genus `g ≥ 1`: `Δ_U` acts trivially on
`ℚ_p(1)`, since it maps to `1` in `G_k`, and `Δ_U` is open in `Δ`
(`finrank_H2_rat_of_isOpen`). -/
theorem finrank_H2_geomSub (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U 1))) =
        1 := by
  have htriv (d : geomSub p π k ι U) :
      (((φ ^ 1) (OuterPullback.proj _ ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) :
        ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
    change (((φ ^ 1) (OuterPullback.proj _ (OuterPullback.incl _ (d : GeomProP K F p))) :
      ℚ_[p]ˣ) : ℚ_[p]) = 1
    rw [OuterPullback.proj_incl, map_one, Units.val_one]
  let f : TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U 1) ⟶
      trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U) :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
        isIntertwining' := fun d ↦ by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          change (((φ ^ 1) (OuterPullback.proj _
            ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x = x
          rw [htriv, one_smul] }
  let g : trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U) ⟶
      TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U 1) :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
        isIntertwining' := fun d ↦ by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          change x = (((φ ^ 1) (OuterPullback.proj _
            ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x
          rw [htriv, one_smul] }
  have hgf : TauCeti.ContinuousCohomology.coeffMap g 2 ≫
      TauCeti.ContinuousCohomology.coeffMap f 2 = 𝟙 _ := by
    rw [← TauCeti.ContinuousCohomology.coeffMap_comp]
    exact TauCeti.ContinuousCohomology.coeffMap_id _ 2
  have hfg : TauCeti.ContinuousCohomology.coeffMap f 2 ≫
      TauCeti.ContinuousCohomology.coeffMap g 2 = 𝟙 _ := by
    rw [← TauCeti.ContinuousCohomology.coeffMap_comp]
    exact TauCeti.ContinuousCohomology.coeffMap_id _ 2
  let E : continuousCohomology 2 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 1)) ≃ₗ[ℚ_[p]]
        continuousCohomology 2 (trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U)) :=
    { (TauCeti.ContinuousCohomology.coeffMap f 2).hom.toLinearMap with
      invFun := TauCeti.ContinuousCohomology.coeffMap g 2
      left_inv := fun x ↦ ConcreteCategory.congr_hom hfg x
      right_inv := fun x ↦ ConcreteCategory.congr_hom hgf x }
  exact E.finrank_eq.trans (finrank_H2_rat_of_isOpen p hF hg _
    (hU.preimage (OuterPullback.continuous_incl _)))

set_option maxHeartbeats 400000 in
omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Conjugation on `H²(Δ_U, ℚ_p(φ))` through trivial coefficients**: under the identification
`ℚ_p(φ) = ℚ_p` on `Δ_U`, the action of `u` on the coefficients is multiplication by `φ(u)`. So
conjugation by `u` is trivial on `H²(Δ_U, ℚ_p(φ))` as soon as `α` with multiplication by `φ(u)`
acts trivially on `H²(Δ_U, ℚ_p)`. -/
theorem conjAction_twistOpen_eq_self_of (U : Subgroup (LocalGroup p ρ π k ι)) (u : U)
    (α : geomSub p π k ι U →ₜ* geomSub p π k ι U)
    (hα : ∀ d, inclOpen p π k ι U (α d) = u⁻¹ * inclOpen p π k ι U d * u)
    (h : ∀ z : continuousCohomology 2 (trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U)),
      (ContinuousCohomology.map α
        (((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) •
          trivialResId ℚ_[p] ℚ_[p] (α : geomSub p π k ι U →* geomSub p π k ι U)) 2).hom z = z)
    (x : continuousCohomology 2 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 1))) :
    (conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα 2).hom x = x := by
  let V := geomSub p π k ι U
  -- the comparison `ℚ_p(φ) = ℚ_p` on `Δ_U`
  have htriv (d : V) : (((φ ^ 1) (OuterPullback.proj _
      ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
    change (((φ ^ 1) (OuterPullback.proj _ (OuterPullback.incl _ (d : GeomProP K F p))) :
      ℚ_[p]ˣ) : ℚ_[p]) = 1
    rw [OuterPullback.proj_incl, map_one, Units.val_one]
  let E : TopRep.res (inclOpen p π k ι U : V →* U) (twistOpen p π k ι φ U 1) ⟶
      trivialRep ℚ_[p] ℚ_[p] V :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
        isIntertwining' := fun d ↦ by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          change (((φ ^ 1) (OuterPullback.proj _
            ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x = x
          rw [htriv, one_smul] }
  let E' : trivialRep ℚ_[p] ℚ_[p] V ⟶
      TopRep.res (inclOpen p π k ι U : V →* U) (twistOpen p π k ι φ U 1) :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
        isIntertwining' := fun d ↦ by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          change x = (((φ ^ 1) (OuterPullback.proj _
            ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x
          rw [htriv, one_smul] }
  have hEE' : TauCeti.ContinuousCohomology.coeffMap E 2 ≫
      TauCeti.ContinuousCohomology.coeffMap E' 2 = 𝟙 _ := by
    rw [← TauCeti.ContinuousCohomology.coeffMap_comp]
    exact TauCeti.ContinuousCohomology.coeffMap_id _ 2
  have hsq : (TopRep.resFunctor (α : V →* V)).map E ≫
      (((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) •
        trivialResId ℚ_[p] ℚ_[p] _) =
      conjResHom (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα ≫ E := by
    refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun x ↦ ?_))
    change ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x =
      (((φ ^ 1) (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x
    rw [pow_one]
  have hmor := TauCeti.ContinuousCohomology.map_comp_coeffMap α
    (conjResHom (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα)
    (((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) •
      trivialResId ℚ_[p] ℚ_[p] _) E E hsq 2
  have h1 := ConcreteCategory.congr_hom hmor x
  have h2 := ConcreteCategory.congr_hom hEE'
  simp only [ConcreteCategory.comp_apply] at h1 h2
  rw [h] at h1
  have h3 := congrArg (TauCeti.ContinuousCohomology.coeffMap E' 2) h1
  rw [h2, h2] at h3
  exact h3

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The geometric trace is `G_L`-invariant** (draft §5, splitglobal.tex l.333–334, "Only
bidegree `(2,2)` occurs, with geometric trace followed by the local invariant"). Let the curve
have genus `g ≥ 2`, let `φ` be the cyclotomic character of `G_k`, and let `U` be an open subgroup
of `Π_v`. Then the conjugation action of `U` (`Standard.conjAction`) on the line
`H²(Δ_U, ℚ_p(1))` (`finrank_H2_geomSub`) is trivial. Here `k` is any field extension of `K`, local
or not.

`Δ_U` is the geometric pro-`p` fundamental group of the cover `C` of the curve over `L` that `U`
defines (over `K̄`: `PartI.exists_curve_geomProP_equiv`), and the trace
`H²(Δ_U, ℤ_p(1)) = H²(C_{L̄}, ℤ_p(1)) ≅ ℤ_p` commutes with the action of `G_L`, which is trivial on
`ℤ_p`. In terms of `Δ`: an automorphism of
`Δ` induced by `y ∈ π₁(X)` acts on `H²(Δ, ℤ_p)` by `χ(y)⁻¹` (`exists_H2_equiv`), corestriction
`H²(Δ_U, ℤ_p) → H²(Δ, ℤ_p)` is an isomorphism commuting with conjugation (`bijective_sum_two`,
under Shapiro), and `u ∈ U` acts on the coefficients `ℚ_p(1)` by `φ(u) = χ(u)`. J. S. Milne,
*Étale Cohomology*, Princeton, 1980, Chapter V, Corollary 2.2 and Chapter VI, Theorem 11.1;
J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Proposition 3.7.6 and Theorem 3.9.4 (Demuškin groups). For genus `1` the statement fails: `Δ` is
commutative, so `Δ_U → U` is trivial and `α` is arbitrary, for instance trivial. This needs
further decomposition. -/
theorem conjAction_H2_geomSub_eq_self (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (u : U) (α : geomSub p π k ι U →ₜ* geomSub p π k ι U)
    (hα : ∀ d, inclOpen p π k ι U (α d) = u⁻¹ * inclOpen p π k ι U d * u)
    (x : continuousCohomology 2 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 1))) :
    (conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα 2).hom x = x := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  let V := geomSub p π k ι U
  have hV : IsOpen (V : Set (GeomProP K F p)) := hU.preimage (OuterPullback.continuous_incl _)
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  let w : LocalGroup p ρ π k ι := u
  let σ := OuterPullback.proj _ w
  obtain ⟨y, hy⟩ := surjective_pi1Res hF (Standard.decompHom ι σ)
  -- the outer class of conjugation by `w`
  have hβy : ContinuousOut.mk (OuterPullback.act _ w) = outerPi1 K F p y := by
    rw [OuterPullback.mk_act, ← hπ]
    change ρ (π (Standard.decompHom ι σ)) = ρ (π (pi1Res K F y))
    rw [hy]
  have hincl (d : GeomProP K F p) : OuterPullback.incl _
      (ContinuousMonoidHom.toContinuousMonoidHom (OuterPullback.act _ w)⁻¹ d) =
        w⁻¹ * OuterPullback.incl _ d * w := by
    have h := OuterPullback.mul_incl_mul_inv _ w⁻¹ d
    rw [inv_inv, map_inv] at h
    exact h.symm
  have hβV : ∀ d ∈ V, ContinuousMonoidHom.toContinuousMonoidHom (OuterPullback.act _ w)⁻¹ d ∈ V :=
    fun d hd ↦ by
      change OuterPullback.incl _ _ ∈ U
      rw [hincl]
      exact U.mul_mem (U.mul_mem (U.inv_mem u.2) hd) u.2
  -- `α` is the restriction of conjugation by `w`
  obtain rfl : α = restrictSubgroupHom _ V hβV := by
    refine ContinuousMonoidHom.ext fun d ↦ Subtype.ext ?_
    refine OuterPullback.incl_injective (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))
      (center_geomProP_eq_bot hF hg p) ?_
    have h := congrArg Subtype.val (hα d)
    change OuterPullback.incl _ ((α d : V) : GeomProP K F p) =
      w⁻¹ * OuterPullback.incl _ (d : GeomProP K F p) * w at h
    rw [h]
    exact (hincl d).symm
  -- the integral action
  set c : ℤ_[p] := ((cyclotomicCharacter (Kbar K F) p
    (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) with hc
  have h1 : c * (((cyclotomicCharacter (Kbar K F) p
      ((pi1Res K F y : Kbar K F ≃ₐ[K] Kbar K F) : Kbar K F ≃+* Kbar K F))⁻¹ : ℤ_[p]ˣ) :
        ℤ_[p]) = 1 := by
    rw [hc, hy, ← Units.val_mul]
    exact congrArg Units.val (mul_inv_cancel _)
  have hint (a : continuousCohomology 2 (trivialRep ℤ_[p] ℤ_[p] V)) :
      ContinuousCohomology.map (restrictSubgroupHom _ V hβV)
        (c • trivialResId ℤ_[p] ℤ_[p] _) 2 a = a := by
    rw [TauCeti.ContinuousCohomology.map_smul]
    change c • (ContinuousCohomology.map (restrictSubgroupHom _ V hβV)
      (trivialResId ℤ_[p] ℤ_[p] _) 2).hom a = a
    rw [map_restrictSubgroupHom_H2_eq_smul p hF (by omega) V hV _ y hβy hβV a, smul_smul, h1,
      one_smul]
  refine conjAction_twistOpen_eq_self_of p π k ι φ U u _ hα (fun z ↦ ?_) x
  have hcq : ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) =
      (c : ℚ_[p]) := hφ σ
  rw [hcq]
  exact map_smul_trivialResId_eq_self p _ c 2 hint z

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `Δ_U` maps to `1` in `G_k`, so `φ^e` is trivial on it. -/
theorem twistOpen_inclOpen_eq_one (U : Subgroup (LocalGroup p ρ π k ι)) (e : ℕ)
    (d : geomSub p π k ι U) :
    (((φ ^ e) (OuterPullback.proj _ ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) :
      ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
  change (((φ ^ e) (OuterPullback.proj _ (OuterPullback.incl _ (d : GeomProP K F p))) :
    ℚ_[p]ˣ) : ℚ_[p]) = 1
  rw [OuterPullback.proj_incl, map_one, Units.val_one]

/-- On `Δ_U` the representation `ℚ_p(φ^e)` is trivial: the identity of `ℚ_p` is a map
`ℚ_p(φ^e) → ℚ_p` of representations of `Δ_U`. -/
noncomputable def twistGeomTriv (U : Subgroup (LocalGroup p ρ π k ι)) (e : ℕ) :
    TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U e) ⟶
      trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
      isIntertwining' := fun d ↦ by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        change (((φ ^ e) (OuterPullback.proj _
          ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x = x
        rw [twistOpen_inclOpen_eq_one, one_smul] }

/-- The inverse `ℚ_p → ℚ_p(φ^e)` of `twistGeomTriv`, on `Δ_U`. -/
noncomputable def trivTwistGeom (U : Subgroup (LocalGroup p ρ π k ι)) (e : ℕ) :
    trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U) ⟶
      TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U e) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
      isIntertwining' := fun d ↦ by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        change x = (((φ ^ e) (OuterPullback.proj _
          ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x
        rw [twistOpen_inclOpen_eq_one, one_smul] }

/-- On `Δ_U`, the identity of `ℚ_p` as a map `ℚ_p(φ^e) → ℚ_p(φ^{e'})` of representations. -/
noncomputable def twistGeomCast (U : Subgroup (LocalGroup p ρ π k ι)) (e e' : ℕ) :
    TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U e) ⟶
      TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U e') :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
      isIntertwining' := fun d ↦ by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        change (((φ ^ e) (OuterPullback.proj _
          ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x =
          (((φ ^ e') (OuterPullback.proj _
            ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x
        rw [twistOpen_inclOpen_eq_one, twistOpen_inclOpen_eq_one] }

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem twistGeomCast_comp_twistGeomTriv (U : Subgroup (LocalGroup p ρ π k ι)) (e e' : ℕ) :
    twistGeomCast p π k ι φ U e e' ≫ twistGeomTriv p π k ι φ U e' =
      twistGeomTriv p π k ι φ U e :=
  rfl

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem twistGeomTriv_comp_trivTwistGeom (U : Subgroup (LocalGroup p ρ π k ι)) (e : ℕ) :
    twistGeomTriv p π k ι φ U e ≫ trivTwistGeom p π k ι φ U e = 𝟙 _ :=
  rfl

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem trivTwistGeom_comp_twistGeomTriv (U : Subgroup (LocalGroup p ρ π k ι)) (e : ℕ) :
    trivTwistGeom p π k ι φ U e ≫ twistGeomTriv p π k ι φ U e = 𝟙 _ :=
  rfl

/-- `H^n(Δ_U, ℚ_p(φ^e)) ≅ H^n(Δ_U, ℚ_p)`, through `twistGeomTriv`. -/
noncomputable def twistGeomTrivEquiv (U : Subgroup (LocalGroup p ρ π k ι)) (e n : ℕ) :
    continuousCohomology n
        (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U e))
      ≃ₗ[ℚ_[p]] continuousCohomology n (trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U)) :=
  { (TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U e) n).hom.toLinearMap with
    invFun := TauCeti.ContinuousCohomology.coeffMap (trivTwistGeom p π k ι φ U e) n
    left_inv := fun x ↦ by
      change (TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U e) n ≫
        TauCeti.ContinuousCohomology.coeffMap (trivTwistGeom p π k ι φ U e) n) x = x
      rw [← TauCeti.ContinuousCohomology.coeffMap_comp, twistGeomTriv_comp_trivTwistGeom,
        TauCeti.ContinuousCohomology.coeffMap_id]
      rfl
    right_inv := fun x ↦ by
      change (TauCeti.ContinuousCohomology.coeffMap (trivTwistGeom p π k ι φ U e) n ≫
        TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U e) n) x = x
      rw [← TauCeti.ContinuousCohomology.coeffMap_comp, trivTwistGeom_comp_twistGeomTriv,
        TauCeti.ContinuousCohomology.coeffMap_id]
      rfl }

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem twistGeomTrivEquiv_apply (U : Subgroup (LocalGroup p ρ π k ι)) (e n : ℕ)
    (x : continuousCohomology n
      (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U e))) :
    twistGeomTrivEquiv p π k ι φ U e n x =
      TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U e) n x :=
  rfl

set_option maxHeartbeats 400000 in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Conjugation on `H²(Δ_U, ℚ_p(φ²))` is multiplication by `φ(u)`**, after the identification
`H²(Δ_U, ℚ_p(φ²)) ≅ H²(Δ_U, ℚ_p)` (`twistGeomTriv`): `u` acts on `ℚ_p(φ²)` by `φ(u)` times its
action on `ℚ_p(φ)`, and conjugation on `H²(Δ_U, ℚ_p(φ))` is trivial
(`conjAction_H2_geomSub_eq_self`). -/
theorem coeffMap_conjAction_H2_twist_two (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (u : U) (α : geomSub p π k ι U →ₜ* geomSub p π k ι U)
    (hα : ∀ d, inclOpen p π k ι U (α d) = u⁻¹ * inclOpen p π k ι U d * u)
    (z : continuousCohomology 2 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 2))) :
    TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 2) 2
        ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 2) u α hα 2).hom z) =
      ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) •
        TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 2) 2 z := by
  set c : ℚ_[p] := ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p])
    with hcdef
  have hsq : (TopRep.resFunctor (α : geomSub p π k ι U →* geomSub p π k ι U)).map
      (twistGeomCast p π k ι φ U 2 1) ≫
        (c • conjResHom (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα) =
      conjResHom (inclOpen p π k ι U) (twistOpen p π k ι φ U 2) u α hα ≫
        twistGeomCast p π k ι φ U 2 1 := by
    refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun x ↦ ?_))
    change c • ((((φ ^ 1) (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) :
      ℚ_[p]) • x) =
        (((φ ^ 2) (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x
    simp only [hcdef, smul_eq_mul, pow_two, pow_one, Units.val_mul, MonoidHom.mul_apply]
    ring
  have hid : ContinuousCohomology.map α (conjResHom (inclOpen p π k ι U)
      (twistOpen p π k ι φ U 1) u α hα) 2 = 𝟙 _ := by
    ext y
    exact conjAction_H2_geomSub_eq_self p π k ι φ hF hg hπ hφ U hU u α hα y
  have hmor : ContinuousCohomology.map α (conjResHom (inclOpen p π k ι U)
      (twistOpen p π k ι φ U 2) u α hα) 2 ≫
        TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 2) 2 =
      c • TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 2) 2 := by
    rw [← twistGeomCast_comp_twistGeomTriv p π k ι φ U 2 1,
      TauCeti.ContinuousCohomology.coeffMap_comp,
      TauCeti.ContinuousCohomology.map_comp_coeffMap_assoc α _ _ _ _ hsq,
      TauCeti.ContinuousCohomology.map_smul, hid, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul]
  exact ConcreteCategory.congr_hom hmor z

/-- **The cup product** `H¹(Δ_U, ℚ_p(φ)) × H¹(Δ_U, ℚ_p(φ)) → H²(Δ_U, ℚ_p(φ²))`, for the product
`ℚ_p(φ) × ℚ_p(φ) → ℚ_p(φ²)` (`twistOpenPairing`). -/
noncomputable def twistCupGeom (U : Subgroup (LocalGroup p ρ π k ι)) :
    continuousCohomology 1 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
        (twistOpen p π k ι φ U 1)) →ₗ[ℚ_[p]] continuousCohomology 1
          (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
            (twistOpen p π k ι φ U 1)) →ₗ[ℚ_[p]] continuousCohomology (1 + 1)
              (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
                (twistOpen p π k ι φ U 2)) :=
  ((twistOpenPairing p π k ι φ U).res (inclOpen p π k ι U : geomSub p π k ι U →* U)).cup 1 1

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- On `Δ_U`, the cup product `twistCupGeom` is the cup product of `H¹(Δ_U, ℚ_p)`. -/
theorem coeffMap_twistCupGeom (U : Subgroup (LocalGroup p ρ π k ι))
    (x y : continuousCohomology 1 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 1))) :
    TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 2) (1 + 1)
        (twistCupGeom p π k ι φ U x y) =
      (trivialMulPairing p (geomSub p π k ι U)).cup 1 1
        (TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 1) 1 x)
        (TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 1) 1 y) :=
  TauCeti.TopPairing.cup_coeffMap _ (trivialMulPairing p (geomSub p π k ι U))
    (twistGeomTriv p π k ι φ U 1) (twistGeomTriv p π k ι φ U 1) (twistGeomTriv p π k ι φ U 2)
    (fun _ _ ↦ rfl) 1 1 x y

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The cup product `twistCupGeom` commutes with conjugation (`TopPairing.cup_map`). -/
theorem twistCupGeom_conjAction (U : Subgroup (LocalGroup p ρ π k ι)) (u : U)
    (α : geomSub p π k ι U →ₜ* geomSub p π k ι U)
    (hα : ∀ d, inclOpen p π k ι U (α d) = u⁻¹ * inclOpen p π k ι U d * u)
    (x y : continuousCohomology 1 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 1))) :
    twistCupGeom p π k ι φ U
        ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα 1).hom x)
        ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα 1).hom y) =
      (conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 2) u α hα (1 + 1)).hom
        (twistCupGeom p π k ι φ U x y) :=
  (TauCeti.TopPairing.cup_map
    ((twistOpenPairing p π k ι φ U).res (inclOpen p π k ι U : geomSub p π k ι U →* U))
    ((twistOpenPairing p π k ι φ U).res (inclOpen p π k ι U : geomSub p π k ι U →* U)) α
    (conjResHom (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα)
    (conjResHom (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα)
    (conjResHom (inclOpen p π k ι U) (twistOpen p π k ι φ U 2) u α hα)
    (fun a b ↦ ((twistOpenPairing p π k ι φ U).equivariant u a b).symm) 1 1 x y).symm

omit [NumberField K] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The cup product on `H¹(Δ_U, ℚ_p(φ))` is nondegenerate**, followed by any isomorphism
`H²(Δ_U, ℚ_p(φ²)) ≅ ℚ_p`: rational Poincaré duality for `Δ_U` (`exists_cup_ne_zero_of_isOpen`),
through `H^b(Δ_U, ℚ_p(φ^e)) ≅ H^b(Δ_U, ℚ_p)` (`twistGeomTrivEquiv`). -/
theorem exists_twistCupGeom_ne_zero (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (x : continuousCohomology 1 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 1))) (hx : x ≠ 0) :
    ∃ y, TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 2) (1 + 1)
        (twistCupGeom p π k ι φ U x y) ≠ 0 := by
  have hV : IsOpen (geomSub p π k ι U : Set (GeomProP K F p)) :=
    hU.preimage (OuterPullback.continuous_incl _)
  obtain ⟨y, hy⟩ := exists_cup_ne_zero_of_isOpen p hF hg _ hV _
    ((LinearEquiv.map_ne_zero_iff (twistGeomTrivEquiv p π k ι φ U 1 1)).mpr hx)
  refine ⟨(twistGeomTrivEquiv p π k ι φ U 1 1).symm y, fun h ↦ hy ?_⟩
  have hy' : TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 1) 1
      ((twistGeomTrivEquiv p π k ι φ U 1 1).symm y) = y :=
    (twistGeomTrivEquiv p π k ι φ U 1 1).apply_symm_apply y
  refine ((congrArg ((trivialMulPairing p (geomSub p π k ι U)).cup 1 1
    (twistGeomTrivEquiv p π k ι φ U 1 1 x)) hy'.symm).trans ?_).trans h
  exact (coeffMap_twistCupGeom p π k ι φ U x _).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `H²(Δ_U, ℚ_p) ≅ ℚ_p` (`finrank_H2_rat_of_isOpen`). -/
theorem nonempty_linearEquiv_H2_geomSub (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    Nonempty (continuousCohomology 2 (trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U)) ≃ₗ[ℚ_[p]]
      ℚ_[p]) := by
  have h1 := finrank_H2_rat_of_isOpen p hF hg (geomSub p π k ι U)
    (hU.preimage (OuterPullback.continuous_incl _))
  have := Module.finite_of_finrank_eq_succ h1
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [h1, Module.finrank_self])⟩

include ℓ in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Only bidegree `(2, 2)` occurs** (draft §5, splitglobal.tex l.331–334, "Only bidegree
`(2,2)` occurs, with geometric trace followed by the local invariant"). Let the curve have genus
`g ≥ 2`, let `φ` be the cyclotomic character of `G_k`, and let `U` be an open subgroup of
`Π_v`, with image `H_U = G_L` in `G_k` and geometric part `Δ_U = Δ ∩ U`. Then
`H⁴(U, ℚ_p(2)) ≅ H²(G_L, ℚ_p(1))`.

In the Hochschild–Serre spectral sequence `E₂^{ab} = H^a(L, H^b(Δ_U, ℚ_p(2))) ⇒ H^{a+b}(U, ℚ_p(2))`
of `1 → Δ_U → U → G_L → 1` the terms vanish for `a > 2` (`cd_p G_L = 2`) and for `b > 2`
(`Δ_U`, open in `Δ`, is a pro-`p` surface group, so `cd_p Δ_U = 2`). In total degree four only
`E₂^{2,2}` remains, and no differential meets it, so `H⁴(U, ℚ_p(2)) = H²(L, H²(Δ_U, ℚ_p(2)))`.
The trace `H²(Δ_U, ℚ_p(1)) ≅ ℚ_p` is `G_L`-equivariant (`Δ_U` is the geometric pro-`p`
fundamental group of a curve over `L`), and `Δ_U` acts trivially on `ℚ_p(1)`, so
`H²(Δ_U, ℚ_p(2)) ≅ ℚ_p(1)` as `G_L`-modules. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., Theorem 2.4.1 (the spectral sequence) and Ch. III, §7 and §9 (pro-`p`
surface groups are Demushkin groups, the pro-`p` Poincaré groups of dimension 2); J.-P. Serre,
*Galois Cohomology*, Ch. II, §5.2–5.3 (`cd_p G_L = 2`); for `ℚ_p`-coefficients, U. Jannsen,
*Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §2 and §3.
Proof: the corner of Hochschild–Serre is
`Standard.nonempty_linearEquiv_continuousCohomology_two_add_two`; the identification
`H²(Δ_U, ℚ_p(2)) ≅ ℚ_p(1)` is `twistGeomTrivEquiv` and `nonempty_linearEquiv_H2_geomSub`, and it is
`G_L`-equivariant by `coeffMap_conjAction_H2_twist_two`. -/
theorem nonempty_linearEquiv_H4_twistOpen (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    Nonempty (continuousCohomology (2 + 2) (twistOpen p π k ι φ U 2) ≃ₗ[ℚ_[p]]
      continuousCohomology 2 (twistSub p k φ (imageSub p π k ι U) 1)) := by
  -- `Π_v`, `U`, `G_L = H_U` and `Δ_U` are profinite
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have := OuterPullback.compactSpace _ hD (continuous_localOuter p π k ι hF hπ)
  have := OuterPullback.t2Space (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have := OuterPullback.totallyDisconnectedSpace
    (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hH := isOpen_imageSub p π k ι U hU
  have : CompactSpace (imageSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((imageSub p π k ι U).isClosed_of_isOpen hH).isCompact
  have hV : IsOpen (geomSub p π k ι U : Set (GeomProP K F p)) :=
    hU.preimage (OuterPullback.continuous_incl _)
  have : CompactSpace (geomSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((geomSub p π k ι U).isClosed_of_isOpen hV).isCompact
  have : FiniteDimensional ℚ_[p] (twistOpen p π k ι φ U 2).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] ℚ_[p])
  have : T2Space (twistOpen p π k ι φ U 2).V := inferInstanceAs (T2Space ℚ_[p])
  have : FiniteDimensional ℚ_[p] (twistSub p k φ (imageSub p π k ι U) 1).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] ℚ_[p])
  have : T2Space (twistSub p k φ (imageSub p π k ι U) 1).V := inferInstanceAs (T2Space ℚ_[p])
  -- the actions are continuous
  have hφc : Continuous fun σ : Field.absoluteGaloisGroup k ↦ ((φ σ : ℚ_[p]ˣ) : ℚ_[p]) := by
    simp_rw [hφ]
    exact continuous_subtype_val.comp ((Units.continuous_val.comp
      (cyclotomicCharacter.continuous p K (Kbar K F))).comp (Standard.decompHom ι).continuous)
  have hφU := hφc.comp ((OuterPullback.continuous_proj _).comp
    (continuous_subtype_val (p := (· ∈ U))))
  have hC : Continuous fun x : U × (twistOpen p π k ι φ U 2).V ↦
      (twistOpen p π k ι φ U 2).ρ x.1 x.2 := by
    change Continuous fun x : U × ℚ_[p] ↦
      (((φ ^ 2) (OuterPullback.proj _ (x.1 : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x.2
    simp only [pow_two, MonoidHom.mul_apply, Units.val_mul, smul_eq_mul]
    exact (((hφU.comp continuous_fst).mul (hφU.comp continuous_fst))).mul continuous_snd
  have hB : Continuous fun x : imageSub p π k ι U × (twistSub p k φ (imageSub p π k ι U) 1).V ↦
      (twistSub p k φ (imageSub p π k ι U) 1).ρ x.1 x.2 := by
    change Continuous fun x : imageSub p π k ι U × ℚ_[p] ↦
      (((φ ^ 1) (x.1 : Field.absoluteGaloisGroup k)) : ℚ_[p]) • x.2
    simp only [pow_one, smul_eq_mul]
    exact ((hφc.comp continuous_subtype_val).comp continuous_fst).mul continuous_snd
  -- the trace `H²(Δ_U, ℚ_p(2)) ≅ H²(Δ_U, ℚ_p) ≅ ℚ_p`, on which `u` acts by `φ(u)`
  obtain ⟨E⟩ := nonempty_linearEquiv_H2_geomSub p π k ι hF (by omega) U hU
  let e : continuousCohomology 2 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 2)) ≃ₗ[ℚ_[p]] (twistSub p k φ (imageSub p π k ι U) 1).V :=
    (twistGeomTrivEquiv p π k ι φ U 2 2).trans E
  refine Standard.nonempty_linearEquiv_continuousCohomology_two_add_two (projOpen p π k ι U)
    (surjective_projOpen p π k ι U) (inclOpen p π k ι U) (injective_inclOpen p π k ι hF hg U)
    (range_inclOpen_eq_ker_projOpen p π k ι U) p
    (fun A _ _ _ _ _ _ _ _ b ↦ finite_continuousCohomology_geomProP_of_isOpen hF (by omega) p _
      hV A b)
    (fun C _ _ _ _ _ _ _ _ a ↦ finite_continuousCohomology_absoluteGaloisGroup_of_isOpen ℓ k _ hH
      C a)
    (cohomologicalDimensionLE_absoluteGaloisGroup_of_isClosed ℓ k p _
      ((imageSub p π k ι U).isClosed_of_isOpen hH))
    (cohomologicalDimensionLE_of_isClosed_geomProP p hF (by omega) _
      ((geomSub p π k ι U).isClosed_of_isOpen hV))
    (twistOpen p π k ι φ U 2) hC (twistSub p k φ (imageSub p π k ι U) 1) hB e
    fun u α hα x ↦ ?_
  have hρB (v : (twistSub p k φ (imageSub p π k ι U) 1).V) :
      (twistSub p k φ (imageSub p π k ι U) 1).ρ (projOpen p π k ι U u) v =
        ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • v := by
    change (((φ ^ 1) (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • v = _
    rw [pow_one]
  rw [hρB]
  simp only [e, LinearEquiv.trans_apply, twistGeomTrivEquiv_apply]
  rw [coeffMap_conjAction_H2_twist_two p π k ι φ hF hg hπ hφ U hU u α hα x, map_smul]

include ℓ in
/-- **`H⁴(U, ℚ_p(2))` is a line** (draft §5, splitglobal.tex l.331–334, "Only bidegree `(2,2)`
occurs, with geometric trace followed by the local invariant"). In the setting of
`finiteDimensional_H2_twistOpen`, `H⁴(U, ℚ_p(2))` is one dimensional: it is
`H²(G_L, ℚ_p(1))` (`nonempty_linearEquiv_H4_twistOpen`), a line by the local invariant
(`finrank_H2_twistSub`). -/
theorem finrank_H4_twistOpen (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    Module.finrank ℚ_[p] (continuousCohomology (2 + 2) (twistOpen p π k ι φ U 2)) = 1 := by
  have := compactSpace_outerPullback_localOuter p π k ι hF hπ
  obtain ⟨e⟩ := nonempty_linearEquiv_H4_twistOpen p π k ι φ ℓ hF hg hπ hφ U hU
  exact e.finrank_eq.trans (finrank_H2_twistSub p k ι φ ℓ hφ _ (isOpen_imageSub p π k ι U hU))

omit [CharZero F] in
/-- For `φ` the cyclotomic character of `G_k` through `ι` (`hφ`), `φ(σ)` is the `p`-adic
cyclotomic character of `G_k` at `σ` (`cyclotomicCharacter_eq_of_comm`). -/
theorem coe_phi_eq_cyclotomicCharacter
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (σ : Field.absoluteGaloisGroup k) :
    ((φ σ : ℚ_[p]ˣ) : ℚ_[p]) = (((cyclotomicCharacter (AlgebraicClosure k) p
      (AlgEquiv.toRingEquiv σ) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
  have hp := (Fact.out : p.Prime).pos
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have (n : ℕ) : HasEnoughRootsOfUnity (Kbar K F) (p ^ n) := by
    have : NeZero ((p ^ n : ℕ) : Kbar K F) := ⟨by exact_mod_cast (pow_pos hp n).ne'⟩
    infer_instance
  have (n : ℕ) : HasEnoughRootsOfUnity (AlgebraicClosure k) (p ^ n) := by
    have : NeZero ((p ^ n : ℕ) : AlgebraicClosure k) := ⟨by exact_mod_cast (pow_pos hp n).ne'⟩
    infer_instance
  rw [hφ]
  exact congrArg (fun u : ℤ_[p]ˣ ↦ ((u : ℤ_[p]) : ℚ_[p]))
    (cyclotomicCharacter_eq_of_comm ι.toRingHom _ _ fun x ↦ (decompHom_spec ι σ x).symm)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **`H¹(Δ_U, ℚ_p(1))` is a self-dual representation of `G_L`** (draft §5, splitglobal.tex
l.340–342, "The middle piece is `H¹(L_{j,w}, V_p J_n)` with its local Tate pairing. The canonical
polarization identifies the dual."). Let the curve have genus `g ≥ 2`, let `φ` be the cyclotomic
character of `G_k`, and let `U` be an open subgroup of `Π_v`, with image `H_U = G_L` in `G_k`.
Then `H¹(Δ_U, ℚ_p(1))`, with the conjugation action of `U` (`Standard.conjAction`), is a finite
dimensional continuous representation `W` of `G_L`. It carries a nondegenerate bilinear form `B`
with `B (h v) (h w) = χ(h) B v w`, for the `p`-adic cyclotomic character `χ` of `G_k`. Here `k` is
any field extension of `K`, local or not.

`Δ_U` is the geometric pro-`p` fundamental group of the cover `C` of the curve over `L` that `U`
defines, of genus `≥ 2` (over `K̄`: `PartI.exists_curve_geomProP_equiv`), and the outer action of
`U` on `Δ_U` factors through `U ⧸ Δ_U = G_L`; inner automorphisms act trivially on cohomology. So
`Δ_U^{ab} ≅ T_p J` for the Jacobian `J` of `C` (as in
`Standard.exists_geometricAbelianization_tateModule`), and
`H¹(Δ_U, ℚ_p(1)) = Hom(T_p J, ℚ_p(1)) ≅ V_p J` by the Weil pairing, on which `G_L` acts
continuously. The form is the Weil pairing of `V_p J` for the canonical polarization; in terms of
`Δ_U` it is the cup product `H¹ × H¹ → H²(Δ_U, ℚ_p(2))` followed by the trace
`H²(Δ_U, ℚ_p(2)) ≅ ℚ_p(1)`, perfect by Poincaré duality for the Demushkin group `Δ_U`.
J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984), Springer, 1986,
Chapter VII, Proposition 9.1; J. S. Milne, *Abelian Varieties* (v2.00, 2008), Theorem 12.1 and §13
(Weil pairings); J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Proposition 3.7.6 and Theorem 3.9.4 (Demuškin groups). This needs further
decomposition. -/
theorem exists_H1_geomSub_selfDual (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    ∃ (W : TopRep.{0} ℚ_[p] (imageSub p π k ι U)) (_ : FiniteDimensional ℚ_[p] W.V)
      (_ : T2Space W.V)
      (e : continuousCohomology 1 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
        (twistOpen p π k ι φ U 1)) ≃ₗ[ℚ_[p]] W.V) (B : W.V →ₗ[ℚ_[p]] W.V →ₗ[ℚ_[p]] ℚ_[p]),
      (Continuous fun x : imageSub p π k ι U × W.V ↦ W.ρ x.1 x.2) ∧
      (∀ (u : U) (α : geomSub p π k ι U →ₜ* geomSub p π k ι U)
        (hα : ∀ d, inclOpen p π k ι U (α d) = u⁻¹ * inclOpen p π k ι U d * u)
        (x : continuousCohomology 1 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
          (twistOpen p π k ι φ U 1))),
        e ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα 1).hom x) =
          W.ρ (projOpen p π k ι U u) (e x)) ∧
      Function.Injective B ∧
      ∀ (h : imageSub p π k ι U) (v w : W.V), B (W.ρ h v) (W.ρ h w) =
        (((cyclotomicCharacter (AlgebraicClosure k) p
          (AlgEquiv.toRingEquiv (h : Field.absoluteGaloisGroup k)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
            B v w := by
  -- `Π_v`, `U` and `Δ_U` are compact, `Π_v` and `G_k` are Hausdorff
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have := compactSpace_outerPullback_localOuter p π k ι hF hπ
  have := OuterPullback.t2Space (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hV : IsOpen (geomSub p π k ι U : Set (GeomProP K F p)) :=
    hU.preimage (OuterPullback.continuous_incl _)
  have : CompactSpace (geomSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((geomSub p π k ι U).isClosed_of_isOpen hV).isCompact
  have hj : Topology.IsEmbedding (inclOpen p π k ι U) :=
    ((inclOpen p π k ι U).continuous.isClosedEmbedding
      (injective_inclOpen p π k ι hF hg U)).isEmbedding
  have hjq := range_inclOpen_eq_ker_projOpen p π k ι U
  -- `H¹(Δ_U, ℚ_p(φ))` is a continuous representation `W` of `G_L`
  -- (`Standard.exists_topRep_H1_of_trivial`): `Δ_U` acts trivially on `ℚ_p(φ)`
  obtain ⟨W, hWf, hWt, e, hWc, he⟩ := Standard.exists_topRep_H1_of_trivial
    (inclOpen p π k ι U) hj (projOpen p π k ι U : U →* imageSub p π k ι U)
    (projOpen p π k ι U).continuous (surjective_projOpen p π k ι U) hjq
    (hD.of_openSubgroup ⟨geomSub p π k ι U, hV⟩) (twistOpen p π k ι φ U 1)
    (continuous_twistOpen p π k ι φ hφ U) fun d x ↦ by
      change (((φ ^ 1) (OuterPullback.proj _ ((inclOpen p π k ι U d : U) :
        LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x = x
      rw [twistOpen_inclOpen_eq_one, one_smul]
  -- the form: cup product, then `H²(Δ_U, ℚ_p(φ²)) ≅ H²(Δ_U, ℚ_p) ≅ ℚ_p`
  have L : continuousCohomology 2 (trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U)) ≃ₗ[ℚ_[p]] ℚ_[p] :=
    (nonempty_linearEquiv_H2_geomSub p π k ι hF (by omega) U hU).some
  refine ⟨W, hWf, hWt, e, ((twistCupGeom p π k ι φ U).compl₁₂ e.symm.toLinearMap
    e.symm.toLinearMap).compr₂ (L.toLinearMap ∘ₗ (twistGeomTrivEquiv p π k ι φ U 2 2).toLinearMap),
    hWc, he, ?_, ?_⟩
  · -- nondegenerate, by rational Poincaré duality for `Δ_U`
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    by_contra hne
    obtain ⟨y, hy⟩ := exists_twistCupGeom_ne_zero p π k ι φ hF (by omega) U hU (e.symm v)
      ((LinearEquiv.map_ne_zero_iff e.symm).mpr hne)
    have h2 : L (twistGeomTrivEquiv p π k ι φ U 2 2
        (twistCupGeom p π k ι φ U (e.symm v) y)) = 0 :=
      (congrArg (fun z ↦ L (twistGeomTrivEquiv p π k ι φ U 2 2
        (twistCupGeom p π k ι φ U (e.symm v) z))) (e.symm_apply_apply y)).symm.trans
        (LinearMap.congr_fun hv (e y))
    exact hy ((LinearEquiv.map_eq_zero_iff L).mp h2)
  · -- `B (h v) (h w) = χ(h) B v w`: the cup product commutes with conjugation, which is
    -- multiplication by `φ(u) = χ(h)` on `H²(Δ_U, ℚ_p(φ²))`
    refine (surjective_projOpen p π k ι U).forall.mpr fun u v w ↦ ?_
    have hα := Standard.conjKer_spec hj hjq u
    have hρ (v : W.V) : e.symm (W.ρ (projOpen p π k ι U u) v) =
        (conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u
          (Standard.conjKer hj hjq u) hα 1).hom (e.symm v) :=
      e.symm_apply_eq.mpr ((he u _ hα (e.symm v)).trans
        (congrArg (fun z ↦ W.ρ (projOpen p π k ι U u) z) (e.apply_symm_apply v))).symm
    have hc : ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) =
        (((cyclotomicCharacter (AlgebraicClosure k) p (AlgEquiv.toRingEquiv
          ((projOpen p π k ι U u : imageSub p π k ι U) : Field.absoluteGaloisGroup k)) :
            ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) :=
      coe_phi_eq_cyclotomicCharacter p k ι φ hφ _
    have h3 : twistGeomTrivEquiv p π k ι φ U 2 2
        ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 2) u
          (Standard.conjKer hj hjq u) hα (1 + 1)).hom
            (twistCupGeom p π k ι φ U (e.symm v) (e.symm w))) =
      ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) •
        twistGeomTrivEquiv p π k ι φ U 2 2 (twistCupGeom p π k ι φ U (e.symm v) (e.symm w)) :=
      coeffMap_conjAction_H2_twist_two p π k ι φ hF hg hπ hφ U hU u (Standard.conjKer hj hjq u) hα
        (twistCupGeom p π k ι φ U (e.symm v) (e.symm w))
    exact (congrArg₂ (fun a b ↦ L (twistGeomTrivEquiv p π k ι φ U 2 2
      (twistCupGeom p π k ι φ U a b))) (hρ v) (hρ w)).trans
      ((congrArg (fun z ↦ L (twistGeomTrivEquiv p π k ι φ U 2 2 z))
        (twistCupGeom_conjAction p π k ι φ U u _ hα (e.symm v) (e.symm w))).trans
      ((congrArg L h3).trans ((map_smul L _ _).trans (congrArg (· * _) hc))))

include ℓ in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **`H⁰(L, V_p J) = 0`** (draft §5, splitglobal.tex l.342–343, "`H⁰(L_{j,w}, V_p J_n) = 0` by
finiteness of local torsion"). In the setting of `exists_H1_geomSub_selfDual`, with `k` a finite
extension of `ℚ_ℓ` (possibly `ℓ = p`), no nonzero class of `H¹(Δ_U, ℚ_p(1))` is fixed by the
conjugation action of `U` (`Standard.conjAction`).

As a representation of `G_L`, `H¹(Δ_U, ℚ_p(1)) ≅ V_p J` for the Jacobian `J` of the curve over `L`
with geometric pro-`p` fundamental group `Δ_U` (`exists_H1_geomSub_selfDual`), and
`(V_p J)^{G_L} = (T_p J)^{G_L} ⊗ ℚ_p` vanishes because `J(L)[p^∞]` is finite: `J(L)` is a compact
`ℓ`-adic Lie group with an open subgroup isomorphic to `O_L^{dim J}`, which is torsion free
(A. Mattuck, *Abelian varieties over `p`-adic ground fields*, Ann. of Math. 62 (1955), 92–119).
The project has this for Tate modules of abelian varieties: `Standard.subsingleton_tateRep_H0`
(`Standard/TateDuality.lean`) and `Standard.exists_nsmul_eq_zero_local_torsion`
(`Standard/FiniteTateDuality.lean`). Once the representation of `exists_H1_geomSub_selfDual` is
identified with `V_p J` as a representation of `G_L`, this follows from them and
`Standard/CohomologyRationalization.lean`. This needs further decomposition. -/
theorem eq_zero_of_forall_conjAction_H1_geomSub (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (x : continuousCohomology 1 (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 1)))
    (hx : ∀ (u : U) (α : geomSub p π k ι U →ₜ* geomSub p π k ι U)
      (hα : ∀ d, inclOpen p π k ι U (α d) = u⁻¹ * inclOpen p π k ι U d * u),
      (conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u α hα 1).hom x = x) :
    x = 0 := by
  -- The `ℓ`-adic input first: the `unusedSectionVars` linter, which looks for
  -- `[FiniteDimensional ℚ_[ℓ] k]` in this proof, then finds it at once.
  have htors := eq_zero_of_tateModule_fixed_of_isOpen ℓ (k := k)
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have := compactSpace_outerPullback_localOuter p π k ι hF hπ
  have := OuterPullback.t2Space (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have hV : IsOpen (geomSub p π k ι U : Set (GeomProP K F p)) :=
    hU.preimage (OuterPullback.continuous_incl _)
  have : CompactSpace (geomSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((geomSub p π k ι U).isClosed_of_isOpen hV).isCompact
  have hj : Topology.IsEmbedding (inclOpen p π k ι U) :=
    ((inclOpen p π k ι U).continuous.isClosedEmbedding
      (injective_inclOpen p π k ι hF hg U)).isEmbedding
  have hjq := range_inclOpen_eq_ker_projOpen p π k ι U
  -- `H¹(Δ_U, ℚ_p(1))` is self-dual, and dual to `T_p J` for the Jacobian `J` of the cover
  obtain ⟨W, -, -, e, B, -, he, hB, hBχ⟩ :=
    exists_H1_geomSub_selfDual p π k ι φ hF hg hπ hφ U hU
  obtain ⟨L, hL, J, P, hspan, hsep, hP⟩ :=
    exists_tatePairing_H1_geomSub p π k ι φ hF hg hπ U hU (inclOpen p π k ι U) fun _ ↦ rfl
  by_contra hx0
  -- the linear form `μ = B(x, ·)` is nonzero and `U` multiplies it by the cyclotomic character
  obtain ⟨w, hw⟩ : ∃ w, B (e x) w ≠ 0 := by
    by_contra! h
    have h0 : B (e x) = B 0 := by rw [map_zero]; exact LinearMap.ext h
    exact hx0 (e.map_eq_zero_iff.mp (hB h0))
  let μ := (B (e x)).comp e.toLinearMap
  have hμ0 : μ (e.symm w) ≠ 0 := by simpa [μ] using hw
  have hμ (u : U) (y) : B (e x) (e ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u
      (Standard.conjKer hj hjq u) (Standard.conjKer_spec hj hjq u) 1).hom y)) =
      ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) *
        B (e x) (e y) := by
    have hα := Standard.conjKer_spec hj hjq u
    have hxe : W.ρ (projOpen p π k ι U u) (e x) = e x :=
      (he u _ hα x).symm.trans (congrArg e (hx u _ hα))
    exact (congrArg₂ (fun a b ↦ B a b) hxe.symm (he u _ hα y)).trans
      ((hBχ (projOpen p π k ι U u) (e x) (e y)).trans (congrArg (· * B (e x) (e y))
        (coe_phi_eq_cyclotomicCharacter p k ι φ hφ (OuterPullback.proj _
          (u : LocalGroup p ρ π k ι))).symm))
  have hsurj (u : U) (z) : ∃ y, (conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u
      (Standard.conjKer hj hjq u) (Standard.conjKer_spec hj hjq u) 1).hom y = z := by
    have hinv (v : W.V) : W.ρ (projOpen p π k ι U u) (W.ρ (projOpen p π k ι U u)⁻¹ v) = v := by
      change (W.ρ (projOpen p π k ι U u) * W.ρ (projOpen p π k ι U u)⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    exact ⟨e.symm (W.ρ (projOpen p π k ι U u)⁻¹ (e z)), e.injective
      ((he u _ (Standard.conjKer_spec hj hjq u) _).trans
        ((congrArg (W.ρ (projOpen p π k ι U u)) (e.apply_symm_apply _)).trans (hinv _)))⟩
  obtain ⟨c, t, hct⟩ := hspan μ
  have hc0 : c ≠ 0 := fun hc ↦ hμ0 ((hct _).trans (by rw [hc, zero_mul]))
  -- so `t` is fixed by `G_L`, hence zero by finiteness of local torsion
  have hfix (u : U) : TateModule.map (J.map (IntermediateField.fixingSubgroupEquiv L
      ⟨OuterPullback.proj _ (u : LocalGroup p ρ π k ι),
        hL (Subgroup.mem_map_of_mem _ u.2)⟩).toAlgHom) t = t :=
    apply_eq_self_of_pairing (fun u y ↦ (conjAction (inclOpen p π k ι U)
      (twistOpen p π k ι φ U 1) u (Standard.conjKer hj hjq u) (Standard.conjKer_spec hj hjq u)
        1).hom y) hsurj
      (fun u ↦ ((φ (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]))
      (fun u ↦ TateModule.map (J.map (IntermediateField.fixingSubgroupEquiv L
        ⟨OuterPullback.proj _ (u : LocalGroup p ρ π k ι),
          hL (Subgroup.mem_map_of_mem _ u.2)⟩).toAlgHom))
      (fun y ↦ P y) (fun u ↦ hP u _ (Standard.conjKer_spec hj hjq u) _ fun _ ↦ rfl) hsep
      (fun y ↦ B (e x) (e y)) hμ c hc0 t hct u
  have ht0 : t = 0 := htors L J (imageSub p π k ι U)
    (isOpen_imageSub p π k ι U hU) hL t fun g hg ↦ by
      obtain ⟨v, hv, rfl⟩ := hg
      exact hfix ⟨v, hv⟩
  exact hμ0 ((hct _).trans (by rw [ht0, map_zero, mul_zero]))

include ℓ in
omit [IsTopologicalGroup G] in
/-- `exists_resGeomTwist_ne_zero`, without the section variable `[IsTopologicalGroup G]`, which
it does not use: the `unusedSectionVars` linter would otherwise search this long proof for it in
vain, which is slow. -/
private theorem exists_resGeomTwist_ne_zero_aux (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    ∃ y, resGeomTwist p π k ι φ U y ≠ 0 := by
  -- The `ℓ`-adic input first: the `unusedSectionVars` linter, which looks for
  -- `[FiniteDimensional ℚ_[ℓ] k]` in this proof, then finds it at once.
  have hH1 := eq_zero_of_forall_conjAction_H1_geomSub p π k ι φ ℓ hF hg hπ hφ U hU
  -- `Π_v`, `U`, `G_L = H_U` and `Δ_U` are profinite; `Π_v` is compact without `hρ`
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have := OuterPullback.compactSpace _ hD (continuous_localOuter p π k ι hF hπ)
  have := OuterPullback.t2Space (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have := OuterPullback.totallyDisconnectedSpace
    (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hH := isOpen_imageSub p π k ι U hU
  have : CompactSpace (imageSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((imageSub p π k ι U).isClosed_of_isOpen hH).isCompact
  have hV : IsOpen (geomSub p π k ι U : Set (GeomProP K F p)) :=
    hU.preimage (OuterPullback.continuous_incl _)
  have : CompactSpace (geomSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((geomSub p π k ι U).isClosed_of_isOpen hV).isCompact
  -- a nonzero class of the line `H²(Δ_U, ℚ_p(1))`, fixed by `G_L`
  have := Module.nontrivial_of_finrank_eq_succ
    (finrank_H2_geomSub p π k ι φ hF (by omega) U hU)
  obtain ⟨x, hx⟩ := exists_ne (0 : continuousCohomology 2
    (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U 1)))
  -- `E₂^{2,1} = H²(G_L, H¹(Δ_U, ℚ_p(1))) = H²(L, V_p J) = 0`
  obtain ⟨W, _, _, e, B, hWc, he, hB, hBχ⟩ :=
    exists_H1_geomSub_selfDual p π k ι φ hF hg hπ hφ U hU
  have hW0 (w : W.V) (hw : ∀ h, W.ρ h w = w) : w = 0 := by
    have h0 := hH1 (e.symm w)
      fun u α hα ↦ e.injective (by rw [he, LinearEquiv.apply_symm_apply, hw])
    simpa using congrArg e h0
  -- `H⁰(L, W^*(1)) = 0`: the form `B` identifies `W^*(1)` with `W`, and `W^{G_L} = 0`
  have h0 (f : W.V →ₗ[ℚ_[p]] ℚ_[p]) (hf : ∀ (h : imageSub p π k ι U) (v : W.V), f (W.ρ h v) =
      (((cyclotomicCharacter (AlgebraicClosure k) p
        (AlgEquiv.toRingEquiv (h : Field.absoluteGaloisGroup k)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
          f v) : f = 0 := by
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hB f
    have hw : w = 0 := hW0 w fun h ↦ hB <| LinearMap.ext fun v ↦ by
      have hv : W.ρ h (W.ρ h⁻¹ v) = v := by
        have h1 : W.ρ h * W.ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        exact congrArg (fun T : W.V →L[ℚ_[p]] W.V ↦ T v) h1
      have h1 := hBχ h w (W.ρ h⁻¹ v)
      have h2 := hf h (W.ρ h⁻¹ v)
      rw [hv] at h1 h2
      rw [h1, h2]
    rw [hw, map_zero]
  have hW := Standard.subsingleton_continuousCohomology_two_of_hom_cyclotomic_eq_zero ℓ k p _ hH W
    hWc h0
  -- restriction is onto `H²(Δ_U, ℚ_p(1))^{G_L}`
  obtain ⟨y, hy⟩ := Standard.exists_restriction_eq_of_forall_conjAction_eq (projOpen p π k ι U)
    (surjective_projOpen p π k ι U) (inclOpen p π k ι U) (injective_inclOpen p π k ι hF hg U)
    (range_inclOpen_eq_ker_projOpen p π k ι U) p
    (fun A _ _ _ _ _ _ _ _ b ↦ finite_continuousCohomology_geomProP_of_isOpen hF (by omega) p _
      hV A b)
    (fun C _ _ _ _ _ _ _ _ a ↦ finite_continuousCohomology_absoluteGaloisGroup_of_isOpen ℓ k _ hH
      C a)
    (cohomologicalDimensionLE_absoluteGaloisGroup_of_isClosed ℓ k p _
      ((imageSub p π k ι U).isClosed_of_isOpen hH))
    (twistOpen p π k ι φ U 1) (continuous_twistOpen p π k ι φ hφ U) W hWc e he hW x
    fun u α hα ↦ conjAction_H2_geomSub_eq_self p π k ι φ hF hg hπ hφ U hU u α hα x
  exact ⟨y, fun h ↦ hx (hy.symm.trans h)⟩

include ℓ in
/-- **The top graded piece is a line, reached by restriction** (draft §5, splitglobal.tex
l.338–346, "the two outside graded pieces are one-dimensional"). In the setting of
`finiteDimensional_H2_twistOpen`, restriction `H²(U, ℚ_p(1)) → H²(Δ_U, ℚ_p(1))` is nonzero.

In the Hochschild–Serre spectral sequence of `U → G_L` the edge map
`H²(U, ℚ_p(1)) → E₂^{0,2} = H⁰(L, H²(Δ_U, ℚ_p(1))) = ℚ_p` (the trace of the pro-`p` surface group
`Δ_U`, which is `G_L`-equivariant) is restriction, and it is onto: the differentials leaving
`E^{0,2}` land in `E₂^{2,1} = H²(L, V_p J)`, which is dual to `H⁰(L, V_p J) = 0` (local torsion is
finite) through the Weil pairing, and in `E₃^{3,0} = 0` (`cd_p G_L = 2`). J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1 and Theorem 7.2.6.
Proof: from `Standard.exists_restriction_eq_of_forall_conjAction_eq`,
`Standard.subsingleton_continuousCohomology_two_of_hom_cyclotomic_eq_zero`,
`exists_H1_geomSub_selfDual`, `eq_zero_of_forall_conjAction_H1_geomSub`,
`conjAction_H2_geomSub_eq_self` and `finrank_H2_geomSub`; it does not use the continuity of `ρ`. -/
theorem exists_resGeomTwist_ne_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    ∃ y, resGeomTwist p π k ι φ U y ≠ 0 :=
  exists_resGeomTwist_ne_zero_aux p π k ι φ ℓ hF hg hρ hπ hφ U hU

include ℓ in
/-- **The top graded piece is a line** (draft §5, splitglobal.tex l.338–346, "the two outside
graded pieces are one-dimensional"). In the setting of `finiteDimensional_H2_twistOpen`, the
image of restriction `H²(U, ℚ_p(1)) → H²(Δ_U, ℚ_p(1))` is one dimensional: it is nonzero
(`exists_resGeomTwist_ne_zero`), and `H²(Δ_U, ℚ_p(1))` is a line (`finrank_H2_geomSub`). -/
theorem finrank_range_resGeomTwist (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    Module.finrank ℚ_[p] (LinearMap.range (resGeomTwist p π k ι φ U)) = 1 := by
  have h1 := finrank_H2_geomSub p π k ι φ hF (by omega) U hU
  have := Module.finite_of_finrank_eq_succ h1
  obtain ⟨y, hy⟩ := exists_resGeomTwist_ne_zero p π k ι φ ℓ hF hg hρ hπ hφ U hU
  refine le_antisymm ((Submodule.finrank_le _).trans h1.le) ?_
  refine Nat.one_le_iff_ne_zero.mpr fun h ↦ hy ?_
  rw [Submodule.finrank_eq_zero] at h
  exact (Submodule.eq_bot_iff _).mp h _ (LinearMap.mem_range_self _ y)

include ℓ in
omit [IsTopologicalGroup G] in
/-- `cup_inflTwist_ne_zero`, without the section variable `[IsTopologicalGroup G]`, which it does
not use: the `unusedSectionVars` linter would otherwise search this long proof for it in vain,
which is slow. -/
private theorem cup_inflTwist_ne_zero_aux (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (u : continuousCohomology 2 (twistSub p k φ (imageSub p π k ι U) 1)) (hu : u ≠ 0)
    (y : continuousCohomology 2 (twistOpen p π k ι φ U 1))
    (hy : resGeomTwist p π k ι φ U y ≠ 0) :
    (twistOpenPairing p π k ι φ U).cup 2 2 y (inflTwist p π k ι φ U u) ≠ 0 ∧
      (twistOpenPairing p π k ι φ U).cup 2 2 (inflTwist p π k ι φ U u) y ≠ 0 := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have hloc := continuous_localOuter p π k ι hF hπ
  have := OuterPullback.compactSpace (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD hloc
  have := OuterPullback.t2Space (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have := OuterPullback.totallyDisconnectedSpace
    (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hV : IsOpen (geomSub p π k ι U : Set (GeomProP K F p)) :=
    hU.preimage (OuterPullback.continuous_incl _)
  have : CompactSpace (geomSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((geomSub p π k ι U).isClosed_of_isOpen hV).isCompact
  have hH := (imageSub p π k ι U).isClosed_of_isOpen (isOpen_imageSub p π k ι U hU)
  have : FiniteDimensional ℚ_[p] (twistOpen p π k ι φ U 1).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] ℚ_[p])
  have : FiniteDimensional ℚ_[p] (twistOpen p π k ι φ U 2).V :=
    inferInstanceAs (FiniteDimensional ℚ_[p] ℚ_[p])
  have : T2Space (twistOpen p π k ι φ U 1).V := inferInstanceAs (T2Space ℚ_[p])
  have : T2Space (twistOpen p π k ι φ U 2).V := inferInstanceAs (T2Space ℚ_[p])
  have : T2Space (twistSub p k φ (imageSub p π k ι U) 1).V := inferInstanceAs (T2Space ℚ_[p])
  have hμ (b : (twistSub p k φ (imageSub p π k ι U) 1).V) (hb : b ≠ 0) :
      Function.Bijective ((twistOpenPairing p π k ι φ U).bil
        ((twistInflCoeff p π k ι φ U).hom b)) := by
    refine ⟨fun x x' h ↦ mul_left_cancel₀ (hb : (b : ℚ_[p]) ≠ 0) h, fun z ↦ ⟨(b : ℚ_[p])⁻¹ * z, ?_⟩⟩
    change (b : ℚ_[p]) * ((b : ℚ_[p])⁻¹ * z) = z
    rw [mul_inv_cancel_left₀ (hb : (b : ℚ_[p]) ≠ 0)]
  have hφc : Continuous fun σ : Field.absoluteGaloisGroup k ↦ ((φ σ : ℚ_[p]ˣ) : ℚ_[p]) := by
    simp_rw [hφ]
    exact continuous_subtype_val.comp ((Units.continuous_val.comp
      (cyclotomicCharacter.continuous p K (Kbar K F))).comp (Standard.decompHom ι).continuous)
  have hφU := hφc.comp ((OuterPullback.continuous_proj _).comp
    (continuous_subtype_val (p := (· ∈ U))))
  have hC : Continuous fun x : U × (twistOpen p π k ι φ U 2).V ↦
      (twistOpen p π k ι φ U 2).ρ x.1 x.2 := by
    change Continuous fun x : U × ℚ_[p] ↦
      (((φ ^ 2) (OuterPullback.proj _ (x.1 : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x.2
    simp only [pow_two, MonoidHom.mul_apply, Units.val_mul, smul_eq_mul]
    exact (((hφU.comp continuous_fst).mul (hφU.comp continuous_fst))).mul continuous_snd
  have hB₀ : Continuous fun x : imageSub p π k ι U × (twistSub p k φ (imageSub p π k ι U) 1).V ↦
      (twistSub p k φ (imageSub p π k ι U) 1).ρ x.1 x.2 := by
    change Continuous fun x : imageSub p π k ι U × ℚ_[p] ↦
      (((φ ^ 1) (x.1 : Field.absoluteGaloisGroup k)) : ℚ_[p]) • x.2
    simp only [pow_one, smul_eq_mul]
    exact ((hφc.comp continuous_subtype_val).comp continuous_fst).mul continuous_snd
  have hright := Standard.rat_cup_inflation_ne_zero_of_restriction_ne_zero
    (projOpen p π k ι U) (surjective_projOpen p π k ι U) (inclOpen p π k ι U)
    (injective_inclOpen p π k ι hF hg U) (range_inclOpen_eq_ker_projOpen p π k ι U) p
    (cohomologicalDimensionLE_absoluteGaloisGroup_of_isClosed ℓ k p _ hH)
    (cohomologicalDimensionLE_of_isClosed_geomProP p hF (by omega) _
      ((geomSub p π k ι U).isClosed_of_isOpen hV))
    (fun M _ _ _ _ _ _ b ↦
      finite_continuousCohomology_geomProP_of_isOpen hF (by omega) p _ hV M b)
    (continuous_twistOpen p π k ι φ hφ U) hC
    (twistSub p k φ (imageSub p π k ι U) 1) (Module.finrank_self ℚ_[p]) hB₀
    (twistInflCoeff p π k ι φ U) (twistOpenPairing p π k ι φ U) hμ
    (finrank_H2_geomSub p π k ι φ hF (by omega) U hU) u hu y hy
  have hflip : (twistOpenPairing p π k ι φ U).flip = twistOpenPairing p π k ι φ U := by
    have key : ∀ P Q : TopPairing (twistOpen p π k ι φ U 1) (twistOpen p π k ι φ U 1)
        (twistOpen p π k ι φ U 2), P.bil = Q.bil → P = Q := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
      rfl
    exact key _ _ (LinearMap.ext₂ fun a b ↦ mul_comm (b : ℚ_[p]) a)
  refine ⟨?_, hright⟩
  rw [Standard.cup_eq_signed_flip, hflip]
  simpa [ContinuousCohomology.degreeCast, inflTwist] using hright

include ℓ in
/-- **The outer graded pieces pair perfectly** (draft §5, splitglobal.tex l.338–346, "the two
outside graded pieces are one-dimensional and pair perfectly"). In the setting of
`finiteDimensional_H2_twistOpen`, let `u ∈ H²(G_L, ℚ_p(1))` be nonzero and let
`y ∈ H²(U, ℚ_p(1))` restrict to a nonzero class on `Δ_U`. Then the cup products of `y` and of the
inflation of `u`, in either order, are nonzero in `H⁴(U, ℚ_p(2))`.

The Hochschild–Serre filtration of `U → G_L` is multiplicative. The inflation of `u` lies in
`F²`, and `F²H² ⌣ F¹H² ⊆ F³H⁴ = 0`, since `E₂^{3,1}` and `E₂^{4,0}` vanish (`cd_p G_L = 2`).
So the cup products depend on `y` only through its image `res y ∈ E₂^{0,2} = H²(Δ_U, ℚ_p(1))^{G_L}`,
and they are the images in `H⁴(U, ℚ_p(2)) = E₂^{2,2}` of the products `u ⌣ res y` in
`H²(L, H²(Δ_U, ℚ_p(2)))`. The coefficient pairing `ℚ_p(1) × H²(Δ_U, ℚ_p(1)) → H²(Δ_U, ℚ_p(2))`
is an isomorphism `ℚ_p(1) ⊗ ℚ_p ≅ ℚ_p(1)` after the trace, so these products are nonzero
multiples of `u`. G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer.
Math. Soc. 74 (1953), 110–134 (the multiplicative structure); J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1. Needs further
decomposition. -/
theorem cup_inflTwist_ne_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (u : continuousCohomology 2 (twistSub p k φ (imageSub p π k ι U) 1)) (hu : u ≠ 0)
    (y : continuousCohomology 2 (twistOpen p π k ι φ U 1))
    (hy : resGeomTwist p π k ι φ U y ≠ 0) :
    (twistOpenPairing p π k ι φ U).cup 2 2 y (inflTwist p π k ι φ U u) ≠ 0 ∧
      (twistOpenPairing p π k ι φ U).cup 2 2 (inflTwist p π k ι φ U u) y ≠ 0 :=
  cup_inflTwist_ne_zero_aux p π k ι φ ℓ hF hg hρ hπ hφ U hU u hu y hy

set_option maxHeartbeats 400000 in
include ℓ in
omit [IsTopologicalGroup G] in
/-- `exists_cup_ne_zero_of_resGeomTwist_eq_zero`, without the section variable `[IsTopologicalGroup
G]`, which it does not use: the `unusedSectionVars` linter would otherwise search this long
proof for it in vain, which is slow. -/
private theorem exists_cup_ne_zero_of_resGeomTwist_eq_zero_aux (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (x : continuousCohomology 2 (twistOpen p π k ι φ U 1))
    (hx : resGeomTwist p π k ι φ U x = 0) (hxi : x ∉ LinearMap.range (inflTwist p π k ι φ U)) :
    ∃ y, resGeomTwist p π k ι φ U y = 0 ∧ (twistOpenPairing p π k ι φ U).cup 2 2 x y ≠ 0 := by
  -- `Π_v`, `U`, `G_L = H_U` and `Δ_U` are profinite
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have := OuterPullback.compactSpace _ hD (continuous_localOuter p π k ι hF hπ)
  have := OuterPullback.t2Space (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have := OuterPullback.totallyDisconnectedSpace
    (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) hD
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  have hH := isOpen_imageSub p π k ι U hU
  -- `cd_p G_L = 2`, early: the `unusedSectionVars` linter, which looks for
  -- `[FiniteDimensional ℚ_[ℓ] k]` in this proof, then finds it at once.
  have hcdL := cohomologicalDimensionLE_absoluteGaloisGroup_of_isClosed ℓ k p _
    ((imageSub p π k ι U).isClosed_of_isOpen hH)
  have : CompactSpace (imageSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((imageSub p π k ι U).isClosed_of_isOpen hH).isCompact
  have hV : IsOpen (geomSub p π k ι U : Set (GeomProP K F p)) :=
    hU.preimage (OuterPullback.continuous_incl _)
  have : CompactSpace (geomSub p π k ι U) :=
    isCompact_iff_compactSpace.mp ((geomSub p π k ι U).isClosed_of_isOpen hV).isCompact
  have hj : Topology.IsEmbedding (inclOpen p π k ι U) :=
    ((inclOpen p π k ι U).continuous.isClosedEmbedding
      (injective_inclOpen p π k ι hF hg U)).isEmbedding
  have hjq := range_inclOpen_eq_ker_projOpen p π k ι U
  -- `E₂^{1,1}`: `H¹(Δ_U, ℚ_p(φ))` is a continuous representation `W` of `G_L`
  obtain ⟨W, hWf, hWt, e, hWc, he⟩ := Standard.exists_topRep_H1_of_trivial
    (inclOpen p π k ι U) hj (projOpen p π k ι U : U →* imageSub p π k ι U)
    (projOpen p π k ι U).continuous (surjective_projOpen p π k ι U) hjq
    (hD.of_openSubgroup ⟨geomSub p π k ι U, hV⟩) (twistOpen p π k ι φ U 1)
    (continuous_twistOpen p π k ι φ hφ U) fun d x ↦ by
      change (((φ ^ 1) (OuterPullback.proj _ ((inclOpen p π k ι U d : U) :
        LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x = x
      rw [twistOpen_inclOpen_eq_one, one_smul]
  -- `E₂^{0,2}` of `ℚ_p(φ²)`: `H²(Δ_U, ℚ_p(φ²)) ≅ ℚ_p(φ)` as representations of `G_L`
  let L : continuousCohomology 2 (trivialRep ℚ_[p] ℚ_[p] (geomSub p π k ι U)) ≃ₗ[ℚ_[p]] ℚ_[p] :=
    (nonempty_linearEquiv_H2_geomSub p π k ι hF (by omega) U hU).some
  let e₂ : continuousCohomology (1 + 1) (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U)
      (twistOpen p π k ι φ U 2)) ≃ₗ[ℚ_[p]] (twistSub p k φ (imageSub p π k ι U) 1).V :=
    (twistGeomTrivEquiv p π k ι φ U 2 2).trans L
  have he₂ (u : U) (α : geomSub p π k ι U →ₜ* geomSub p π k ι U)
      (hα : ∀ d, inclOpen p π k ι U (α d) = u⁻¹ * inclOpen p π k ι U d * u)
      (z : continuousCohomology (1 + 1) (TopRep.res (inclOpen p π k ι U :
        geomSub p π k ι U →* U) (twistOpen p π k ι φ U 2))) :
      e₂ ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 2) u α hα (1 + 1)).hom z) =
        (twistSub p k φ (imageSub p π k ι U) 1).ρ (projOpen p π k ι U u) (e₂ z) := by
    have h := coeffMap_conjAction_H2_twist_two p π k ι φ hF hg hπ hφ U hU u α hα z
    change L (TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 2) 2
        ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 2) u α hα 2).hom z)) =
      (((φ ^ 1) (OuterPullback.proj _ (u : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) •
        L (TauCeti.ContinuousCohomology.coeffMap (twistGeomTriv p π k ι φ U 2) 2 z)
    rw [h, map_smul, pow_one]
  -- the pairing `W × W → ℚ_p(φ)`: cup product on `Δ_U`
  let Bb : W.V →ₗ[ℚ_[p]] W.V →ₗ[ℚ_[p]] (twistSub p k φ (imageSub p π k ι U) 1).V :=
    ((twistCupGeom p π k ι φ U).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂
      e₂.toLinearMap
  have hBb (a b : continuousCohomology 1 (TopRep.res (inclOpen p π k ι U :
      geomSub p π k ι U →* U) (twistOpen p π k ι φ U 1))) :
      Bb (e a) (e b) = e₂ (twistCupGeom p π k ι φ U a b) := by
    simp only [Bb, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  have hBeq (h : imageSub p π k ι U) (v w : W.V) :
      Bb (W.ρ h v) (W.ρ h w) = (twistSub p k φ (imageSub p π k ι U) 1).ρ h (Bb v w) := by
    obtain ⟨u, rfl⟩ := surjective_projOpen p π k ι U h
    have hα := Standard.conjKer_spec hj hjq u
    obtain ⟨a, rfl⟩ := e.surjective v
    obtain ⟨b, rfl⟩ := e.surjective w
    have he' (a) : W.ρ (projOpen p π k ι U u) (e a) =
        e ((conjAction (inclOpen p π k ι U) (twistOpen p π k ι φ U 1) u _ hα 1).hom a) :=
      (he u _ hα a).symm
    exact (congrArg₂ (fun y z ↦ Bb y z) (he' a) (he' b)).trans ((hBb _ _).trans
      ((congrArg e₂ (twistCupGeom_conjAction p π k ι φ U u _ hα a b)).trans
        ((he₂ u _ hα _).trans (congrArg (fun z ↦ (twistSub p k φ (imageSub p π k ι U) 1).ρ
          (projOpen p π k ι U u) z) (hBb a b).symm))))
  let B : TopPairing W W (twistSub p k φ (imageSub p π k ι U) 1) :=
    { bil := Bb
      cont := continuous_bilinear_of_finiteDimensional Bb
      equivariant := hBeq }
  -- `B` is perfect: rational Poincaré duality for `Δ_U`
  have hl (v : W.V) (hv : ∀ w, B.bil v w = 0) : v = 0 := by
    obtain ⟨a, rfl⟩ := e.surjective v
    by_contra hne
    obtain ⟨y, hy⟩ := exists_twistCupGeom_ne_zero p π k ι φ hF (by omega) U hU a
      fun h ↦ hne (by rw [h, map_zero])
    have h2 : Bb (e a) (e y) = 0 := hv (e y)
    rw [hBb] at h2
    exact hy ((LinearEquiv.map_eq_zero_iff L).mp h2)
  have hr (w : W.V) (hw : ∀ v, B.bil v w = 0) : w = 0 := by
    have hinj : Function.Injective (Bb : W.V →ₗ[ℚ_[p]] Module.Dual ℚ_[p] W.V) :=
      (injective_iff_map_eq_zero _).mpr fun v hv ↦ hl v fun w ↦ LinearMap.congr_fun hv w
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
    refine (Module.forall_dual_apply_eq_zero_iff ℚ_[p] w).mp fun f ↦ ?_
    obtain ⟨v, rfl⟩ := hsurj f
    exact hw v
  -- `E₂^{1,1} × E₂^{1,1} → E₂^{2,2}` is perfect: local Tate duality for `W`
  have hcyc (h : imageSub p π k ι U) (z : (twistSub p k φ (imageSub p π k ι U) 1).V) :
      (ContinuousLinearEquiv.refl ℚ_[p] ℚ_[p]) ((twistSub p k φ (imageSub p π k ι U) 1).ρ h z) =
        (((cyclotomicCharacter (AlgebraicClosure k) p
          (AlgEquiv.toRingEquiv (h : Field.absoluteGaloisGroup k)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
            (ContinuousLinearEquiv.refl ℚ_[p] ℚ_[p]) z := by
    change (((φ ^ 1) (h : Field.absoluteGaloisGroup k) : ℚ_[p]ˣ) : ℚ_[p]) • z = _
    rw [pow_one, smul_eq_mul, coe_phi_eq_cyclotomicCharacter p k ι φ hφ]
    rfl
  have hnd (a : continuousCohomology 1 W) (ha : a ≠ 0) : ∃ b, B.cup 1 1 a b ≠ 0 :=
    Standard.exists_cup_ne_zero_of_cyclotomic_pairing ℓ k p _ hH W W _ hWc hWc
      (ContinuousLinearEquiv.refl ℚ_[p] ℚ_[p]) hcyc B hl hr a ha
  exact Standard.exists_cup_ne_zero_of_restriction_eq_zero (projOpen p π k ι U)
    (surjective_projOpen p π k ι U) (inclOpen p π k ι U) (injective_inclOpen p π k ι hF hg U)
    hjq p
    (fun A _ _ _ _ _ _ _ _ b ↦ finite_continuousCohomology_geomProP_of_isOpen hF (by omega) p _
      hV A b)
    (fun C _ _ _ _ _ _ _ _ a ↦ finite_continuousCohomology_absoluteGaloisGroup_of_isOpen ℓ k _ hH
      C a)
    hcdL
    (cohomologicalDimensionLE_of_isClosed_geomProP p hF (by omega) _
      ((geomSub p π k ι U).isClosed_of_isOpen hV))
    (twistOpen p π k ι φ U 1) (twistOpen p π k ι φ U 2) (continuous_twistOpen p π k ι φ hφ U)
    (continuous_twistOpen_pow p π k ι φ hφ U 2) (twistSub p k φ (imageSub p π k ι U) 1)
    (twistInflCoeff p π k ι φ U) (fun _ _ h ↦ h) (fun m _ ↦ ⟨m, rfl⟩)
    (twistOpenPairing p π k ι φ U) W
    (twistSub p k φ (imageSub p π k ι U) 1) hWc (continuous_twistSub p k ι φ hφ _) e he e₂ he₂ B
    (fun a b ↦ (hBb a b).symm) hnd x hx hxi

include ℓ in
/-- **The middle graded piece pairs perfectly** (draft §5, splitglobal.tex l.339–346, "The middle
piece is `H¹(L_{j,w}, V_p J_n)` with its local Tate pairing. The canonical polarization identifies
the dual."). In the setting of `finiteDimensional_H2_twistOpen`, let `x ∈ H²(U, ℚ_p(1))` restrict
to zero on `Δ_U` and not be inflated from `G_L`. Then some `y` restricting to zero on `Δ_U` has
`x ⌣ y ≠ 0` in `H⁴(U, ℚ_p(2))`.

In the Hochschild–Serre filtration of `U → G_L`, `x ∈ F¹ ∖ F²`, so it has a nonzero image `x̄` in
`F¹/F² = E₂^{1,1} = H¹(L, V)`, where `V = H¹(Δ_U, ℚ_p(1)) ≅ V_p J` for `J` the Jacobian of the
curve over `L` with geometric pro-`p` fundamental group `Δ_U` (no differential meets `E^{1,1}`:
`E₂^{3,0} = 0` and `E₂^{-1,2} = 0`). The cup product `F¹ × F¹ → F²H⁴ = H⁴(U, ℚ_p(2))` induces on
`E₂^{1,1} × E₂^{1,1} → E₂^{2,2} = H²(L, ℚ_p(1))` the cup product of `G_L` for the pairing
`V × V → H²(Δ_U, ℚ_p(2)) ≅ ℚ_p(1)`, which is perfect (Poincaré duality of the pro-`p` surface
group `Δ_U`, the Weil pairing on `V_p J`). By local Tate duality this pairing of `H¹(L, V)` is
perfect, so `x̄ ⌣ ȳ ≠ 0` for some `ȳ`, and any lift `y ∈ F¹` of `ȳ` will do. J. Neukirch,
A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1 and
Theorem 7.2.6; J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Corollary I.2.3. For
`ℓ ≠ p` the hypothesis is never met, as `H¹(L, V_p J) = 0` by the local Euler characteristic
formula (NSW Theorem 7.3.1). Proof: from `Standard.exists_cup_ne_zero_of_restriction_eq_zero`
(the products in the spectral sequence) and `Standard.exists_cup_ne_zero_of_cyclotomic_pairing`
(local Tate duality), for the pairing of `H¹(Δ_U, ℚ_p(1))` given by `twistCupGeom`, perfect by
`exists_twistCupGeom_ne_zero`, with values in `H²(Δ_U, ℚ_p(2)) ≅ ℚ_p(1)`
(`coeffMap_conjAction_H2_twist_two`). -/
theorem exists_cup_ne_zero_of_resGeomTwist_eq_zero (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (x : continuousCohomology 2 (twistOpen p π k ι φ U 1))
    (hx : resGeomTwist p π k ι φ U x = 0) (hxi : x ∉ LinearMap.range (inflTwist p π k ι φ U)) :
    ∃ y, resGeomTwist p π k ι φ U y = 0 ∧ (twistOpenPairing p π k ι φ U).cup 2 2 x y ≠ 0 :=
  exists_cup_ne_zero_of_resGeomTwist_eq_zero_aux p π k ι φ ℓ hF hg hρ hπ hφ U hU x hx hxi

include ℓ in
/-- **Duality in the middle degree on an open subgroup of `Π_v`** (draft §5, splitglobal.tex
l.337–346), for the cyclotomic character `φ` of `G_k` and genus `g ≥ 2`: `H²(U, ℚ_p(1))` is
finite dimensional, `H⁴(U, ℚ_p(2))` is a line, and the cup product `H² × H² → H⁴` has zero left
kernel. Perfection follows from the Hochschild–Serre filtration
(`LinearMap.injective_of_filtration`): the outer graded pieces are lines that pair perfectly
(`finrank_H2_twistSub`, `exists_resGeomTwist_ne_zero`, `cup_inflTwist_ne_zero`) and so does the
middle one (`exists_cup_ne_zero_of_resGeomTwist_eq_zero`). -/
theorem twistOpen_pd [CompactSpace (LocalGroup p ρ π k ι)] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    FiniteDimensional ℚ_[p] (continuousCohomology 2 (twistOpen p π k ι φ U 1)) ∧
      Module.finrank ℚ_[p] (continuousCohomology (2 + 2) (twistOpen p π k ι φ U 2)) = 1 ∧
      Function.Injective ((twistOpenPairing p π k ι φ U).cup 2 2) := by
  refine ⟨finiteDimensional_H2_twistOpen p π k ι φ ℓ hF hg hρ hπ hφ U hU,
    finrank_H4_twistOpen p π k ι φ ℓ hF hg hρ hπ hφ U hU, ?_⟩
  have hH := isOpen_imageSub p π k ι U hU
  have hW : Nontrivial (continuousCohomology 2 (twistSub p k φ (imageSub p π k ι U) 1)) :=
    Module.nontrivial_of_finrank_eq_succ (finrank_H2_twistSub p k ι φ ℓ hφ _ hH)
  exact LinearMap.injective_of_filtration _ (resGeomTwist p π k ι φ U) (inflTwist p π k ι φ U) hW
    (exists_resGeomTwist_ne_zero p π k ι φ ℓ hF hg hρ hπ hφ U hU)
    (fun u hu y hy ↦ cup_inflTwist_ne_zero p π k ι φ ℓ hF hg hρ hπ hφ U hU u hu y hy)
    (fun x hx hxi ↦ exists_cup_ne_zero_of_resGeomTwist_eq_zero p π k ι φ ℓ hF hg hρ hπ hφ U hU
      x hx hxi)

end Local

end SectionConjecture

end
