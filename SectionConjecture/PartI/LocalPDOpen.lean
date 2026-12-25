import SectionConjecture.PartI.MetroClasses
import SectionConjecture.PartI.LocalCycloH2
import SectionConjecture.PartI.GeomKernelFinite
import SectionConjecture.Standard.GaloisLocalization
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import SectionConjecture.PartI.LocalPDOpenFinite
import SectionConjecture.PartI.GeomProPOpenCohomology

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
* `finrank_H4_twistOpen` (`sorry`): `H⁴(U, ℚ_p(2))` is a line.
* `finrank_H2_twistImage` (`sorry`): `H²(G_L, ℚ_p(1))` is a line (local invariant).
* `exists_resGeomTwist_ne_zero`, `cup_inflTwist_ne_zero` (`sorry`): the outer pieces are lines
  and pair perfectly.
* `finrank_H2_rat_of_isOpen` (`sorry`): `H²(V, ℚ_p)` is a line for `V` open in `Δ`. Hence
  `H²(Δ_U, ℚ_p(1))` is a line (`finrank_H2_geomSub`), and so is the image of restriction to it
  (`finrank_range_resGeomTwist`).
* `exists_cup_ne_zero_of_resGeomTwist_eq_zero` (`sorry`): the middle piece pairs perfectly
  (local Tate duality for `V_p J` and the Weil pairing).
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
/-- **`H⁴(U, ℚ_p(2))` is a line** (draft §5, splitglobal.tex l.331–334, "Only bidegree `(2,2)`
occurs, with geometric trace followed by the local invariant"). In the setting of
`finiteDimensional_H2_twistOpen`, `H⁴(U, ℚ_p(2))` is one dimensional.

`cd_p G_L = 2` and `cd_p Δ_U = 2`, so the Hochschild–Serre spectral sequence of `U → G_L` gives
`H⁴(U, ℚ_p(2)) = H²(L, H²(Δ_U, ℚ_p(2)))`. The trace `H²(Δ_U, ℚ_p(1)) ≅ ℚ_p` of the pro-`p` surface
group `Δ_U` is `G_L`-equivariant (`Δ_U` is the geometric pro-`p` fundamental group of a curve over
`L`), so this is `H²(L, ℚ_p(1)) ≅ ℚ_p`, by the local invariant (`finrank_H2_twistSub`).
J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1, and
Ch. III, §7 and §9 (pro-`p` surface groups are Demushkin groups, the pro-`p` Poincaré groups of
dimension 2); J.-P. Serre, *Galois Cohomology*, Ch. II, §5.2–5.3 (`cd_p G_L = 2`). Needs further
decomposition. -/
theorem finrank_H4_twistOpen (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    Module.finrank ℚ_[p] (continuousCohomology (2 + 2) (twistOpen p π k ι φ U 2)) = 1 := by
  sorry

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

include ℓ in
/-- **The top graded piece is a line, reached by restriction** (draft §5, splitglobal.tex
l.338–346, "the two outside graded pieces are one-dimensional"). In the setting of
`finiteDimensional_H2_twistOpen`, restriction `H²(U, ℚ_p(1)) → H²(Δ_U, ℚ_p(1))` is nonzero.

In the Hochschild–Serre spectral sequence of `U → G_L` the edge map
`H²(U, ℚ_p(1)) → E₂^{0,2} = H⁰(L, H²(Δ_U, ℚ_p(1))) = ℚ_p` (the trace of the pro-`p` surface group
`Δ_U`, which is `G_L`-equivariant) is restriction, and it is onto: the differentials leaving
`E^{0,2}` land in `E₂^{2,1} = H²(L, V_p J)`, which is dual to `H⁰(L, V_p J) = 0` (local torsion is
finite) through the Weil pairing, and in `E₃^{3,0} = 0` (`cd_p G_L = 2`). J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1 and Theorem 7.2.6. Needs
further decomposition. -/
theorem exists_resGeomTwist_ne_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    ∃ y, resGeomTwist p π k ι φ U y ≠ 0 := by
  sorry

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
  have hcdk : CohomologicalDimensionLE.{0} p (Field.absoluteGaloisGroup k) 2 := by
    let := TauCeti.finiteExtensionValuativeRel ℚ_[ℓ] k
    let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[ℓ] k
    have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] k
    have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
    exact (cohomologicalDimensionAt_le_iff p _ 2).mp (local_cohomologicalDimensionAt_le_two k p)
  have hsurj : Function.Surjective (projOpen p π k ι U) := fun x ↦ by
    obtain ⟨v, hv, hvx⟩ := Subgroup.mem_map.mp x.2
    exact ⟨⟨v, hv⟩, Subtype.ext hvx⟩
  have hincl := OuterPullback.incl_injective
    (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)) (center_geomProP_eq_bot hF hg p)
  have hinj : Function.Injective (inclOpen p π k ι U) := fun a b h ↦
    Subtype.ext (hincl (congrArg Subtype.val h))
  have hrange : ((inclOpen p π k ι U : geomSub p π k ι U →* U)).range =
      ((projOpen p π k ι U : U →* imageSub p π k ι U)).ker := by
    ext v
    constructor
    · rintro ⟨d, rfl⟩
      exact Subtype.ext (OuterPullback.proj_incl _ _)
    · intro hv
      have hv' : (v : LocalGroup p ρ π k ι) ∈ (OuterPullback.proj _).ker :=
        congrArg Subtype.val hv
      rw [OuterPullback.ker_proj] at hv'
      obtain ⟨d, hd⟩ := hv'
      exact ⟨⟨d, show OuterPullback.incl _ d ∈ U from hd ▸ v.2⟩, Subtype.ext hd⟩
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
  have hright := Standard.rat_cup_inflation_ne_zero_of_restriction_ne_zero
    (projOpen p π k ι U) hsurj (inclOpen p π k ι U) hinj hrange p (hcdk.of_isClosed hH)
    (cohomologicalDimensionLE_of_isClosed_geomProP p hF (by omega) _
      ((geomSub p π k ι U).isClosed_of_isOpen hV))
    (fun M _ _ _ _ _ _ b ↦ finite_continuousCohomology_of_isOpen_geomProP p hF (by omega) _ hV M b)
    (twistSub p k φ (imageSub p π k ι U) 1) (Module.finrank_self ℚ_[p])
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
formula (NSW Theorem 7.3.1). Needs further decomposition. -/
theorem exists_cup_ne_zero_of_resGeomTwist_eq_zero (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι)))
    (x : continuousCohomology 2 (twistOpen p π k ι φ U 1))
    (hx : resGeomTwist p π k ι φ U x = 0) (hxi : x ∉ LinearMap.range (inflTwist p π k ι φ U)) :
    ∃ y, resGeomTwist p π k ι φ U y = 0 ∧ (twistOpenPairing p π k ι φ U).cup 2 2 x y ≠ 0 := by
  sorry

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
