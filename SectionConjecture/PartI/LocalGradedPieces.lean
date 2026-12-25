import SectionConjecture.PartI.LocalPairing
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialGroup

/-!
# The graded pieces of `H²(U, ℚ_p(1))` on an open subgroup of `Π_v`

Inputs for `finrank_H2_ratTwist_of_isOpen` (`GlobalImageLocal.lean`, draft §5, splitglobal.tex
l.331–346 and l.372–374). Let `U` be an open subgroup of the local group `Π_v` at a finite
extension `k` of `ℚ_p`, with image `G_L` in `G_k` and geometric part `Δ_U = Δ ∩ U`, and let `φ`
be the cyclotomic character of `G_k`. The Hochschild–Serre filtration of `H²(U, ℚ_p(1))` along
`1 → Δ_U → U → G_L → 1` has three graded pieces, `H²(L, ℚ_p(1))`, `H¹(L, V_p J)` and
`H⁰(L, H²(Δ_U, ℚ_p(1))) = ℚ_p`, where `J` is the Jacobian of the curve over `L` with geometric
group `Δ_U`. Here `F¹` is the kernel of restriction `resGeomTwist` to `Δ_U` and `F²` is the image
of inflation `inflTwist` from `G_L` (`LocalPDOpen.lean`).

* `range_inflTwist_le_ker`: `F² ⊆ F¹`.
* `exists_resGeomTwist_ne_zero_of_isOpen` (`sorry`), `finrank_range_resGeomTwist_of_isOpen`: the
  top piece `H²/F¹` is a line, with `finrank_H2_geomSub`.
* `injective_inflTwist` (`sorry`), `finrank_range_inflTwist`: the bottom piece `F²` is a line,
  with `finrank_H2_twistSub`.
* `finrank_ker_resGeomTwist_quotient` (`sorry`): the middle piece `F¹/F²` has dimension
  `2 g_U [L : ℚ_p]`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

section Trivial

variable {R : Type} [CommRing R] [TopologicalSpace R]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The map on cohomology in positive degree along a homomorphism that factors through a
trivial group is zero. -/
theorem ContinuousCohomology.map_succ_apply_eq_zero_of_eq_comp {T : Type} [Group T]
    [TopologicalSpace T] [IsTopologicalGroup T] [Subsingleton T] {X : TopRep R G}
    {Y : TopRep R H} (φ : H →ₜ* G) (c₁ : T →ₜ* G) (c₂ : H →ₜ* T) (hφ : φ = c₁.comp c₂)
    (f : TopRep.res (φ : H →* G) X ⟶ Y) (n : ℕ) (x : continuousCohomology (n + 1) X) :
    (ContinuousCohomology.map φ f (n + 1)).hom x = 0 := by
  subst hφ
  have hm := ContinuousCohomology.map_comp c₁ c₂ (𝟙 (TopRep.res (c₁ : T →* G) X)) f (n + 1)
  rw [CategoryTheory.Functor.map_id] at hm
  erw [Category.id_comp] at hm
  rw [hm]
  change (ContinuousCohomology.map c₂ f (n + 1)).hom
    ((ContinuousCohomology.map c₁ (𝟙 _) (n + 1)).hom x) = 0
  rw [Subsingleton.elim ((ContinuousCohomology.map c₁ (𝟙 _) (n + 1)).hom x) 0, map_zero]

end Trivial

section Local

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
  (φ : Field.absoluteGaloisGroup k →* ℚ_[p]ˣ)

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The bottom piece lies in the kernel of restriction**: `F² ⊆ F¹`. The composite
`Δ ∩ U → U → G_L` is trivial, so restriction after inflation factors through the cohomology of
the trivial group. -/
theorem range_inflTwist_le_ker (U : Subgroup (LocalGroup p ρ π k ι)) :
    LinearMap.range (inflTwist p π k ι φ U) ≤ LinearMap.ker (resGeomTwist p π k ι φ U) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  have h := congrArg (fun F ↦ F.hom x) (ContinuousCohomology.map_comp
    (projOpen p π k ι U) (inclOpen p π k ι U) (twistInflCoeff p π k ι φ U) (𝟙 _) 2)
  change (ContinuousCohomology.map (projOpen p π k ι U) (twistInflCoeff p π k ι φ U) 2 ≫
    ContinuousCohomology.map (inclOpen p π k ι U) (𝟙 _) 2).hom x = 0
  rw [← h]
  refine ContinuousCohomology.map_succ_apply_eq_zero_of_eq_comp _ (1 : PUnit →ₜ* _) 1 ?_ _ 1 x
  ext d
  rfl

variable [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

/-- **Restriction to the geometric part is nonzero** (draft §5, splitglobal.tex l.338–346, "in
each summand the two outside graded pieces are one-dimensional"). Let `F/K` be the function field
of a curve of genus `g ≥ 2`, `k` a finite extension of `ℚ_p` over `K`, `φ` the cyclotomic
character of `G_k`, and `U` an open subgroup of the local group `Π_v`, with image `G_L` in `G_k`.
Then restriction `H²(U, ℚ_p(1)) → H²(Δ ∩ U, ℚ_p(1))` is nonzero. This is
`exists_resGeomTwist_ne_zero` without the continuity of `ρ`, which the local group `Π_v` does not
need (`continuous_localOuter`).

`Δ ∩ U` is open in the pro-`p` surface group `Δ`, so it is the geometric pro-`p` fundamental group
of a curve `C` over `L`, of genus `g_U ≥ 2`, with Jacobian `J`, and `H²(Δ ∩ U, ℚ_p(1)) ≅ ℚ_p`
(`finrank_H2_geomSub`), with `U` acting trivially (the geometric trace). Restriction is the edge
map onto `E₂^{0,2}` of the Hochschild–Serre spectral sequence of `1 → Δ ∩ U → U → G_L → 1`
(J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1),
and it is onto: the differentials leaving `E₂^{0,2}` land in `E₂^{2,1} = H²(L, V_p J)`, which is
zero by local Tate duality (NSW (7.2.6)) since `H⁰(L, V_p J) = 0` (the torsion of `J(L)` is
finite), and in `E₃^{3,0} = 0`, since `cd_p G_L = 2` (J.-P. Serre, *Galois Cohomology*, Chapter
II, §5.3). For `g = 1` the statement fails: `Δ` is abelian, its image in `Π_v` is trivial and
restriction is zero. Needs further decomposition. -/
theorem exists_resGeomTwist_ne_zero_of_isOpen (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    ∃ y, resGeomTwist p π k ι φ U y ≠ 0 := by
  sorry

/-- **The top graded piece of `H²(U, ℚ_p(1))` is a line** (draft §5, splitglobal.tex l.338–346).
In the setting of `exists_resGeomTwist_ne_zero_of_isOpen`, the image of restriction
`H²(U, ℚ_p(1)) → H²(Δ ∩ U, ℚ_p(1))` is one-dimensional: it is nonzero, and `H²(Δ ∩ U, ℚ_p(1))` is
a line (`finrank_H2_geomSub`). This is `finrank_range_resGeomTwist` without the continuity of
`ρ`. -/
theorem finrank_range_resGeomTwist_of_isOpen (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Module.finrank ℚ_[p] (LinearMap.range (resGeomTwist p π k ι φ U)) = 1 := by
  have h1 := finrank_H2_geomSub p π k ι φ hF (by omega) U hU
  have := Module.finite_of_finrank_eq_succ h1
  obtain ⟨y, hy⟩ := exists_resGeomTwist_ne_zero_of_isOpen p π k ι φ hF hg hπ hφ U hU
  refine le_antisymm ((Submodule.finrank_le _).trans h1.le) ?_
  refine Nat.one_le_iff_ne_zero.mpr fun h ↦ hy ?_
  rw [Submodule.finrank_eq_zero] at h
  exact (Submodule.eq_bot_iff _).mp h _ (LinearMap.mem_range_self _ y)

/-- **Inflation to an open subgroup of `Π_v` is injective in degree two** (draft §5, splitglobal.tex
l.338–346, "in each summand the two outside graded pieces are one-dimensional"). In the setting
of `exists_resGeomTwist_ne_zero_of_isOpen`, inflation `H²(L, ℚ_p(1)) → H²(U, ℚ_p(1))` along
`U → G_L` is injective.

In the Hochschild–Serre spectral sequence of `1 → Δ ∩ U → U → G_L → 1` (J. Neukirch,
A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1, and the five-term
sequence `Foundations/HochschildSerre.lean` at finite levels) the kernel of inflation in degree
two is the image of the transgression `E₂^{0,1} → E₂^{2,0}`, and
`E₂^{0,1} = H⁰(L, H¹(Δ ∩ U, ℚ_p(1))) = H⁰(L, V_p J) = 0`, since the torsion of `J(L)` is finite
(`Standard.subsingleton_tateRep_H0`). Needs further decomposition. -/
theorem injective_inflTwist (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Function.Injective (inflTwist p π k ι φ U) := by
  sorry

/-- **The bottom graded piece of `H²(U, ℚ_p(1))` is a line** (draft §5, splitglobal.tex
l.338–346). In the setting of `exists_resGeomTwist_ne_zero_of_isOpen`, the image of inflation
`H²(L, ℚ_p(1)) → H²(U, ℚ_p(1))` is one-dimensional: inflation is injective
(`injective_inflTwist`) and `H²(L, ℚ_p(1))` is a line (`finrank_H2_twistSub`). -/
theorem finrank_range_inflTwist (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Module.finrank ℚ_[p] (LinearMap.range (inflTwist p π k ι φ U)) = 1 := by
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ))
    (isTopologicallyFinitelyGenerated_geomProP K F p
      (isTopologicallyFinitelyGenerated_ker_pi1Res hF))
    (continuous_localOuter p π k ι hF hπ)
  rw [LinearMap.finrank_range_of_inj (injective_inflTwist p π k ι φ hF hg hπ hφ U hU)]
  exact finrank_H2_twistSub (p := p) (k := k) (ι := ι) (φ := φ) (ℓ := p) hφ _
    (isOpen_imageSub p π k ι U hU)

/-- **The middle graded piece of `H²(U, ℚ_p(1))`** (draft §5, splitglobal.tex l.338–346 and
l.372–374, "The middle piece is `H¹(L_{j,w}, V_p J_n)`", "The local Euler characteristic formula
gives dimension `2 dim(J_n) [L_{j,w} : ℚ_p]`"). In the setting of
`exists_resGeomTwist_ne_zero_of_isOpen`, the quotient `F¹/F²` of the kernel of restriction to
`Δ ∩ U` by the image of inflation from `G_L` has dimension `2 g_U [L : ℚ_p]`, where
`g_U = 1 + (g − 1)[Δ : Δ ∩ U]` (Riemann–Hurwitz for the étale cover with group `Δ ∩ U`) and
`[L : ℚ_p] = [G_k : G_L][k : ℚ_p]`.

The Hochschild–Serre edge map `F¹ → H¹(L, H¹(Δ ∩ U, ℚ_p(1)))` (NSW, Theorem 2.4.1;
`Foundations/HochschildSerreEdge.lean` at finite levels) has kernel `F²` and is onto, since
`E₂^{3,0} = H³(L, ℚ_p(1)) = 0` (`cd_p G_L = 2`). The Weil pairing identifies
`H¹(Δ ∩ U, ℚ_p(1)) = Hom(V_p J, ℚ_p(1))` with `V_p J`, a representation of dimension `2 g_U`, and
`H⁰(L, V_p J) = H²(L, V_p J) = 0` (finite local torsion, local Tate duality NSW (7.2.6)). So by
the local Euler characteristic formula (NSW (7.3.1); `Standard.card_continuousCohomology_one_padic`
at finite levels) `dim H¹(L, V_p J) = 2 g_U [L : ℚ_p]`. Needs further decomposition. -/
theorem finrank_ker_resGeomTwist_quotient (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Module.finrank ℚ_[p] (LinearMap.ker (resGeomTwist p π k ι φ U) ⧸
      (LinearMap.range (inflTwist p π k ι φ U)).comap
        (LinearMap.ker (resGeomTwist p π k ι φ U)).subtype) =
      2 * ((1 + (genus K F - 1) * (U.comap (OuterPullback.incl _)).index) *
        (U.map (OuterPullback.proj _)).index * Module.finrank ℚ_[p] k) := by
  sorry

end Local

end SectionConjecture
