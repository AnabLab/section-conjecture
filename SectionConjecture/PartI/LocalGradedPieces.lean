import SectionConjecture.PartI.LocalPairing
import SectionConjecture.PartI.LocalGradedMiddle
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
* `injective_inflTwist`, `finrank_range_inflTwist`: the bottom piece `F²` is a line, from
  `cup_inflTwist_ne_zero`, `exists_resGeomTwist_ne_zero` and `finrank_H2_twistSub`, without
  continuity of `ρ`. The top piece is `finrank_range_resGeomTwist`.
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

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Inflation to an open subgroup of `Π_v` is injective in degree two** (draft §5, splitglobal.tex
l.338–346). Let `F/K` be the function field of a curve of genus `g ≥ 2`, `k` a finite extension
of `ℚ_p` over `K`, `φ` the cyclotomic character of `G_k`, and `U` an open subgroup of `Π_v`, with
image `G_L` in `G_k`. Then inflation `H²(L, ℚ_p(1)) → H²(U, ℚ_p(1))` along `U → G_L` is
injective: for `u ≠ 0` and `y` restricting to a nonzero class on `Δ_U`
(`exists_resGeomTwist_ne_zero`), `y ⌣ infl u ≠ 0` (`cup_inflTwist_ne_zero`). Those results
assume `ρ` continuous; the topology on `G` does not enter `Π_v` or the maps here, so they are
applied with the discrete topology on `G`. -/
theorem injective_inflTwist (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Function.Injective (inflTwist p π k ι φ U) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hρ : Continuous ρ := continuous_of_discreteTopology
  obtain ⟨y, hy⟩ := exists_resGeomTwist_ne_zero p π k ι φ p hF hg hρ hπ hφ U hU
  intro u v huv
  by_contra hne
  have hn := (cup_inflTwist_ne_zero p π k ι φ p hF hg hρ hπ hφ U hU
    (u - v) (sub_ne_zero.mpr hne) y hy).1
  apply hn
  rw [map_sub, huv, sub_self, map_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The bottom graded piece of `H²(U, ℚ_p(1))` is a line** (draft §5, splitglobal.tex
l.338–346). In the setting of `injective_inflTwist`, the image of inflation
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
gives dimension `2 dim(J_n) [L_{j,w} : ℚ_p]`"). Let `F/K` be the function field of a curve of
genus `g ≥ 2`, `k` a finite extension of `ℚ_p` over `K`, `φ` the cyclotomic character of `G_k`,
and `U` an open subgroup of `Π_v`, with image `G_L` in `G_k`. The quotient `F¹/F²` of the kernel
of restriction to `Δ ∩ U` by the image of inflation from `G_L` has dimension `2 g_U [L : ℚ_p]`,
where `g_U = 1 + (g − 1)[Δ : Δ ∩ U]` (Riemann–Hurwitz for the étale cover with group `Δ ∩ U`)
and `[L : ℚ_p] = [G_k : G_L][k : ℚ_p]`.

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
  -- `W = H¹(Δ_U, ℚ_p(1)) ≅ V_p J` as a representation of `G_L`, with `H⁰(L, W) = H²(L, W) = 0`
  have hW := exists_H1_geomSub_selfDual p π k ι φ hF hg hπ hφ U hU
  obtain ⟨W, _, _, e, B, hWc, he, hB, hBχ⟩ := hW
  have hW0 (w : W.V) (hw : ∀ h, W.ρ h w = w) : w = 0 := by
    have h0 := eq_zero_of_forall_conjAction_H1_geomSub p π k ι φ p hF hg hπ hφ U hU (e.symm w)
      fun u α hα ↦ e.injective (by rw [he, LinearEquiv.apply_symm_apply, hw])
    simpa using congrArg e h0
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
  have hW2 := Standard.subsingleton_continuousCohomology_two_of_hom_cyclotomic_eq_zero p k p _ hH W
    hWc h0
  -- `F¹/F² ≅ E₂^{1,1} = H¹(L, W)` (Hochschild–Serre, `cd_p G_L = 2`)
  have hE := Standard.nonempty_linearEquiv_ker_restriction_quotient (projOpen p π k ι U)
    (surjective_projOpen p π k ι U) (inclOpen p π k ι U) (injective_inclOpen p π k ι hF hg U)
    (range_inclOpen_eq_ker_projOpen p π k ι U) p
    (fun A _ _ _ _ _ _ _ _ b ↦ finite_continuousCohomology_geomProP_of_isOpen hF (by omega) p _
      hV A b)
    (fun C _ _ _ _ _ _ _ _ a ↦ finite_continuousCohomology_absoluteGaloisGroup_of_isOpen p k _ hH
      C a)
    (cohomologicalDimensionLE_absoluteGaloisGroup_of_isClosed p k p _
      ((imageSub p π k ι U).isClosed_of_isOpen hH))
    (twistOpen p π k ι φ U 1) (continuous_twistOpen p π k ι φ hφ U)
    (twistSub p k φ (imageSub p π k ι U) 1) (twistInflCoeff p π k ι φ U) (fun _ _ h ↦ h)
    (fun m _ ↦ ⟨m, rfl⟩) W hWc e he
  obtain ⟨E⟩ := hE
  -- the local Euler characteristic formula, and `dim W = 2 g_U`
  refine (E.finrank_eq : _).trans ?_
  rw [finrank_continuousCohomology_one_eq_of_isOpen p k _ hH W hWc,
    finrank_continuousCohomology_zero_eq_zero W hW0, Module.finrank_zero_of_subsingleton
      (M := continuousCohomology 2 W), ← e.finrank_eq,
    finrank_H1_geomSub p π k ι φ hF (by omega) U hU]
  ring

end Local

end SectionConjecture
