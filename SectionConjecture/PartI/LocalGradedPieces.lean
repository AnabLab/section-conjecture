import SectionConjecture.PartI.LocalPairing
import SectionConjecture.PartI.GeometricCohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialGroup

/-!
# The graded pieces of `H²(U, ℚ_p(1))` on an open subgroup of `Π_v`

Inputs for `finrank_H2_ratTwist_of_isOpen` and `finrank_range_resGeom_eq_card`
(`GlobalImageLocal.lean`, draft §5, splitglobal.tex l.331–346 and l.372–374). Let `U` be an open
subgroup of the local group `Π_v` at a finite extension `k` of `ℚ_p`, with image `G_L` in `G_k`
and geometric part `Δ_U = Δ ∩ U`. The Hochschild–Serre filtration of `H²(U, ℚ_p(1))` along
`1 → Δ_U → U → G_L → 1` has three graded pieces, `H²(L, ℚ_p(1))`, `H¹(L, V_p J)` and
`H⁰(L, H²(Δ_U, ℚ_p(1))) = ℚ_p`, where `J` is the Jacobian of the curve over `L` with geometric
group `Δ_U`. Here `F¹` is the kernel of restriction to `Δ_U` (`resGeomH2Sub`) and `F²` is the
image of inflation from `G_L` (`inflH2Sub`).

* `finrank_range_resGeomH2Sub` (`sorry`): the top piece `H²/F¹` is a line.
* `finrank_range_inflH2Sub` (`sorry`): the bottom piece `F²` is a line.
* `range_inflH2Sub_le_ker`: `F² ⊆ F¹`.
* `finrank_ker_resGeomH2Sub_quotient` (`sorry`): the middle piece `F¹/F²` has dimension
  `2 g_U [L : ℚ_p]`.
* `finrank_range_resGeom_ratPermRep_eq_finsum` (`sorry`): Shapiro's lemma for the restriction
  `H²(Π_v, ℚ_p[Γ/P](1)) → H²(Δ, ℚ_p[Γ/P](1))`: its rank is the sum over the orbits of `Π_v` on
  `Γ/P` of the ranks of the restrictions on the stabilizers.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

section Subgroup

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] (ρ : G →* ContinuousOut D)

/-- The inclusion `Δ ∩ U → U` of the geometric part of a subgroup `U` of `Π`, where
`Δ ∩ U = incl⁻¹(U)`. -/
def OuterPullback.geomSubgroupHom (U : Subgroup (OuterPullback ρ)) :
    U.comap (OuterPullback.incl ρ) →ₜ* U where
  toMonoidHom := ((OuterPullback.incl ρ).comp (U.comap (OuterPullback.incl ρ)).subtype).codRestrict
    U fun d ↦ d.2
  continuous_toFun :=
    ((OuterPullback.continuous_incl ρ).comp continuous_subtype_val).subtype_mk _

/-- The projection `U → proj(U)` of a subgroup `U` of `Π` onto its image in `G`. -/
def OuterPullback.projSubgroupHom (U : Subgroup (OuterPullback ρ)) :
    U →ₜ* U.map (OuterPullback.proj ρ) where
  toMonoidHom := (OuterPullback.proj ρ).subgroupMap U
  continuous_toFun :=
    ((OuterPullback.continuous_proj ρ).comp continuous_subtype_val).subtype_mk _

end Subgroup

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
  {ρ : G →* ContinuousOut (GeomProP K F p)} (χ : G →* ℤ_[p]ˣ)
  (π : GK K F →* G)
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- `ℚ_p(1)` as a representation of a subgroup `V` of `G_k`: the character `χ` along
`G_k → G_K → G`. For `V = G_L` and `χ ∘ π` cyclotomic this is `ℚ_p(1)` over `L`. -/
abbrev ratTwistRepBase (V : Subgroup (Field.absoluteGaloisGroup k)) : TopRep ℚ_[p] V :=
  twistRep (((ratChar p χ) ^ 1).comp ((π.comp (Standard.decompHom ι).toMonoidHom).comp V.subtype))
    (trivialRep ℚ_[p] ℚ_[p] V)

/-- The identity of `ℚ_p(1)`, as a map of representations of `U` along `U → G_L`. -/
def inflCoeffSub (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ)))) :
    TopRep.res (OuterPullback.projSubgroupHom _ U)
        (ratTwistRepBase p χ π k ι (U.map (OuterPullback.proj _))) ⟶
      TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
      isIntertwining' := fun _ ↦ rfl }

/-- **Inflation** `H²(G_L, ℚ_p(1)) → H²(U, ℚ_p(1))` along `U → G_L`, for a subgroup `U` of `Π_v`
with image `G_L` in `G_k`. Its image is the bottom step `F²` of the Hochschild–Serre
filtration. -/
abbrev inflH2Sub (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ)))) :
    continuousCohomology 2 (ratTwistRepBase p χ π k ι (U.map (OuterPullback.proj _))) ⟶
      continuousCohomology 2
        (TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1)) :=
  ContinuousCohomology.map (OuterPullback.projSubgroupHom _ U) (inflCoeffSub p χ π k ι U) 2

/-- **Restriction** `H²(U, ℚ_p(1)) → H²(Δ ∩ U, ℚ_p(1))` to the geometric part of a subgroup `U`
of `Π_v`. Its kernel is the step `F¹` of the Hochschild–Serre filtration. -/
abbrev resGeomH2Sub (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ)))) :
    continuousCohomology 2
        (TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1)) ⟶
      continuousCohomology 2 (TopRep.res (OuterPullback.geomSubgroupHom _ U).toMonoidHom
        (TopRep.res ((localToGlobal (ρ := ρ) p π k ι).comp U.subtype) (ratTwistRep p χ 1))) :=
  ContinuousCohomology.map (OuterPullback.geomSubgroupHom _ U) (𝟙 _) 2

omit [NumberField K] [CharZero F] [TopologicalSpace G] [IsTopologicalGroup G] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- **The bottom piece lies in the kernel of restriction**: `F² ⊆ F¹`. The composite
`Δ ∩ U → U → G_L` is trivial, so restriction after inflation factors through the cohomology of
the trivial group. -/
theorem range_inflH2Sub_le_ker (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ)))) :
    LinearMap.range (inflH2Sub p χ π k ι U).hom.toLinearMap ≤
      LinearMap.ker (resGeomH2Sub p χ π k ι U).hom.toLinearMap := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  have h := congrArg (fun F ↦ F.hom x) (ContinuousCohomology.map_comp
    (OuterPullback.projSubgroupHom _ U) (OuterPullback.geomSubgroupHom _ U)
    (inflCoeffSub p χ π k ι U) (𝟙 _) 2)
  change (ContinuousCohomology.map (OuterPullback.projSubgroupHom _ U)
    (inflCoeffSub p χ π k ι U) 2 ≫ ContinuousCohomology.map (OuterPullback.geomSubgroupHom _ U)
      (𝟙 _) 2).hom x = 0
  rw [← h]
  refine ContinuousCohomology.map_succ_apply_eq_zero_of_eq_comp _ (1 : PUnit →ₜ* _) 1 ?_ _ 1 x
  ext d
  rfl

/-- **The top graded piece of `H²(U, ℚ_p(1))` is a line** (draft §5, splitglobal.tex l.338–346,
"in each summand the two outside graded pieces are one-dimensional"). Let `F/K` be the function
field of a curve of genus `g ≥ 2`, `k` a finite extension of `ℚ_p` over `K`, and `U` an open
subgroup of the local group `Π_v`, with image `G_L` in `G_k`. Then the image of restriction
`H²(U, ℚ_p(1)) → H²(Δ ∩ U, ℚ_p(1))` is one-dimensional.

`Δ ∩ U` is open in the pro-`p` surface group `Δ`, so it is the geometric pro-`p` fundamental group
of a curve `C` over `L`, of genus `g_U ≥ 2`, with Jacobian `J`. It is a Demushkin group with
`H²(Δ ∩ U, ℤ/p^m) ≅ ℤ/p^m` (`GeomKernelFinite.lean`), so `H²(Δ ∩ U, ℚ_p(1)) ≅ ℚ_p`, with `U`
acting trivially (the geometric trace). Restriction lands in the `U`-invariants and is onto them:
in the Hochschild–Serre spectral sequence of `1 → Δ ∩ U → U → G_L → 1` (J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 2.4.1) the differentials leaving
`E₂^{0,2}` land in `E₂^{2,1} = H²(L, V_p J)`, which is zero by local Tate duality (NSW (7.2.6))
since `H⁰(L, V_p J) = 0` (the torsion of `J(L)` is finite), and in `E₃^{3,0} = 0`, since
`cd_p G_L = 2` (J.-P. Serre, *Galois Cohomology*, Chapter II, §5.3). For `g = 1` the statement
fails: `Δ` is abelian, its image in `Π_v` is trivial and restriction is zero. Needs further
decomposition. -/
theorem finrank_range_resGeomH2Sub (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Module.finrank ℚ_[p] (LinearMap.range (resGeomH2Sub p χ π k ι U).hom.toLinearMap) = 1 := by
  sorry

/-- **The bottom graded piece of `H²(U, ℚ_p(1))` is a line** (draft §5, splitglobal.tex
l.338–346, "in each summand the two outside graded pieces are one-dimensional"). In the setting
of `finrank_range_resGeomH2Sub`, the image of inflation `H²(L, ℚ_p(1)) → H²(U, ℚ_p(1))` along
`U → G_L` is one-dimensional.

`H²(L, ℚ_p(1)) ≅ ℚ_p` by the local invariant (`H²(L, μ_{p^m}) ≅ ℤ/p^m`, `Standard.inv`;
`Standard.cycloInv` and `Standard.eq_zero_of_forall_cycloInv_eq_zero` in
`Standard/TateDuality.lean`). Inflation is injective: in the Hochschild–Serre spectral sequence
(NSW, Theorem 2.4.1, and the five-term sequence `Foundations/HochschildSerre.lean` at finite
levels) its kernel is the image of the transgression `E₂^{0,1} → E₂^{2,0}`, and
`E₂^{0,1} = H⁰(L, H¹(Δ ∩ U, ℚ_p(1))) = H⁰(L, V_p J) = 0`, since the torsion of `J(L)` is finite
(`Standard.subsingleton_tateRep_H0`). Needs further decomposition. -/
theorem finrank_range_inflH2Sub (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Module.finrank ℚ_[p] (LinearMap.range (inflH2Sub p χ π k ι U).hom.toLinearMap) = 1 := by
  sorry

/-- **The middle graded piece of `H²(U, ℚ_p(1))`** (draft §5, splitglobal.tex l.338–346 and
l.372–374, "The middle piece is `H¹(L_{j,w}, V_p J_n)`", "The local Euler characteristic formula
gives dimension `2 dim(J_n) [L_{j,w} : ℚ_p]`"). In the setting of `finrank_range_resGeomH2Sub`,
the quotient `F¹/F²` of the kernel of restriction to `Δ ∩ U` by the image of inflation from `G_L`
has dimension `2 g_U [L : ℚ_p]`, where `g_U = 1 + (g − 1)[Δ : Δ ∩ U]` (Riemann–Hurwitz for the
étale cover with group `Δ ∩ U`) and `[L : ℚ_p] = [G_k : G_L][k : ℚ_p]`.

The Hochschild–Serre edge map `F¹ → H¹(L, H¹(Δ ∩ U, ℚ_p(1)))` (NSW, Theorem 2.4.1;
`Foundations/HochschildSerreEdge.lean` at finite levels) has kernel `F²` and is onto, since
`E₂^{3,0} = H³(L, ℚ_p(1)) = 0` (`cd_p G_L = 2`). The Weil pairing identifies
`H¹(Δ ∩ U, ℚ_p(1)) = Hom(V_p J, ℚ_p(1))` with `V_p J`, a representation of dimension `2 g_U`, and
`H⁰(L, V_p J) = H²(L, V_p J) = 0` (finite local torsion, local Tate duality NSW (7.2.6)). So by
the local Euler characteristic formula (NSW (7.3.1); `Standard.card_continuousCohomology_one_padic`
at finite levels) `dim H¹(L, V_p J) = 2 g_U [L : ℚ_p]`. Needs further decomposition. -/
theorem finrank_ker_resGeomH2Sub_quotient (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    Module.finrank ℚ_[p] (LinearMap.ker (resGeomH2Sub p χ π k ι U).hom.toLinearMap ⧸
      (LinearMap.range (inflH2Sub p χ π k ι U).hom.toLinearMap).comap
        (LinearMap.ker (resGeomH2Sub p χ π k ι U).hom.toLinearMap).subtype) =
      2 * ((1 + (genus K F - 1) * (U.comap (OuterPullback.incl _)).index) *
        (U.map (OuterPullback.proj _)).index * Module.finrank ℚ_[p] k) := by
  sorry

/-- **Shapiro's lemma for restriction to `Δ`** (draft §5, splitglobal.tex l.320–324 and
l.338–346). Let `P ≤ Γ` be open of finite index, and suppose that restriction
`H²(U, ℚ_p(1)) → H²(Δ ∩ U, ℚ_p(1))` has finite rank on every open subgroup `U` of `Π_v`. Then the
rank of restriction `H²(Π_v, ℚ_p[Γ/P](1)) → H²(Δ, ℚ_p[Γ/P](1))` is the sum over the orbits of
`Π_v` on `Γ/P` of the ranks of restriction on the stabilizers `U_x` of representatives `x`.

`ℚ_p[Γ/P](1)` is the sum over the orbits `Π_v x` of `ℚ_p[Π_v/U_x](1)`, induced from `ℚ_p(1)` on
`U_x`, and Shapiro's lemma (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*,
2nd ed., Prop. 1.6.4) gives `H²(Π_v, ℚ_p[Π_v/U_x](1)) ≅ H²(U_x, ℚ_p(1))`. As a `Δ`-module,
`ℚ_p[Π_v/U_x](1)` is the sum over the double cosets `Δ g U_x` of the modules induced from
`Δ ∩ g U_x g⁻¹` (Mackey's formula, K. S. Brown, *Cohomology of Groups*, III.5.6), and through
Shapiro's lemma for `Δ` the component of restriction at `g` is restriction to `Δ ∩ U_x` followed
by conjugation by `g`, an isomorphism `H²(Δ ∩ U_x) ≅ H²(Δ ∩ g U_x g⁻¹)`. So the kernel of
restriction on the summand of `x` is the kernel of restriction from `U_x` to `Δ ∩ U_x`, and the
ranks add up over the orbits. -/
theorem finrank_range_resGeom_ratPermRep_eq_finsum (s : AbelianSplitting ρ)
    (hF : IsCurveFunctionField K F) (hρ : Continuous ρ) (hπc : Continuous π)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (P : Subgroup (Gamma ρ)) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)]
    (hfin : ∀ U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))),
      IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ)))) →
        FiniteDimensional ℚ_[p] (LinearMap.range (resGeomH2Sub p χ π k ι U).hom.toLinearMap)) :
    Module.finrank ℚ_[p] (LinearMap.range
      (ContinuousCohomology.map (OuterPullback.inclHom (localOuter p π k ι (ρ := ρ)))
        (X := TopRep.res (localToGlobal (ρ := ρ) p π k ι) (ratPermRep p s χ P)) (𝟙 _)
        2).hom.toLinearMap) =
      ∑ᶠ O : MulAction.orbitRel.Quotient
          ((AbelianSplitting.toGammaHom ρ s).comp (localToGlobal (ρ := ρ) p π k ι)).range
          (Gamma ρ ⧸ P),
        Module.finrank ℚ_[p] (LinearMap.range (resGeomH2Sub p χ π k ι
          ((MulAction.stabilizer (Gamma ρ) (Quotient.out O)).comap
            ((AbelianSplitting.toGammaHom ρ s).comp
              (localToGlobal (ρ := ρ) p π k ι)))).hom.toLinearMap) := by
  sorry

end Local

end SectionConjecture
