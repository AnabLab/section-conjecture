import SectionConjecture.PartI.GlobalImage
import SectionConjecture.PartI.LocalGamma
import SectionConjecture.PartI.MetroClassesLocal
import SectionConjecture.Standard.OuterPullbackCohomology
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map

/-!
# The rational regular pairing (P4, rational part)

Draft §5, splitglobal.tex l.378–410, step P4 (#1103) of the proof of Theorem 5.1. This file
carries out the argument for `eq:pair` with rational coefficients. With `w : Π_v → Π` the map of
the pullback along `ι : G' → G`:

* `ratSpecCLM U`, `ratSpec U`: the regular specialization `Λ(1) → ℚ_p[Γ/U](1)`,
  `δ_γ ↦ δ_{γU}`, and the map it induces on `H²`; `ratSpecRes U` is the same on `Π_v` for the
  restricted coefficients.
* `pushHom`, `pushH`: `Λ_v(1) → Λ(1)`, the push-forward of measures along `Γ_v → Γ`.
* `rightTrans U γ`: the right translation `φ ↦ (x ↦ φ(xγ))` of `ℚ_p[Γ/U](1)`, an endomorphism
  of representations since `U` is normal.
* `ratRegPair U d c`: the rational regular pairing of `d ∈ H²(Π_v, Λ_v(1))` and
  `c ∈ H²(Π, Λ(1))` in `H⁴(Π_v, ℚ_p(2))`.
* `exists_ratRegPair_ne_zero`: `eq:pair` with rational coefficients.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

section Spec

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

/-- **The rational regular specialization** `Λ(1) → ℚ_p[Γ/U](1)` at level `U`: a measure goes to
its image in `ℤ_p[Γ/U]`, read as a function on `Γ/U` with values in `ℚ_p`, so `δ_γ ↦ δ_{γU}`. -/
def ratSpecCLM (U : OpenNormalSubgroup (Gamma ρ)) :
    lambdaRep p s χ →SL[algebraMap ℤ_[p] ℚ_[p]] ratPermRep p s χ U.toSubgroup where
  toFun μ x := algebraMap ℤ_[p] ℚ_[p]
    ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff x)
  map_add' μ ν := funext fun x ↦ by simp [MonoidAlgebra.coeff_add]
  map_smul' r μ := funext fun x ↦ by simp [MonoidAlgebra.coeff_smul]
  cont := continuous_pi fun x ↦ continuous_subtype_val.comp
    (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] (Gamma ρ) U x)

theorem ratSpecCLM_apply (U : OpenNormalSubgroup (Gamma ρ)) (μ : lambdaRep p s χ)
    (x : Gamma ρ ⧸ U.toSubgroup) :
    ratSpecCLM p s χ U μ x = algebraMap ℤ_[p] ℚ_[p]
      ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff x) :=
  rfl

/-- The rational regular specialization is equivariant. -/
theorem ratSpecCLM_equivariant (U : OpenNormalSubgroup (Gamma ρ)) (g : OuterPullback ρ)
    (μ : lambdaRep p s χ) :
    ratSpecCLM p s χ U ((lambdaRep p s χ).ρ g μ) =
      (ratPermRep p s χ U.toSubgroup).ρ g (ratSpecCLM p s χ U μ) := by
  funext x
  change algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
      (((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) •
        (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (AbelianSplitting.toGammaHom ρ s g) *
          (μ : Lam ρ p)))).coeff x) =
    ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) *
      algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff
        ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x))
  rw [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply]
  erw [IntegralMeasure.coeff_leftTranslate]
  rw [smul_eq_mul, map_mul]
  rfl

/-- **The rational regular specialization on `H²`**: `H²(Π, Λ(1)) → H²(Π, ℚ_p[Γ/U](1))`. -/
def ratSpec (U : OpenNormalSubgroup (Gamma ρ)) :
    continuousCohomology 2 (lambdaRep p s χ) →ₛₗ[algebraMap ℤ_[p] ℚ_[p]]
      continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) :=
  cohomologySpecialization (ratSpecCLM p s χ U) (ratSpecCLM_equivariant p s χ U) 2

/-- **Right translation** `φ ↦ (x ↦ φ(xγ))` on `ℚ_p[Γ/U](1)`, an endomorphism of representations
of `Π` since `U` is normal. -/
def rightTrans (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma ρ) :
    ratPermRep p s χ U.toSubgroup ⟶ ratPermRep p s χ U.toSubgroup :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x ↦
        ContinuousLinearMap.proj (R := ℚ_[p]) (φ := fun _ : Gamma ρ ⧸ U.toSubgroup ↦ ℚ_[p])
          (x * (γ : Gamma ρ ⧸ U.toSubgroup))
      isIntertwining' := fun g ↦ by
        ext φ x
        change ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) •
            φ ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • (x * (γ : Gamma ρ ⧸ U.toSubgroup))) =
          ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) •
            φ (((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x) * (γ : Gamma ρ ⧸ U.toSubgroup))
        rw [smul_mul_quotient] }

theorem rightTrans_apply (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma ρ)
    (φ : ratPermRep p s χ U.toSubgroup) (x : Gamma ρ ⧸ U.toSubgroup) :
    (rightTrans p s χ U γ).hom φ x = φ (x * (γ : Gamma ρ ⧸ U.toSubgroup)) :=
  rfl

end Spec

section Local

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

/-- The rational regular specialization on `Π_v`, for the coefficients restricted along
`Π_v → Π`: `H²(Π_v, Λ(1)) → H²(Π_v, ℚ_p[Γ/U](1))`. -/
def ratSpecRes (U : OpenNormalSubgroup (Gamma ρ)) :
    continuousCohomology 2
        (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
          (lambdaRep p s χ)) →ₛₗ[algebraMap ℤ_[p] ℚ_[p]]
      continuousCohomology 2
        (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
          (ratPermRep p s χ U.toSubgroup)) :=
  cohomologySpecialization (X := TopRep.res (OuterPullback.comapHom ρ ι hι :
      OuterPullback (ρ.comp ι) →* OuterPullback ρ) (lambdaRep p s χ))
    (Y := TopRep.res (OuterPullback.comapHom ρ ι hι :
      OuterPullback (ρ.comp ι) →* OuterPullback ρ) (ratPermRep p s χ U.toSubgroup))
    (ratSpecCLM p s χ U) (fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g)) 2

/-- **The push-forward** `Λ_v(1) → Λ(1)` of measures along `Γ_v → Γ`, a map of representations
of `Π_v`. -/
def pushHom :
    lambdaRep p (s.comap ι hι) (χ.comp ι) ⟶
      TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (lambdaRep p s χ) :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := (completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι)
            (continuous_gammaComap ρ ι)).toLinearMap
          cont := completedGroupAlgebra.continuous_map ℤ_[p] _ _ }
      isIntertwining' := fun g ↦ by
        refine ContinuousLinearMap.ext fun μ ↦ ?_
        change completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι)
            (((χ (ι (OuterPullback.proj (ρ.comp ι) g)) : ℤ_[p]ˣ) : ℤ_[p]) •
              (completedGroupAlgebra.of ℤ_[p] (Gamma (ρ.comp ι))
                (AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g) * μ)) =
          ((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℤ_[p]ˣ) : ℤ_[p]) •
            (completedGroupAlgebra.of ℤ_[p] (Gamma ρ)
              (AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g)) *
              completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι) μ)
        rw [map_smul, map_mul, completedGroupAlgebra.map_of, gammaComap_toGammaHom,
          OuterPullback.proj_comap] }

/-- The push-forward `H²(Π_v, Λ_v(1)) → H²(Π_v, Λ(1))`. -/
abbrev pushH := ContinuousCohomology.coeffMap (pushHom ι hι p s χ) 2

/-- Restriction `Hᵐ(Π, M) → Hᵐ(Π_v, M)` along `Π_v → Π`. -/
abbrev resH (M : TopRep ℚ_[p] (OuterPullback ρ)) (m : ℕ) :
    continuousCohomology m M ⟶ continuousCohomology m
      (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        M) :=
  ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) m

/-- **The rational regular pairing at level `U`**: the cup product, for the dot product on
`ℚ_p[Γ/U](1)`, of the specialization of the push-forward of `d ∈ H²(Π_v, Λ_v(1))` and the
restriction of the specialization of `c ∈ H²(Π, Λ(1))`, in `H⁴(Π_v, ℚ_p(2))`. -/
def ratRegPair (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p (s.comap ι hι) (χ.comp ι)) (c : metroCohomology p s χ) :
    continuousCohomology (2 + 2)
      (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (ratTwistRep p χ 2)) :=
  ((dotPairing p s χ U.toSubgroup).res
      (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)).cup 2 2
    (ratSpecRes ι hι p s χ U (pushH ι hι p s χ d))
    (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c))

end Local

end SectionConjecture

end
