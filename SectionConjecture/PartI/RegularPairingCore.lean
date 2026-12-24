import SectionConjecture.PartI.GlobalImage
import SectionConjecture.PartI.LocalGamma
import SectionConjecture.PartI.MetroClassesLocal
import SectionConjecture.Standard.GeometricPi1Generators
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import SectionConjecture.PartI.MeasurePushforward
import SectionConjecture.PartI.RegularPairingLinear
import SectionConjecture.PartI.CohomologySpecialization

/-!
# The rational regular pairing (P4, rational part)

Draft §5, splitglobal.tex l.378–410, step P4 (#1103) of the proof of Theorem 5.1. This file
sets up the maps of the argument for `eq:pair` with rational coefficients. With `w : Π_v → Π`
the map of the pullback along `ι : G' → G`:

* `ratSpecCLM U`, `ratSpec U`: the regular specialization `Λ(1) → ℚ_p[Γ/U](1)`,
  `δ_γ ↦ δ_{γU}`, and the map it induces on `H²`; `ratSpecRes U` is the same on `Π_v` for the
  restricted coefficients.
* `pushHom`, `pushH`: `Λ_v(1) → Λ(1)`, the push-forward of measures along `Γ_v → Γ`.
* `rightTrans U γ`: the right translation `φ ↦ (x ↦ φ(xγ))` of `ℚ_p[Γ/U](1)`, an endomorphism
  of representations since `U` is normal.
* `ratRegPair U d c`: the rational regular pairing of `d ∈ H²(Π_v, Λ_v(1))` and
  `c ∈ H²(Π, Λ(1))` in `H⁴(Π_v, ℚ_p(2))`.
* `localGalHom`: the map `G_k → G_{K,S}` of the local group.

The comparison with `lem:approx` and the assembly of `eq:pair` are in `RegularPairingApprox`.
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

omit [IsTopologicalGroup G] in
/-- The values of the rational regular specialization. -/
theorem ratSpecCLM_apply (U : OpenNormalSubgroup (Gamma ρ)) (μ : lambdaRep p s χ)
    (x : Gamma ρ ⧸ U.toSubgroup) :
    ratSpecCLM p s χ U μ x = algebraMap ℤ_[p] ℚ_[p]
      ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff x) :=
  rfl

omit [IsTopologicalGroup G] in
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

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The values of the right translation. -/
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
        (TopRep.res (OuterPullback.comap ρ ι)
          (lambdaRep p s χ)) →ₛₗ[algebraMap ℤ_[p] ℚ_[p]]
      continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ U.toSubgroup)) :=
  cohomologySpecialization (X := TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ))
    (Y := TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup))
    (ratSpecCLM p s χ U) (fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g)) 2

/-- **The push-forward** `Λ_v(1) → Λ(1)` of measures along `Γ_v → Γ`, a map of representations
of `Π_v`. -/
def pushHom :
    lambdaRep p (s.comap ι hι) (χ.comp ι) ⟶
      TopRep.res (OuterPullback.comap ρ ι)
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
      (TopRep.res (OuterPullback.comap ρ ι)
        M) :=
  ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) m

/-- **The rational regular pairing at level `U`**: the cup product, for the dot product on
`ℚ_p[Γ/U](1)`, of the specialization of the push-forward of `d ∈ H²(Π_v, Λ_v(1))` and the
restriction of the specialization of `c ∈ H²(Π, Λ(1))`, in `H⁴(Π_v, ℚ_p(2))`. -/
def ratRegPair (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p (s.comap ι hι) (χ.comp ι)) (c : metroCohomology p s χ) :
    continuousCohomology (2 + 2)
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratTwistRep p χ 2)) :=
  ((dotPairing p s χ U.toSubgroup).res
      (OuterPullback.comap ρ ι)).cup 2 2
    (ratSpecRes ι p s χ U (pushH ι hι p s χ d))
    (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c))

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- **Invariance of the dot product under right translation**: moving a right translation by `γ`
from the first factor of the rational regular pairing to the second one inverts it. -/
theorem cup_rightTrans (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma ρ)
    (a b : continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup))) :
    ((dotPairing p s χ U.toSubgroup).res
        (OuterPullback.comap ρ ι)).cup 2 2
      (ContinuousCohomology.coeffMap
        ((TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ)) 2 a) b =
    ((dotPairing p s χ U.toSubgroup).res
        (OuterPullback.comap ρ ι)).cup 2 2 a
      (ContinuousCohomology.coeffMap
        ((TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ⁻¹)) 2 b) := by
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  set f := (TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ)
  set g := (TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ⁻¹)
  have hfg : g ≫ f = 𝟙 _ := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun φ ↦ funext fun x ↦ ?_
    change (φ : Gamma ρ ⧸ U.toSubgroup → ℚ_[p])
        (x * (γ : Gamma ρ ⧸ U.toSubgroup) * ((γ⁻¹ : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup)) = φ x
    rw [QuotientGroup.mk_inv, mul_inv_cancel_right]
  have hinv : ∀ x y, (𝟙 (TopRep.res (OuterPullback.comap ρ ι) (ratTwistRep p χ 2)) :
      _ ⟶ _).hom (((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)).bil x y) =
      ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)).bil (f.hom x)
        (f.hom y) := by
    intro x y
    change ∑ z, (x : Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) z * (y : Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) z =
      ∑ z, (x : Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) (z * (γ : Gamma ρ ⧸ U.toSubgroup)) *
        (y : Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) (z * (γ : Gamma ρ ⧸ U.toSubgroup))
    exact (Fintype.sum_equiv (Equiv.mulRight (γ : Gamma ρ ⧸ U.toSubgroup)) _ _
      fun _ ↦ rfl).symm
  have key := TopPairing.cup_coeffMap
    ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι))
    ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)) f f (𝟙 _) hinv 2 2 a
    (ContinuousCohomology.coeffMap g 2 b)
  rw [ContinuousCohomology.coeffMap_id] at key
  have hb : ContinuousCohomology.coeffMap f 2 (ContinuousCohomology.coeffMap g 2 b) = b := by
    have := congrArg (fun F : continuousCohomology 2 _ ⟶ continuousCohomology 2 _ ↦ F b)
      (ContinuousCohomology.coeffMap_comp g f 2)
    simp only [hfg, ContinuousCohomology.coeffMap_id] at this
    exact this.symm
  rw [hb] at key
  exact key.symm

omit [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- **Right translation of a specialized global class** (draft §5, splitglobal.tex l.404–406):
the right translation by `γ⁻¹` of the restricted specialization of `c` is the restricted
specialization of `c · δ_γ`. -/
theorem rightTrans_resH_ratSpec (U : OpenNormalSubgroup (Gamma ρ)) (γ : Gamma ρ)
    (c : metroCohomology p s χ) :
    ContinuousCohomology.coeffMap
      ((TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ⁻¹)) 2
        (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c)) =
      resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U
        (ContinuousCohomology.coeffMap
          (rightMul p s χ (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) γ)) 2 c)) := by
  have hsq := ContinuousCohomology.map_comp_coeffMap (OuterPullback.comapHom ρ ι hι) (𝟙 _) (𝟙 _)
    (rightTrans p s χ U γ⁻¹)
    ((TopRep.resFunctor (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →*
      OuterPullback ρ)).map (rightTrans p s χ U γ⁻¹))
    (by rw [Category.comp_id, Category.id_comp]) 2
  have h1 := congrArg (fun F ↦ F (ratSpec p s χ U c)) hsq
  simp only [ConcreteCategory.comp_apply] at h1
  refine h1.trans (congrArg _ ?_)
  let F : lambdaRep p s χ →SL[algebraMap ℤ_[p] ℚ_[p]] ratPermRep p s χ U.toSubgroup :=
    (rightTrans p s χ U γ⁻¹).hom.toContinuousLinearMap.comp (ratSpecCLM p s χ U)
  refine (coeffMap_cohomologySpecialization _ _ _ F (fun _ ↦ rfl) 2 c).trans ?_
  rw [ContinuousCohomology.coeffMap_def]
  refine (cohomologySpecialization_map_id _ _ _ F (fun μ ↦ ?_) 2 c).symm
  funext x
  change algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
      ((μ : Lam ρ p) * completedGroupAlgebra.of ℤ_[p] (Gamma ρ) γ)).coeff x) =
    algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (μ : Lam ρ p)).coeff
      (x * ((γ⁻¹ : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup)))
  rw [map_mul, completedGroupAlgebra.proj_of, MonoidAlgebra.coeff_mul_single_apply, mul_one,
    QuotientGroup.mk_inv]

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- `Γ` is Hausdorff: both `T = Δ^ab` and `Aut T`, which contains `G = im(G → Aut T)`, are. -/
theorem t2Space_gamma [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) : T2Space (Gamma ρ) := by
  have := ContinuousAut.t2Space
    (isTopologicallyFinitelyGenerated_topologicalAbelianization hD)
  have := t2Space_topologicalAbelianization D
  exact (SemidirectProduct.equivProd.toHomeomorphOfIsInducing
    (Topology.IsInducing.induced _)).symm.t2Space

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G']
  [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- `Γ_v → Γ` is injective: it is the identity on `T` and an inclusion on the images. -/
theorem gammaComap_injective : Function.Injective (gammaComap ρ ι) := by
  intro a b h
  have h1 : (gammaComap ρ ι a).left = (gammaComap ρ ι b).left := congrArg _ h
  have h2 : (gammaComap ρ ι a).right = (gammaComap ρ ι b).right := congrArg _ h
  exact SemidirectProduct.ext h1 (Subgroup.inclusion_injective (tateImage_comp_le ρ ι) h2)

/-- **The push-forward `Λ(1) → Λ_v(1)` of a piece**: measures restricted to a `Γ_v`-invariant
clopen set `{P}` and pushed forward along a continuous map `f : Γ → Γ_v` with
`f(γ g) = γ f(g)`, as a map of representations of `Π_v`. -/
def orbitPushHom [CompactSpace (Gamma ρ)] [TotallyDisconnectedSpace (Gamma ρ)]
    [IsTopologicalGroup (Gamma ρ)] [IsTopologicalGroup (Gamma (ρ.comp ι))]
    (f : Gamma ρ → Gamma (ρ.comp ι)) (hf : Continuous f) (P : Gamma ρ → Prop)
    (hP : IsLocallyConstant P) (hfe : ∀ a g, f (gammaComap ρ ι a * g) = a * f g)
    (hPe : ∀ a g, P (gammaComap ρ ι a * g) ↔ P g) :
    TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ) ⟶
      lambdaRep p (s.comap ι hι) (χ.comp ι) :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := MeasurePush.push (R := ℤ_[p]) f P hf hP
          cont := MeasurePush.continuous_push hf hP }
      isIntertwining' := fun x ↦ by
        refine ContinuousLinearMap.ext fun μ ↦ ?_
        change MeasurePush.push f P hf hP
            (((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι x)) : ℤ_[p]ˣ) : ℤ_[p]) •
              (completedGroupAlgebra.of ℤ_[p] (Gamma ρ)
                (AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι x)) * μ)) =
          ((χ (ι (OuterPullback.proj (ρ.comp ι) x)) : ℤ_[p]ˣ) : ℤ_[p]) •
            (completedGroupAlgebra.of ℤ_[p] (Gamma (ρ.comp ι))
              (AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) x) *
                MeasurePush.push f P hf hP μ)
        rw [map_smul, ← gammaComap_toGammaHom (ρ := ρ) (ι := ι) s hι x,
          MeasurePush.push_of_mul hf hP _ _ (hfe _) (hPe _), OuterPullback.proj_comap] }

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G']
  [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
open scoped Classical in
/-- **The orbit decomposition at level `U`**, on coefficients: if `g U = f(g) κ(g)` for a
locally constant `κ : Γ → Γ/U`, then the mass of `μ` on a coset `x` is the sum over `c` of the
mass of the push-forward of `μ|_{κ = c}` on the translated coset `x c⁻¹`. -/
theorem coeff_proj_eq_sum_push [CompactSpace (Gamma ρ)] [TotallyDisconnectedSpace (Gamma ρ)]
    [IsTopologicalGroup (Gamma ρ)] [IsTopologicalGroup (Gamma (ρ.comp ι))]
    (U : OpenNormalSubgroup (Gamma ρ)) [Fintype (Gamma ρ ⧸ U.toSubgroup)]
    (f : Gamma ρ → Gamma (ρ.comp ι)) (hf : Continuous f)
    (κ : Gamma ρ → Gamma ρ ⧸ U.toSubgroup) (hκ : IsLocallyConstant κ)
    (hdec : ∀ g : Gamma ρ, (g : Gamma ρ ⧸ U.toSubgroup) =
      (gammaComap ρ ι (f g) : Gamma ρ ⧸ U.toSubgroup) * κ g)
    (μ : Lam ρ p) (x : Gamma ρ ⧸ U.toSubgroup) :
    (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff x =
      ∑ c, (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
        (completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι)
          (MeasurePush.push f (fun g ↦ κ g = c) hf (hκ.comp fun y ↦ y = c) μ))).coeff
            (x * c⁻¹) := by
  obtain ⟨V₀, hV₀⟩ := MeasurePush.exists_forall_isPushLevel f κ hκ hf
    (U.comap (gammaComap ρ ι) (continuous_gammaComap ρ ι))
  have hV : ∀ c, MeasurePush.IsPushLevel f (fun g ↦ κ g = c)
      (U.comap (gammaComap ρ ι) (continuous_gammaComap ρ ι)) (V₀ ⊓ U) :=
    fun c ↦ (hV₀ c).mono inf_le_left
  simp only [completedGroupAlgebra.proj_map, MeasurePush.proj_push hf _ (hV _),
    MeasurePush.pushLevel]
  rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj (inf_le_right : V₀ ⊓ U ≤ U)]
  generalize completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) (V₀ ⊓ U) μ = z
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ =>
    simp only [MonoidAlgebra.mapDomain_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      h₁, h₂, Finset.sum_add_distrib]
  | single a r =>
    induction a using QuotientGroup.induction_on with
    | H g =>
      simp only [MonoidAlgebra.mapDomain_single, MeasurePush.levelMap_single]
      rw [Finset.sum_eq_single (κ g)]
      · rw [MeasurePush.pushVec_mk (hV _) g, ite_eq_left rfl, MonoidAlgebra.smul_single,
          MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
        have key : ((gammaComap ρ ι (f g) : Gamma ρ ⧸ U.toSubgroup) = x * (κ g)⁻¹) ↔
            ((g : Gamma ρ ⧸ U.toSubgroup) = x) := by
          rw [hdec g, eq_mul_inv_iff_mul_eq]
        simp only [Finsupp.single_apply, QuotientGroup.map_mk, TauCeti.QuotientGroup.mapOfLE_mk,
          key, smul_eq_mul, mul_one]
      · intro c _ hc
        rw [MeasurePush.pushVec_mk (hV c) g, ite_eq_right (Ne.symm hc), smul_zero,
          MonoidAlgebra.mapDomain_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · simp

omit [IsTopologicalGroup G] in
/-- **The orbit decomposition** (draft §5, splitglobal.tex l.386–404): the specialization at
level `U` of a class in `H²(Π_v, Λ(1))` is a sum of right translates of specializations of
push-forwards of classes in `H²(Π_v, Λ_v(1))`. Decompose `Γ` into the clopen preimages of the
`Γ_v`-orbits on `Γ/U`, choose continuous representatives of the left `Γ_v`-orbits in each of
them, and push the restricted measures forward to `Γ_v`. -/
theorem ratSpecRes_mem_span [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G] [CompactSpace G']
    [T2Space G'] (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ))
    (x : continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (lambdaRep p s χ))) :
    ratSpecRes ι p s χ U x ∈ Submodule.span ℚ_[p] (⋃ γ : Gamma ρ, Set.range fun
      d : metroCohomology p (s.comap ι hι) (χ.comp ι) ↦
        ContinuousCohomology.coeffMap
          ((TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U γ)) 2
          (ratSpecRes ι p s χ U (pushH ι hι p s χ d))) := by
  have := compactSpace_gamma ρ hρ
  have := totallyDisconnectedSpace_gamma ρ hD
  have := isTopologicalGroup_gamma ρ hD
  have := t2Space_gamma (ρ := ρ) hD
  have hρι : Continuous (ρ.comp ι) := hρ.comp hι
  have := compactSpace_gamma (ρ.comp ι) hρι
  have := isTopologicalGroup_gamma (ρ.comp ι) hD
  have hj := continuous_gammaComap ρ ι
  have hH : IsClosed ((gammaComap ρ ι).range : Set (Gamma ρ)) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hj).isClosed
  obtain ⟨w, r, hw, hr, hwr, hwh, hrh, -⟩ :=
    exists_continuous_rightCosetFactorization (gammaComap ρ ι).range hH
  let E := MonoidHom.ofInjective (gammaComap_injective (ρ := ρ) ι)
  have hE : Continuous E := hj.subtype_mk _
  have hEs : Continuous E.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) hE
  let f : Gamma ρ → Gamma (ρ.comp ι) := fun g ↦ E.symm (w g)
  have hf : Continuous f := hEs.comp hw
  have hjf : ∀ g, gammaComap ρ ι (f g) = w g := fun g ↦
    congrArg Subtype.val (E.apply_symm_apply (w g))
  have hfe : ∀ a g, f (gammaComap ρ ι a * g) = a * f g := fun a g ↦ by
    have h1 : w (gammaComap ρ ι a * g) = E a * w g := hwh (E a) g
    simp only [f, h1, map_mul, MulEquiv.symm_apply_apply]
  let κ : Gamma ρ → Gamma ρ ⧸ U.toSubgroup := fun g ↦ (r g : Gamma ρ ⧸ U.toSubgroup)
  have hκ : IsLocallyConstant κ :=
    (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hr)
  have hκe : ∀ a g, κ (gammaComap ρ ι a * g) = κ g := fun a g ↦
    congrArg (fun y : Gamma ρ ↦ (y : Gamma ρ ⧸ U.toSubgroup)) (hrh (E a) g)
  have hdec : ∀ g : Gamma ρ, (g : Gamma ρ ⧸ U.toSubgroup) =
      (gammaComap ρ ι (f g) : Gamma ρ ⧸ U.toSubgroup) * κ g := fun g ↦ by
    rw [hjf, ← QuotientGroup.mk_mul, hwr]
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  let Gc : Gamma ρ ⧸ U.toSubgroup → (TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ) ⟶
      lambdaRep p (s.comap ι hι) (χ.comp ι)) := fun c ↦
    orbitPushHom ι hι p s χ f hf (fun g ↦ κ g = c) (hκ.comp fun y ↦ y = c) hfe
      (fun a g ↦ by simp only [hκe])
  let γ : Gamma ρ ⧸ U.toSubgroup → Gamma ρ := fun c ↦ (c⁻¹ : Gamma ρ ⧸ U.toSubgroup).out
  let Rc : Gamma ρ ⧸ U.toSubgroup →
      (TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup) ⟶
        TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)) := fun c ↦
    (TopRep.resFunctor (OuterPullback.comap ρ ι)).map (rightTrans p s χ U (γ c))
  let F₀ : TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ) →SL[algebraMap ℤ_[p] ℚ_[p]]
      TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup) := ratSpecCLM p s χ U
  have hF₀ : ∀ g x, F₀ ((TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ)).ρ g x) =
      (TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)).ρ g (F₀ x) :=
    fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g)
  let F : Gamma ρ ⧸ U.toSubgroup → (TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ)
      →SL[algebraMap ℤ_[p] ℚ_[p]]
        TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)) := fun c ↦
    (Rc c).hom.toContinuousLinearMap.comp
      (F₀.comp (Gc c ≫ pushHom ι hι p s χ).hom.toContinuousLinearMap)
  have hF : ∀ c g x, F c ((TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ)).ρ g x) =
      (TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)).ρ g (F c x) :=
    fun c g x ↦ (congrArg (Rc c).hom ((congrArg F₀ (TopRep.hom_comm_apply
      (Gc c ≫ pushHom ι hι p s χ) g x)).trans (hF₀ g _))).trans
        (TopRep.hom_comm_apply (Rc c) g _)
  have hsum : ∀ μ, F₀ μ = ∑ c, F c μ := fun μ ↦ by
    funext y
    rw [Finset.sum_apply]
    change algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff y) =
      ∑ c, algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
        (completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι)
          (MeasurePush.push f (fun g ↦ κ g = c) hf (hκ.comp fun y ↦ y = c) μ))).coeff
            (y * ((γ c : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup)))
    simp only [γ, QuotientGroup.out_eq']
    rw [← map_sum, coeff_proj_eq_sum_push ι p U f hf κ hκ hdec μ y]
  have hterm : ∀ c, ContinuousCohomology.coeffMap (Rc c) 2
      (ratSpecRes ι p s χ U (pushH ι hι p s χ (ContinuousCohomology.coeffMap (Gc c) 2 x))) =
        cohomologySpecialization (F c) (hF c) 2 x := fun c ↦ by
    have e1 := congrArg (fun φ ↦ φ x)
      (ContinuousCohomology.coeffMap_comp (Gc c) (pushHom ι hι p s χ) 2)
    simp only [ConcreteCategory.comp_apply] at e1
    rw [← e1]
    unfold ratSpecRes
    rw [ContinuousCohomology.coeffMap_def (Gc c ≫ pushHom ι hι p s χ),
      cohomologySpecialization_map_id (Gc c ≫ pushHom ι hι p s χ) F₀ hF₀
        (F₀.comp (Gc c ≫ pushHom ι hι p s χ).hom.toContinuousLinearMap) (fun _ ↦ rfl) 2 x]
    exact coeffMap_cohomologySpecialization _ _ (Rc c) (F c) (fun _ ↦ rfl) 2 x
  have key : ratSpecRes ι p s χ U x = ∑ c, ContinuousCohomology.coeffMap (Rc c) 2
      (ratSpecRes ι p s χ U (pushH ι hι p s χ (ContinuousCohomology.coeffMap (Gc c) 2 x))) := by
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c]
    exact cohomologySpecialization_sum Finset.univ F hF F₀ hF₀ hsum 2 x
  rw [key]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.subset_span
    (Set.mem_iUnion.2 ⟨γ c, ContinuousCohomology.coeffMap (Gc c) 2 x, rfl⟩)

/-- If the rational regular pairing vanishes identically at level `U`, then so does the pairing
of the specializations of all classes in `H²(Π_v, Λ(1))` with the restricted specializations of
the global classes. -/
theorem cup_ratSpecRes_eq_zero [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G] [CompactSpace G']
    [T2Space G'] (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ))
    (h : ∀ d c, ratRegPair ι hι p s χ U d c = 0)
    (x : continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (lambdaRep p s χ))) (c : metroCohomology p s χ) :
    ((dotPairing p s χ U.toSubgroup).res
        (OuterPullback.comap ρ ι)).cup 2 2
      (ratSpecRes ι p s χ U x)
      (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c)) = 0 := by
  set B := ((dotPairing p s χ U.toSubgroup).res
    (OuterPullback.comap ρ ι)).cup 2 2
  refine (Submodule.span_le (p := LinearMap.ker (B.flip
    (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2 (ratSpec p s χ U c))))).mpr ?_
    (ratSpecRes_mem_span ι hι p s χ hD hρ U x)
  intro y hy
  obtain ⟨γ, d, rfl⟩ := Set.mem_iUnion.mp hy
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, cup_rightTrans,
    ← inv_inv γ, inv_inv γ⁻¹, rightTrans_resH_ratSpec]
  exact h d _

end Local

section Counting

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

/-- **The counting argument for `eq:pair`** (draft §5, splitglobal.tex l.378–384). At a level
`U` with `d = [Γ : U]`, suppose that the local pairing on `V = H²(Π_v, ℚ_p[Γ/U](1))` has zero
right kernel and values in a line, that the global image in `V` has dimension at least `d`, and
that the spans of the specialized classes have codimension `< d/3`, globally and locally. Then
some rational regular pairing at level `U` is nonzero. -/
theorem exists_ratRegPair_ne_zero_of_finrank [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G] [CompactSpace G']
    [T2Space G'] (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ))
    [FiniteDimensional ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)))]
    (hL1 : Module.finrank ℚ_[p] (continuousCohomology (2 + 2)
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratTwistRep p χ 2))) = 1)
    (hflip : Function.Injective (((dotPairing p s χ U.toSubgroup).res
      (OuterPullback.comap ρ ι)).cup 2 2).flip)
    [FiniteDimensional ℚ_[p] (continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U)))]
    (hW : Nat.card (Gamma ρ ⧸ U.toSubgroup) ≤ Module.finrank ℚ_[p]
      (LinearMap.range (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2).hom.toLinearMap))
    (hglob : (Module.finrank ℚ_[p] (continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) : ℝ) <
        1 / 3 * Nat.card (Gamma ρ ⧸ U.toSubgroup))
    (hloc : (Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) : ℝ) <
        1 / 3 * Nat.card (Gamma ρ ⧸ U.toSubgroup)) :
    ∃ d c, ratRegPair ι hι p s χ U d c ≠ 0 := by
  by_contra hne
  have h : ∀ d c, ratRegPair ι hι p s χ U d c = 0 := fun d c ↦
    by_contra fun h ↦ hne ⟨d, c, h⟩
  let B := ((dotPairing p s χ U.toSubgroup).res
    (OuterPullback.comap ρ ι)).cup 2 2
  let f := (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2).hom.toLinearMap
  let Aglob := Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))
  let Aloc := Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))
  have horth : ∀ a ∈ Aloc, ∀ b ∈ Aglob.map f, B a b = 0 := by
    intro a ha b hb
    refine (Submodule.span_le (p := LinearMap.ker (B.flip b))).mpr ?_ ha
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
    refine (Submodule.map_le_iff_le_comap.mpr ((Submodule.span_le
      (p := (LinearMap.ker (B (ratSpecRes ι p s χ U x))).comap f)).mpr ?_)) hb
    rintro _ ⟨c, rfl⟩
    change B (ratSpecRes ι p s χ U x) (f (ratSpec p s χ U c)) = 0
    exact cup_ratSpecRes_eq_zero ι hι p s χ hD hρ U h x c
  have hC := finrank_le_finrank_quotient_of_pairing_eq_zero hL1 B hflip Aloc (Aglob.map f) horth
  have hR := finrank_range_le_finrank_map_add f Aglob
  have hC' : Module.finrank ℚ_[p] (Aglob.map f) ≤ Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) := hC
  have hR' : Module.finrank ℚ_[p]
      (LinearMap.range (resH ι hι p (ratPermRep p s χ U.toSubgroup) 2).hom.toLinearMap) ≤
      Module.finrank ℚ_[p] (Aglob.map f) + Module.finrank ℚ_[p]
        (continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
          Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) := hR
  have hglob' : 3 * Module.finrank ℚ_[p] (continuousCohomology 2
      (ratPermRep p s χ U.toSubgroup) ⧸ Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) <
      Nat.card (Gamma ρ ⧸ U.toSubgroup) := by
    exact_mod_cast (by linarith : (3 * Module.finrank ℚ_[p] (continuousCohomology 2
      (ratPermRep p s χ U.toSubgroup) ⧸ Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) :
        ℝ) < Nat.card (Gamma ρ ⧸ U.toSubgroup))
  have hloc' : 3 * Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) <
      Nat.card (Gamma ρ ⧸ U.toSubgroup) := by
    exact_mod_cast (by linarith : (3 * Module.finrank ℚ_[p] (continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ι)
        (ratPermRep p s χ U.toSubgroup)) ⧸
      Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) : ℝ) <
        Nat.card (Gamma ρ ⧸ U.toSubgroup))
  omega

end Counting

section Origin

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

open scoped Classical in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The action of `λ ∈ Λ` on the basis vector at the origin of `ℤ_p[Γ/U]` is the image of `λ` in
`ℤ_p[Γ/U]`. -/
theorem lamAct_single_one_apply (U : OpenNormalSubgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ U.toSubgroup)]
    (μ : Lam ρ p)
    (x : Gamma ρ ⧸ U.toSubgroup) :
    lamAct p U le_rfl μ (Pi.single 1 1) x =
      (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff x := by
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  rw [lamAct_apply_apply, Finset.sum_apply, Finset.sum_eq_single x]
  · induction x using QuotientGroup.induction_on with
    | H γ =>
      rw [Pi.smul_apply, quotPermAction_mk]
      have : γ⁻¹ • (γ : Gamma ρ ⧸ U.toSubgroup) = 1 := by
        change ((γ⁻¹ * γ : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup) = 1
        rw [inv_mul_cancel, QuotientGroup.mk_one]
      rw [this, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro g _ hg
    induction g using QuotientGroup.induction_on with
    | H γ =>
      induction x using QuotientGroup.induction_on with
      | H y =>
        rw [Pi.smul_apply, quotPermAction_mk, Pi.single_eq_of_ne, smul_zero]
        intro h
        apply hg
        change ((γ⁻¹ * y : Gamma ρ) : Gamma ρ ⧸ U.toSubgroup) = ((1 : Gamma ρ) : _) at h
        rw [QuotientGroup.eq, mul_one] at h
        exact QuotientGroup.eq.mpr (by simpa using U.toSubgroup.inv_mem h)
  · intro h
    exact absurd (Finset.mem_univ x) h

end Origin

section Maps

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

/-- `ℤ_p[Γ/H](1) → ℚ_p[Γ/H](1)`, `φ ↦ φ` with values in `ℚ_p`. -/
def ratPermCLM (H : Subgroup (Gamma ρ)) :
    twistPermRep p s χ H →SL[algebraMap ℤ_[p] ℚ_[p]] ratPermRep p s χ H where
  toFun φ x := algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma ρ ⧸ H → ℤ_[p]) x)
  map_add' _ _ := funext fun _ ↦ map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := funext fun _ ↦ map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_pi fun x ↦ continuous_subtype_val.comp (continuous_apply x)

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The values of `ratPermCLM`. -/
theorem ratPermCLM_apply (H : Subgroup (Gamma ρ)) (φ : Gamma ρ ⧸ H → ℤ_[p])
    (x : Gamma ρ ⧸ H) :
    ratPermCLM p s χ H φ x = algebraMap ℤ_[p] ℚ_[p] (φ x) :=
  rfl

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- `ratPermCLM` is equivariant. -/
theorem ratPermCLM_equivariant (H : Subgroup (Gamma ρ)) (g : OuterPullback ρ)
    (φ : twistPermRep p s χ H) :
    ratPermCLM p s χ H ((twistPermRep p s χ H).ρ g φ) =
      (ratPermRep p s χ H).ρ g (ratPermCLM p s χ H φ) := by
  funext x
  change algebraMap ℤ_[p] ℚ_[p] (((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) *
      (φ : Gamma ρ ⧸ H → ℤ_[p]) ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x)) =
    ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) *
      algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma ρ ⧸ H → ℤ_[p]) ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x))
  rw [map_mul]
  rfl

/-- `ℤ_p(χ²) → ℚ_p(χ²)` on `Π_v`, with the target restricted from `Π`. -/
def ratTwistCLM :
    intTwistRep (ρ.comp ι) p (χ.comp ι) 2 →SL[algebraMap ℤ_[p] ℚ_[p]]
      TopRep.res (OuterPullback.comap ρ ι) (ratTwistRep p χ 2) where
  toFun x := algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])
  map_add' _ _ := map_add (algebraMap ℤ_[p] ℚ_[p]) _ _
  map_smul' _ _ := map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _
  cont := continuous_subtype_val

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G']
  [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- `ratTwistCLM` is equivariant. -/
theorem ratTwistCLM_equivariant (g : OuterPullback (ρ.comp ι))
    (x : intTwistRep (ρ.comp ι) p (χ.comp ι) 2) :
    ratTwistCLM ι p χ ((intTwistRep (ρ.comp ι) p (χ.comp ι) 2).ρ g x) =
      (TopRep.res (OuterPullback.comap ρ ι) (ratTwistRep p χ 2)).ρ g (ratTwistCLM ι p χ x) := by
  change algebraMap ℤ_[p] ℚ_[p] ((((χ.comp ι) ^ 2) (OuterPullback.proj (ρ.comp ι) g) : ℤ_[p]ˣ) *
      (x : ℤ_[p])) =
    (((ratChar p χ ^ 2) (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℚ_[p]ˣ) : ℚ_[p]) *
      algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])
  rw [map_mul]
  rfl

open scoped Classical in
/-- **The push-forward** `ℤ_p[Γ_v/U_v](1) → ℚ_p[Γ/U](1)` along the injection `Γ_v/U_v → Γ/U`,
`φ ↦ (x ↦ ∑_{α ↦ x} φ(α))`, a map of representations of `Π_v`. -/
def pushRat (U : OpenNormalSubgroup (Gamma ρ)) :
    twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup
      →SL[algebraMap ℤ_[p] ℚ_[p]]
      TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup) :=
  letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  { toFun := fun φ x ↦ ∑ α, if gammaComapQuot ρ ι U α = x then
        algebraMap ℤ_[p] ℚ_[p]
          ((φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p]) α) else 0
    map_add' := fun φ ψ ↦ funext fun x ↦ by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs
      · exact map_add _ _ _
      · exact (add_zero 0).symm
    map_smul' := fun r φ ↦ funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs
      · exact map_mul _ _ _
      · exact (mul_zero _).symm
    cont := continuous_pi fun x ↦ continuous_finsetSum _ fun α _ ↦ by
      split_ifs
      · exact continuous_subtype_val.comp (continuous_apply α)
      · exact continuous_const }

open scoped Classical in
omit [IsTopologicalGroup G] [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The values of `pushRat`. -/
theorem pushRat_apply (U : OpenNormalSubgroup (Gamma ρ))
    (φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p])
    (x : Gamma ρ ⧸ U.toSubgroup) :
    letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
    pushRat ι hι p s χ U φ x = ∑ α, if gammaComapQuot ρ ι U α = x then
      algebraMap ℤ_[p] ℚ_[p] (φ α) else 0 :=
  rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- `pushRat` is equivariant. -/
theorem pushRat_equivariant (U : OpenNormalSubgroup (Gamma ρ)) (g : OuterPullback (ρ.comp ι))
    (φ : twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup) :
    pushRat ι hι p s χ U
        ((twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup).ρ g φ) =
      (TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup)).ρ g
        (pushRat ι hι p s χ U φ) := by
  classical
  let _ := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  funext x
  set γ := AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g
  set c := ((χ (ι (OuterPullback.proj (ρ.comp ι) g)) : ℤ_[p]ˣ) : ℤ_[p])
  change (∑ α, if gammaComapQuot ρ ι U α = x then algebraMap ℤ_[p] ℚ_[p]
      (c * (φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p]) (γ⁻¹ • α))
      else 0) =
    ((ratChar p χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℚ_[p]ˣ) : ℚ_[p]) *
      ∑ α, if gammaComapQuot ρ ι U α =
        (AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g))⁻¹ • x then
          algebraMap ℤ_[p] ℚ_[p]
            ((φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p]) α) else 0
  rw [← gammaComap_toGammaHom ι s hι g, Finset.mul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ fun α ↦ ?_
  rw [MulAction.toPerm_apply, gammaComapQuot_smul, map_inv]
  simp only [γ, smul_left_cancel_iff]
  split_ifs
  · rw [map_mul]
    rfl
  · exact (mul_zero _).symm

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
/-- The dot products correspond: `ratTwistCLM ∘ dotLevel = dotPairing ∘ (pushRat, ratPermCLM)`. -/
theorem ratTwistCLM_dotLevel (U : OpenNormalSubgroup (Gamma ρ))
    (φ : twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup)
    (ψ : twistPermRep p s χ U.toSubgroup) :
    ratTwistCLM ι p χ ((dotLevel ι hι p s χ U 1).bil φ ψ) =
      ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)).bil
        (pushRat ι hι p s χ U φ) (ratPermCLM p s χ U.toSubgroup ψ) := by
  classical
  let _ := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  change algebraMap ℤ_[p] ℚ_[p] (∑ α, (φ : Gamma (ρ.comp ι) ⧸ _ → ℤ_[p]) α *
      (ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) (gammaComapQuot ρ ι U α * 1)) =
    ∑ x, (∑ α, if gammaComapQuot ρ ι U α = x then
      algebraMap ℤ_[p] ℚ_[p] ((φ : Gamma (ρ.comp ι) ⧸ _ → ℤ_[p]) α) else 0) *
        algebraMap ℤ_[p] ℚ_[p] ((ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) x)
  simp only [map_sum, map_mul, mul_one, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp

open scoped Classical in
omit [IsTopologicalGroup G] in
/-- The regular specialization followed by `ℤ_p → ℚ_p` is the rational regular
specialization. -/
theorem ratPermCLM_specH (U : OpenNormalSubgroup (Gamma ρ)) (μ : lambdaRep p s χ) :
    ratPermCLM p s χ U.toSubgroup (specH p s χ (H := U.toSubgroup) U le_rfl (Pi.single 1 1) μ) =
      ratSpecCLM p s χ U μ := by
  funext x
  rw [ratPermCLM_apply, ratSpecCLM_apply]
  exact congrArg _ (lamAct_single_one_apply p U μ x)

open scoped Classical in
omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
/-- The local regular specialization pushed forward to `Γ/U` is the rational regular
specialization of the push-forward of measures. -/
theorem pushRat_specH (U : OpenNormalSubgroup (Gamma ρ))
    (μ : lambdaRep p (s.comap ι hι) (χ.comp ι)) :
    pushRat ι hι p s χ U (specH p (s.comap ι hι) (χ.comp ι)
        (H := (gammaComapONS ρ ι U).toSubgroup) (gammaComapONS ρ ι U) le_rfl
        (Pi.single 1 1) μ) =
      ratSpecCLM p s χ U (pushHom ι hι p s χ μ) := by
  let _ := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  funext x
  rw [pushRat_apply, ratSpecCLM_apply]
  change _ = algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
    (completedGroupAlgebra.map ℤ_[p] (gammaComap ρ ι) (continuous_gammaComap ρ ι)
      (μ : Lam (ρ.comp ι) p))).coeff x)
  rw [completedGroupAlgebra.proj_map, MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finsupp.single_apply, apply_ite (algebraMap ℤ_[p] ℚ_[p]), map_zero]
  exact if_congr Iff.rfl
    (congrArg _ (lamAct_single_one_apply p (gammaComapONS ρ ι U) (μ : Lam (ρ.comp ι) p) α)) rfl

open scoped Classical in
/-- **The integral regular pairing with rational coefficients**: under `ℤ_p(2) → ℚ_p(2)`, the cup
product for `dotLevel … U 1` of the regular specializations of `d` and of the restriction of `c`
is the rational regular pairing `ratRegPair U d c`. -/
theorem cohomologySpecialization_cup_specH (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p (s.comap ι hι) (χ.comp ι)) (c : metroCohomology p s χ) :
    cohomologySpecialization (ratTwistCLM ι p χ) (ratTwistCLM_equivariant ι p χ) (2 + 2)
      ((dotLevel ι hι p s χ U 1).cup 2 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p (s.comap ι hι) (χ.comp ι) (H := (gammaComapONS ρ ι U).toSubgroup)
            (gammaComapONS ρ ι U) le_rfl (Pi.single 1 1)) 2 d)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (specH p s χ (H := U.toSubgroup) U le_rfl (Pi.single 1 1)) 2 c))) =
      ratRegPair ι hι p s χ U d c := by
  rw [cohomologySpecialization_cup (dotLevel ι hι p s χ U 1)
    ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι))
    (pushRat ι hι p s χ U) (ratPermCLM p s χ U.toSubgroup) (ratTwistCLM ι p χ)
    (ratTwistCLM_dotLevel ι hι p s χ U) (pushRat_equivariant ι hι p s χ U)
    (fun g x ↦ ratPermCLM_equivariant p s χ U.toSubgroup (OuterPullback.comap ρ ι g) x)
    (ratTwistCLM_equivariant ι p χ)]
  unfold ratRegPair
  refine congrArg₂
    (fun a b ↦ ((dotPairing p s χ U.toSubgroup).res (OuterPullback.comap ρ ι)).cup 2 2 a b) ?_ ?_
  · let f : lambdaRep p (s.comap ι hι) (χ.comp ι) →SL[algebraMap ℤ_[p] ℚ_[p]]
        TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup) :=
      (ratSpecCLM p s χ U : TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ)
        →SL[algebraMap ℤ_[p] ℚ_[p]] TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ U.toSubgroup)).comp (pushHom ι hι p s χ).hom.toContinuousLinearMap
    refine (cohomologySpecialization_map_id _ _ _ f
      (fun μ ↦ pushRat_specH ι hι p s χ U μ) 2 d).trans ?_
    exact (cohomologySpecialization_map_id (pushHom ι hι p s χ) _
      (fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g)) f
      (fun μ ↦ rfl) 2 d).symm
  · refine (cohomologySpecialization_map (OuterPullback.comapHom ρ ι hι)
      (ratPermCLM p s χ U.toSubgroup) (ratPermCLM_equivariant p s χ U.toSubgroup) (𝟙 _) (𝟙 _)
      (ratPermCLM p s χ U.toSubgroup)
      (fun g x ↦ ratPermCLM_equivariant p s χ U.toSubgroup (OuterPullback.comap ρ ι g) x)
      (fun _ ↦ rfl) 2 _).trans ?_
    exact congrArg _ (cohomologySpecialization_map_id _ _ _ (ratSpecCLM p s χ U)
      (fun μ ↦ ratPermCLM_specH p s χ U μ) 2 c)

end Maps

section LocalGalHom

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- The map `G_k → G_{K,S}` along which the local outer action is pulled back. -/
abbrev localGalHom : Field.absoluteGaloisGroup k →* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
  (galSHom S).comp (Standard.decompHom ι).toMonoidHom

omit [NumberField K] [CharZero F] in
/-- `localGalHom` is continuous. -/
theorem continuous_localGalHom : Continuous (localGalHom S k ι) :=
  (Standard.galSMk (S : Set ℕ)).continuous.comp (Standard.decompHom ι).continuous

end LocalGalHom

end SectionConjecture
