import SectionConjecture.PartI.GlobalImage
import SectionConjecture.PartI.LocalGamma
import SectionConjecture.PartI.MetroClassesLocal
import SectionConjecture.PartI.MetroIndex
import SectionConjecture.Standard.OuterPullbackCohomology
import SectionConjecture.Standard.GeometricPi1Generators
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
  sorry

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
  sorry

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
  sorry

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

section LinearAlgebra

variable {k V W L M : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup L] [Module k L] [AddCommGroup M] [Module k M]

/-- For a pairing `B : V × W → L` into a line with zero right kernel, a subspace `C ≤ W`
orthogonal to a subspace `A ≤ V` has dimension at most the codimension of `A`. -/
theorem finrank_le_finrank_quotient_of_pairing_eq_zero [FiniteDimensional k V]
    (hL : Module.finrank k L = 1) (B : V →ₗ[k] W →ₗ[k] L) (hB : Function.Injective B.flip)
    (A : Submodule k V) (C : Submodule k W) (h : ∀ a ∈ A, ∀ c ∈ C, B a c = 0) :
    Module.finrank k C ≤ Module.finrank k (V ⧸ A) := by
  have : Module.Finite k L := Module.finite_of_finrank_eq_succ hL
  let φ : C →ₗ[k] (V ⧸ A) →ₗ[k] L :=
    { toFun := fun c ↦ A.liftQ (B.flip c) fun a ha ↦ by
        rw [LinearMap.mem_ker, LinearMap.flip_apply]
        exact h a ha c c.2
      map_add' := fun c c' ↦ by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
        simp
      map_smul' := fun r c ↦ by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
        simp }
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h0 : B.flip c = 0 := LinearMap.ext fun v ↦ by
      have := LinearMap.congr_fun hc (A.mkQ v)
      simpa [φ] using this
    exact Subtype.ext (hB (h0.trans (map_zero B.flip).symm))
  calc Module.finrank k C ≤ Module.finrank k ((V ⧸ A) →ₗ[k] L) :=
        LinearMap.finrank_le_finrank_of_injective hφ
    _ = Module.finrank k (V ⧸ A) := by rw [Module.finrank_linearMap, hL, mul_one]

/-- The image of a subspace of finite codimension has codimension at most that in the image:
`dim f(M) ≤ dim f(A) + dim M/A`. -/
theorem finrank_range_le_finrank_map_add [FiniteDimensional k V] (f : M →ₗ[k] V)
    (A : Submodule k M) [FiniteDimensional k (M ⧸ A)] :
    Module.finrank k (LinearMap.range f) ≤
      Module.finrank k (A.map f) + Module.finrank k (M ⧸ A) := by
  let P := A.map f
  let ψ : LinearMap.range f →ₗ[k] V ⧸ P := P.mkQ.comp (LinearMap.range f).subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker ψ
  have h2 : Module.finrank k (LinearMap.ker ψ) ≤ Module.finrank k (A.map f) := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [ψ, P] using hx
  have hg : A ≤ LinearMap.ker (P.mkQ.comp f) := fun a ha ↦ by
    simpa using Submodule.mem_map_of_mem ha
  have h3 : LinearMap.range ψ ≤ LinearMap.range (A.liftQ (P.mkQ.comp f) hg) := by
    rintro _ ⟨⟨_, m, rfl⟩, rfl⟩
    exact ⟨A.mkQ m, rfl⟩
  have h4 := Submodule.finrank_mono h3
  have h5 := LinearMap.finrank_range_le (A.liftQ (P.mkQ.comp f) hg)
  omega

end LinearAlgebra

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

section Approx

open Filter Topology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

/-- A character `ψ : E → ℤ_p^×` as a `1 × 1` matrix, the twist matrix of `lem:approx` for
`V = ℤ_p(ψ)`. -/
def charMatrix {E : Type} [Group E] (ψ : E →* ℤ_[p]ˣ) : E →* Matrix (Fin 1) (Fin 1) ℤ_[p] :=
  (Matrix.scalar (Fin 1) : ℤ_[p] →+* Matrix (Fin 1) (Fin 1) ℤ_[p]).toMonoidHom.comp
    ((Units.coeHom ℤ_[p]).comp ψ)

theorem continuous_charMatrix {E : Type} [Group E] [TopologicalSpace E] {ψ : E →* ℤ_[p]ˣ}
    (hψ : Continuous ψ) : Continuous (charMatrix p ψ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain rfl := Subsingleton.elim i j
  exact (Units.continuous_val.comp hψ).congr fun x ↦ by simp [charMatrix]

/-- `Γ` is Hausdorff. -/
theorem t2Space_gamma [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) : T2Space (Gamma ρ) := by
  sorry

/-- `Γ` is totally disconnected. -/
theorem totallyDisconnectedSpace_gamma [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) : TotallyDisconnectedSpace (Gamma ρ) := by
  sorry

/-- **The global approximation quotient** of `lem:approx` for `V = ℤ_p(1)` is the cokernel of
the rational regular specialization `H²(Π, Λ(1)) → H²(Π, ℚ_p[Γ/U](1))`, up to its span. -/
theorem nonempty_ratSpecQuotient_equiv [IsTopologicalGroup (Gamma ρ)] [CompactSpace (Gamma ρ)]
    (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ)) :
    Nonempty ((continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) ≃ₗ[ℚ_[p]]
      ApproximationQuotient
        ⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩
        (charMatrix p (χ.comp (OuterPullback.proj ρ))) U 2) := by
  sorry

/-- **`lem:approx` for `Π`** (draft §5, splitglobal.tex l.378–381): along the levels `P^{p^j}`
of a uniform open normal subgroup `P ≤ Γ`, the rational span of the regular specializations of
`H²(Π, Λ(1))` has codimension `o([Γ : P^{p^j}])` in `H²(Π, ℚ_p[Γ/P^{p^j}](1))`. -/
theorem tendsto_finrank_ratSpecQuotient [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [IsTopologicalGroup (Gamma ρ)] (hρ : Continuous ρ)
    (hχ : Continuous χ) (hfin : HasFinitePCohomology p (OuterPullback ρ))
    (P : OpenNormalSubgroup (Gamma ρ)) (hP : IsUniform p P.toSubgroup)
    (L : ℕ → OpenNormalSubgroup (Gamma ρ))
    (hL : ∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype) :
    (∀ j, FiniteDimensional ℚ_[p] (continuousCohomology 2 (ratPermRep p s χ (L j).toSubgroup) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpec p s χ (L j))))) ∧
      Tendsto (fun j ↦ (Module.finrank ℚ_[p]
        (continuousCohomology 2 (ratPermRep p s χ (L j).toSubgroup) ⧸
          Submodule.span ℚ_[p] (Set.range (ratSpec p s χ (L j)))) : ℝ) /
        Nat.card (Gamma ρ ⧸ (L j).toSubgroup)) atTop (𝓝 0) := by
  have := compactSpace_gamma ρ hρ
  have := t2Space_gamma (ρ := ρ) hD
  have := totallyDisconnectedSpace_gamma (ρ := ρ) hD
  have := OuterPullback.compactSpace ρ hD hρ
  have := OuterPullback.t2Space ρ hD
  have := OuterPullback.totallyDisconnectedSpace ρ hD
  have hA : Continuous (charMatrix p (χ.comp (OuterPullback.proj ρ))) :=
    continuous_charMatrix p (hχ.comp (OuterPullback.continuous_proj ρ))
  obtain ⟨h1, h2⟩ := tendsto_approximation_codimension
    ⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩
    (charMatrix p (χ.comp (OuterPullback.proj ρ))) hfin hA P hP L hL 2
  let e := fun j ↦ (nonempty_ratSpecQuotient_equiv p s χ hρ (L j)).some
  refine ⟨fun j ↦ (e j).symm.finiteDimensional, ?_⟩
  simpa only [(e _).finrank_eq] using h2

end Approx

section ApproxLocal

open Filter Topology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  (ι : G' →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ) [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

/-- **The local approximation quotient** of `lem:approx` for `V = ℤ_p(1)` and `Π_v → Γ`
(proper image) is the cokernel of the rational regular specialization
`H²(Π_v, Λ(1)) → H²(Π_v, ℚ_p[Γ/U](1))`, up to its span. -/
theorem nonempty_ratSpecResQuotient_equiv [IsTopologicalGroup (Gamma ρ)]
    [CompactSpace (Gamma ρ)] (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ)) :
    Nonempty ((continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ U.toSubgroup)) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ U))) ≃ₗ[ℚ_[p]]
      ApproximationQuotient
        ((⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩ :
          OuterPullback ρ →ₜ* Gamma ρ).comp (OuterPullback.comapHom ρ ι hι))
        (charMatrix p ((χ.comp ι).comp (OuterPullback.proj (ρ.comp ι)))) U 2) := by
  sorry

include hι in
/-- **`lem:approx` for `Π_v`, with the group ring of `Γ`** (draft §5, splitglobal.tex
l.379–381, "in the latter case still using the group ring of `Γ`"). -/
theorem tendsto_finrank_ratSpecResQuotient [CompactSpace D] [TotallyDisconnectedSpace D]
    (hD : IsTopologicallyFinitelyGenerated D) [CompactSpace G] [T2Space G] [CompactSpace G']
    [T2Space G'] [TotallyDisconnectedSpace G'] [IsTopologicalGroup (Gamma ρ)]
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hfin : HasFinitePCohomology p (OuterPullback (ρ.comp ι)))
    (P : OpenNormalSubgroup (Gamma ρ)) (hP : IsUniform p P.toSubgroup)
    (L : ℕ → OpenNormalSubgroup (Gamma ρ))
    (hL : ∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype) :
    (∀ j, FiniteDimensional ℚ_[p] (continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ (L j).toSubgroup)) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ (L j))))) ∧
      Tendsto (fun j ↦ (Module.finrank ℚ_[p] (continuousCohomology 2
        (TopRep.res (OuterPullback.comap ρ ι)
          (ratPermRep p s χ (L j).toSubgroup)) ⧸
          Submodule.span ℚ_[p] (Set.range (ratSpecRes ι p s χ (L j)))) : ℝ) /
        Nat.card (Gamma ρ ⧸ (L j).toSubgroup)) atTop (𝓝 0) := by
  have := compactSpace_gamma ρ hρ
  have := t2Space_gamma (ρ := ρ) hD
  have := totallyDisconnectedSpace_gamma (ρ := ρ) hD
  have := OuterPullback.compactSpace (ρ.comp ι) hD (hρ.comp hι)
  have := OuterPullback.t2Space (ρ.comp ι) hD
  have := OuterPullback.totallyDisconnectedSpace (ρ.comp ι) hD
  have hA : Continuous (charMatrix p ((χ.comp ι).comp (OuterPullback.proj (ρ.comp ι)))) :=
    continuous_charMatrix p ((hχ.comp hι).comp (OuterPullback.continuous_proj (ρ.comp ι)))
  obtain ⟨h1, h2⟩ := tendsto_approximation_codimension
    ((⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩ :
      OuterPullback ρ →ₜ* Gamma ρ).comp (OuterPullback.comapHom ρ ι hι))
    (charMatrix p ((χ.comp ι).comp (OuterPullback.proj (ρ.comp ι)))) hfin hA P hP L hL 2
  let e := fun j ↦ (nonempty_ratSpecResQuotient_equiv ι hι p s χ hρ (L j)).some
  refine ⟨fun j ↦ (e j).symm.finiteDimensional, ?_⟩
  simpa only [(e _).finrank_eq] using h2

end ApproxLocal

section Assembly

open Filter Topology

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]

omit [NumberField K] [CharZero F] [Fact p.Prime] in
/-- `Δ = GeomProP K F p` is topologically finitely generated, as a quotient of `Δ_X`
(`Standard.exists_finite_topologicalClosure_closure_eq_ker`, SGA 1). -/
theorem isTopologicallyFinitelyGenerated_geomProP_of_curve [CharZero K]
    (hF : IsCurveFunctionField K F) : IsTopologicallyFinitelyGenerated (GeomProP K F p) := by
  refine isTopologicallyFinitelyGenerated_geomProP K F p ?_
  obtain ⟨T, hT, hTΔ⟩ := Standard.exists_finite_topologicalClosure_closure_eq_ker hF
  have hTker : T ⊆ (pi1Res K F).ker := fun x hx ↦
    hTΔ ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  refine (hT.preimage Subtype.val_injective.injOn).isTopologicallyFinitelyGenerated ?_
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have himage : Subtype.val '' (Subtype.val ⁻¹' T : Set (pi1Res K F).ker) = T := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hTker]
  have hmap : ((Subgroup.closure (Subtype.val ⁻¹' T : Set (pi1Res K F).ker)).map
      (pi1Res K F).ker.subtype : Set (Pi1 K F)) = Subgroup.closure T := by
    rw [MonoidHom.map_closure, Subgroup.coe_subtype, himage]
  change x ∈ closure (Subgroup.closure (Subtype.val ⁻¹' T : Set (pi1Res K F).ker) :
    Set (pi1Res K F).ker)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have h2 : Subtype.val '' (Subgroup.closure (Subtype.val ⁻¹' T : Set (pi1Res K F).ker) :
      Set (pi1Res K F).ker) = (Subgroup.closure T : Set (Pi1 K F)) := by
    rw [← hmap, Subgroup.coe_map]
    rfl
  have hx : (x : Pi1 K F) ∈ closure (Subgroup.closure T : Set (Pi1 K F)) := by
    rw [← Subgroup.topologicalClosure_coe, hTΔ]
    exact x.2
  convert hx using 2

/-- **The uniform subgroup `P = p^u T ⋊ H` and its levels** (draft §5, splitglobal.tex
l.297–311): there is a uniform open normal subgroup `P ≤ Γ` whose levels `P^{p^j}` are of the
form `p^n T ⋊ H'` (`PartI.affineLevel`) for open subgroups `H'` of `G = im(G → Aut T)`. -/
theorem exists_uniform_affineLevels {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {ρ : G →* ContinuousOut (GeomProP K F p)} (hF : IsCurveFunctionField K F) (hp : Odd p)
    (hρ : Continuous ρ) [IsTopologicalGroup (Gamma ρ)] :
    ∃ (P : OpenNormalSubgroup (Gamma ρ)) (L : ℕ → OpenNormalSubgroup (Gamma ρ)) (n : ℕ → ℕ)
      (H : ℕ → Subgroup (tateImage ρ)), IsUniform p P.toSubgroup ∧
      (∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype) ∧
      ∀ j, IsOpen (H j : Set (tateImage ρ)) ∧
        (L j).toSubgroup = PartI.affineLevel (tateImageAction ρ) (p ^ n j) (H j) := by
  sorry

omit [CharZero F] in
/-- **`eq:index` against the bound `eq:pt`** (draft §5, splitglobal.tex l.311–312 and
l.348–352, 378): `d = [Γ : p^n T ⋊ H] = p^{2gn} [G : H]` is at most
`(1 + (g − 1) p^{2gn}) [G : H] [k : ℚ_p]` for `g ≥ 2`. -/
theorem index_affineLevel_le {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)}
    (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (n : ℕ) (H : Subgroup (tateImage ρ)) :
    (PartI.affineLevel (tateImageAction ρ) (p ^ n) H).index ≤
      (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k := by
  rw [PartI.index_affineLevel, PartI.index_powRange_geomTate K F hF p n]
  have hk : 1 ≤ Module.finrank ℚ_[p] k := Module.finrank_pos
  have h1 : p ^ (2 * genus K F * n) ≤ 1 + (genus K F - 1) * p ^ (2 * genus K F * n) := by
    have : 1 ≤ genus K F - 1 := by omega
    nlinarith [Nat.zero_le (p ^ (2 * genus K F * n))]
  calc p ^ (2 * genus K F * n) * H.index
      ≤ (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index := Nat.mul_le_mul_right _ h1
    _ ≤ (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k :=
      Nat.le_mul_of_pos_right _ hk

variable {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k) (s : AbelianSplitting ρ)
  (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)

/-- The map `G_k → G_K → G_{K,S}` (`localGalHom` of P4). -/
abbrev localGalSHom : Field.absoluteGaloisGroup k →* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
  (galSHom (K := K) (F := F) S).comp (Standard.decompHom ι).toMonoidHom

omit [NumberField K] [CharZero F] [Fact p.Prime] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- The map `G_k → G_{K,S}` is continuous. -/
theorem continuous_localGalSHom : Continuous (localGalSHom (K := K) (F := F) S k ι) :=
  (Standard.galSMk (S : Set ℕ)).continuous.comp (Standard.decompHom ι).continuous

/-- P3 at a subgroup equal to `p^n T ⋊ H`. -/
theorem le_finrank_range_resH (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom (K := K) (F := F) S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom (K := K) (F := F) S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (Q : Subgroup (Gamma ρ)) (hQ : Q = PartI.affineLevel (tateImageAction ρ) (p ^ n) H)
    (hQo : IsOpen (Q : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ Q)] :
    (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k ≤
      Module.finrank ℚ_[p] (LinearMap.range
        (resH (localGalSHom (K := K) (F := F) S k ι)
          (continuous_localGalSHom S k ι) p (ratPermRep p s χ Q) 2).hom.toLinearMap) := by
  subst hQ
  exact globalImage_finrank_ge S p k ι hF hg hp hpS s χ hρ hχ hπ hcyc hk n H hH hQo

/-- **`eq:pair` with rational coefficients** (draft §5, splitglobal.tex l.378–410). In the
setting of P3, there are an open normal `U ≤ Γ`, `c ∈ H²(Π, Λ(1))` and `d ∈ H²(Π_v, Λ_v(1))`
whose rational regular pairing at level `U` is nonzero.

Take `U = P_j` for the uniform `P = p^u T ⋊ H`. By P3 and `eq:index` the global image in
`V = H²(Π_v, ℚ_p[Γ/U](1))` has dimension at least `d_j = [Γ : U]`. By `lem:approx`, globally
and locally, the spans of the specialized integral classes have codimension `< d_j/3` for large
`j`. If all regular pairings vanished, the orbit decomposition and the invariance of the dot
product would make the two spans orthogonal for the perfect pairing of P2, so the image of the
global span would have dimension at most the codimension of the local span. -/
theorem exists_ratRegPair_ne_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom (K := K) (F := F) S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom (K := K) (F := F) S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalSHom (K := K) (F := F) S k ι))),
      Finite (Gamma (ρ.comp (localGalSHom (K := K) (F := F) S k ι)) ⧸ U.toSubgroup)]
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] :
    ∃ (U : OpenNormalSubgroup (Gamma ρ)) (c : metroCohomology p s χ)
      (d : metroCohomology p (s.comap (localGalSHom (K := K) (F := F) S k ι)
        (continuous_localGalSHom S k ι))
        (χ.comp (localGalSHom (K := K) (F := F) S k ι))),
      ratRegPair (ρ := ρ) (localGalSHom (K := K) (F := F) S k ι)
        (continuous_localGalSHom S k ι) p s χ U d c ≠
        0 := by
  classical
  have hιv := continuous_localGalSHom S k ι
  have hD := isTopologicallyFinitelyGenerated_geomProP_of_curve (K := K) (F := F) p hF
  have : TotallyDisconnectedSpace Gal(Kbar K F/K) :=
    inferInstanceAs (TotallyDisconnectedSpace (InfiniteGalois.profiniteGalGrp K (Kbar K F)))
  have : IsClosed (PartI.ramKernel K (Kbar K F) (S : Set ℕ) : Set Gal(Kbar K F/K)) :=
    Subgroup.isClosed_topologicalClosure _
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have := isTopologicalGroup_gamma ρ hD
  have hU := exists_uniform_affineLevels p hF hp hρ
  obtain ⟨P, L, n, H, hPLH⟩ := hU
  have hP := hPLH.1
  have hL := hPLH.2.1
  have hLH := hPLH.2.2
  have hfin1 := hasFinitePCohomology_outerPullback_galS S p hF hg hp hpS hρ
  have hfin2 := hasFinitePCohomology_outerPullback_local (ρ := ρ.comp (localGalSHom S k ι)) p k
    hF hg (hρ.comp hιv)
  have hGl := tendsto_finrank_ratSpecQuotient p s χ hD hρ hχ hfin1 P hP L hL
  have : IsTopologicalGroup (Field.absoluteGaloisGroup k) := inferInstance
  have hLo := tendsto_finrank_ratSpecResQuotient (G' := Field.absoluteGaloisGroup k) (ρ := ρ)
    (localGalSHom (K := K) (F := F) S k ι) hιv p s χ hD hρ hχ hfin2 P hP L hL
  obtain ⟨hfinG, htG⟩ := hGl
  obtain ⟨hfinL, htL⟩ := hLo
  have hev := (htG.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
    (htL.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  refine hev.exists.elim fun j hj ↦ ?_
  have hjG := hj.1
  have hjL := hj.2
  have hHj := (hLH j).1
  have hUj := (hLH j).2
  have hP2 := localPairing_perfect p s χ (galSHom S) p k ι hF (by omega) hρ hχ hπ hcyc
    (L j).toSubgroup (L j).isOpen
  have hVfin := hP2.1
  have hL1 := hP2.2.1
  have hflip := hP2.2.2.2
  have hW := le_finrank_range_resH S p k ι s χ hF hg hp hpS hρ hχ hπ hcyc hk (n j) (H j) hHj
    (L j).toSubgroup hUj (L j).isOpen
  have hidx := index_affineLevel_le (ρ := ρ) p k hF hg (n j) (H j)
  rw [← hUj] at hidx
  have hd : (0 : ℝ) < Nat.card (Gamma ρ ⧸ (L j).toSubgroup) := by exact_mod_cast Nat.card_pos
  rw [div_lt_iff₀ hd] at hjG hjL
  have := hfinG j
  have := hVfin
  have hex := exists_ratRegPair_ne_zero_of_finrank (localGalSHom S k ι) hιv p s χ hD hρ
    (L j) hL1 hflip (hidx.trans hW) hjG hjL
  refine hex.elim fun d hd ↦ hd.elim fun c h ↦ ?_
  exact ⟨L j, c, d, h⟩

end Assembly

end SectionConjecture

end
