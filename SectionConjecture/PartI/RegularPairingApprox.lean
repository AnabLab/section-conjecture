import SectionConjecture.PartI.RegularPairingCore
import SectionConjecture.PartI.MetroIndex
import SectionConjecture.PartI.UniformAffineLevels
import SectionConjecture.PartI.OuterPullbackFinite
import SectionConjecture.Standard.OuterPullbackCohomology

/-!
# `eq:pair` with rational coefficients (P4)

Draft §5, splitglobal.tex l.378–410, step P4 (#1103). The regular specializations of
`RegularPairingCore` are compared with the approximation quotients of `lem:approx`
(`nonempty_ratSpecQuotient_equiv`, `nonempty_ratSpecResQuotient_equiv`), and the counting
argument gives `exists_ratRegPair_ne_zero`: `eq:pair` with rational coefficients.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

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

/-- The `1 × 1` character matrix of a continuous character is continuous. -/
theorem continuous_charMatrix {E : Type} [Group E] [TopologicalSpace E] {ψ : E →* ℤ_[p]ˣ}
    (hψ : Continuous ψ) : Continuous (charMatrix p ψ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain rfl := Subsingleton.elim i j
  exact (Units.continuous_val.comp hψ).congr fun x ↦ by simp [charMatrix]

/-- Two composable coefficient maps whose composite is the identity compose to the identity on
cohomology. -/
theorem coeffMap_coeffMap_of_comp_eq_id {R E : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {X Y : TopRep R E} (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 X) (n : ℕ)
    (z : continuousCohomology n X) :
    ContinuousCohomology.coeffMap b n (ContinuousCohomology.coeffMap a n z) = z := by
  have := congrArg (fun F : continuousCohomology n X ⟶ continuousCohomology n X ↦ F z)
    (ContinuousCohomology.coeffMap_comp a b n)
  simp only [h, ContinuousCohomology.coeffMap_id] at this
  exact this.symm

/-- **Cokernels of specializations along retracts**: if the source of `f'` is a retract of the
source of `f` and the targets are isomorphic, compatibly with `f` and `f'`, the quotients of the
cohomology of the targets by the spans of the specialized classes are isomorphic. -/
theorem nonempty_cohomologySpecializationQuotient_equiv {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {X X' : TopRep ℤ_[p] E} {Y Y' : TopRep ℚ_[p] E}
    (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (f' : X' →SL[algebraMap ℤ_[p] ℚ_[p]] Y') (hf' : ∀ g x, f' (X'.ρ g x) = Y'.ρ g (f' x))
    (a : X ⟶ X') (a' : X' ⟶ X) (ha : a' ≫ a = 𝟙 X') (b : Y ⟶ Y') (b' : Y' ⟶ Y)
    (hb : b ≫ b' = 𝟙 Y) (hb' : b' ≫ b = 𝟙 Y') (hc : ∀ x, f' (a.hom x) = b.hom (f x)) (n : ℕ) :
    Nonempty (CohomologySpecializationQuotient f hf n ≃ₗ[ℚ_[p]]
      CohomologySpecializationQuotient f' hf' n) := by
  let B : continuousCohomology n Y ≃ₗ[ℚ_[p]] continuousCohomology n Y' :=
    { toFun := fun z ↦ ContinuousCohomology.coeffMap b n z
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := fun z ↦ ContinuousCohomology.coeffMap b' n z
      left_inv := coeffMap_coeffMap_of_comp_eq_id b b' hb n
      right_inv := coeffMap_coeffMap_of_comp_eq_id b' b hb' n }
  have hB : ∀ x, B (cohomologySpecialization f hf n x) =
      cohomologySpecialization f' hf' n (ContinuousCohomology.coeffMap a n x) := fun x ↦ by
    have := cohomologySpecialization_map (ContinuousMonoidHom.id E) f hf a b f' hf'
      (fun x ↦ hc x) n x
    rw [← ContinuousCohomology.coeffMap_def, ← ContinuousCohomology.coeffMap_def] at this
    exact this.symm
  refine ⟨Submodule.Quotient.equiv _ _ B ?_⟩
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (hB x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨ContinuousCohomology.coeffMap a' n x, rfl⟩, ?_⟩
    change B _ = _
    rw [hB, coeffMap_coeffMap_of_comp_eq_id a' a ha]

section Compare

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [IsTopologicalGroup (Gamma ρ)] [CompactSpace (Gamma ρ)] (φ : E →ₜ* Gamma ρ) (ψ : E →* ℤ_[p]ˣ)

omit [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalGroup E]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The entry of the twist matrix of a character. -/
theorem charMatrix_apply (g : E) (i j : Fin 1) :
    charMatrix p ψ g i j = ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) := by
  obtain rfl := Subsingleton.elim i j
  simp [charMatrix]

/-- A representation on `Λ` by `ψ`-twisted left translation through `φ`, into the `1`-fold twist
of the completed group algebra of `lem:approx`. -/
def toApproxCompleted {X : TopRep.{0} ℤ_[p] E} (e : X ≃L[ℤ_[p]] Lam ρ p)
    (he : ∀ g x, e (X.ρ g x) =
      ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) • (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (φ g) * e x)) :
    X ⟶ Approximation.twist (charMatrix p ψ) (Approximation.completed p φ) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun _ ↦ (e : X →L[ℤ_[p]] Lam ρ p)
      isIntertwining' := fun g ↦ by
        ext x i
        change e (X.ρ g x) = ∑ j : Fin 1, charMatrix p ψ g i j •
          (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (φ g) * e x)
        rw [he, Fin.sum_univ_one, charMatrix_apply] }

/-- The inverse of `toApproxCompleted`. -/
def ofApproxCompleted {X : TopRep.{0} ℤ_[p] E} (e : X ≃L[ℤ_[p]] Lam ρ p)
    (he : ∀ g x, e (X.ρ g x) =
      ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) • (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (φ g) * e x)) :
    Approximation.twist (charMatrix p ψ) (Approximation.completed p φ) ⟶ X :=
  TopRep.ofHom
    { toContinuousLinearMap := (e.symm : Lam ρ p →L[ℤ_[p]] X).comp
        (ContinuousLinearMap.proj (R := ℤ_[p]) (φ := fun _ : Fin 1 ↦ Lam ρ p) 0)
      isIntertwining' := fun g ↦ by
        ext y
        change e.symm ((Approximation.twist (charMatrix p ψ) (Approximation.completed p φ)).ρ g
          y 0) = X.ρ g (e.symm (y 0))
        rw [Approximation.twist_apply, Fin.sum_univ_one, charMatrix_apply]
        refine e.symm_apply_eq.2 ?_
        rw [he]
        exact congrArg (_ • ·) (congrArg (_ * ·) (e.apply_symm_apply (y 0)).symm) }

/-- A representation on `ℚ_p[Γ/U]` by `ψ`-twisted left translation through `φ`, into the
`1`-fold twist of the finite level of `lem:approx`. -/
def toApproxFinite (U : OpenNormalSubgroup (Gamma ρ)) {Y : TopRep.{0} ℚ_[p] E}
    (e : Y ≃L[ℚ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]))
    (he : ∀ g y, e (Y.ρ g y) = algebraMap ℤ_[p] ℚ_[p] ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) •
      fun x ↦ e y ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x)) :
    Y ⟶ Approximation.twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp
      (charMatrix p ψ)) (Approximation.finiteLevel p φ U) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun _ ↦
        (e : Y →L[ℚ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]))
      isIntertwining' := fun g ↦ by
        ext y i
        change e (Y.ρ g y) = ∑ j : Fin 1, algebraMap ℤ_[p] ℚ_[p] (charMatrix p ψ g i j) •
          fun x ↦ e y ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x)
        rw [he, Fin.sum_univ_one, charMatrix_apply] }

/-- The inverse of `toApproxFinite`. -/
def ofApproxFinite (U : OpenNormalSubgroup (Gamma ρ)) {Y : TopRep.{0} ℚ_[p] E}
    (e : Y ≃L[ℚ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]))
    (he : ∀ g y, e (Y.ρ g y) = algebraMap ℤ_[p] ℚ_[p] ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) •
      fun x ↦ e y ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x)) :
    Approximation.twist ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp
      (charMatrix p ψ)) (Approximation.finiteLevel p φ U) ⟶ Y :=
  TopRep.ofHom
    { toContinuousLinearMap := (e.symm : (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) →L[ℚ_[p]] Y).comp
        (ContinuousLinearMap.proj (R := ℚ_[p])
          (φ := fun _ : Fin 1 ↦ Gamma ρ ⧸ U.toSubgroup → ℚ_[p]) 0)
      isIntertwining' := fun g ↦ by
        ext y
        change e.symm (∑ j : Fin 1, algebraMap ℤ_[p] ℚ_[p] (charMatrix p ψ g 0 j) •
          fun x ↦ y j ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x)) = Y.ρ g (e.symm (y 0))
        apply e.injective
        simp only [he, e.apply_symm_apply, Fin.sum_univ_one, charMatrix_apply]
        exact congrArg (_ • ·) (funext fun x ↦ (congrFun (e.apply_symm_apply (y 0)) _).symm) }

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- **The approximation quotient of a twisted regular specialization**: for representations on
`Λ` and on `ℚ_p[Γ/U]` by `ψ`-twisted left translation through `φ`, and the coefficientwise
specialization between them, the quotient by the span of the specialized classes is the
approximation quotient of `lem:approx` for `V = ℤ_p(ψ)`. -/
theorem nonempty_approximationQuotient_equiv (U : OpenNormalSubgroup (Gamma ρ))
    {X : TopRep.{0} ℤ_[p] E} {Y : TopRep.{0} ℚ_[p] E} (f : X →SL[algebraMap ℤ_[p] ℚ_[p]] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (eX : X ≃L[ℤ_[p]] Lam ρ p)
    (heX : ∀ g x, eX (X.ρ g x) =
      ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) • (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (φ g) * eX x))
    (eY : Y ≃L[ℚ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℚ_[p]))
    (heY : ∀ g y, eY (Y.ρ g y) = algebraMap ℤ_[p] ℚ_[p] ((ψ g : ℤ_[p]ˣ) : ℤ_[p]) •
      fun x ↦ eY y ((φ g : Gamma ρ ⧸ U.toSubgroup)⁻¹ * x))
    (hc : ∀ x y, eY (f x) y =
      algebraMap ℤ_[p] ℚ_[p] ((completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (eX x)).coeff y))
    (n : ℕ) :
    Nonempty (CohomologySpecializationQuotient f hf n ≃ₗ[ℚ_[p]]
      ApproximationQuotient φ (charMatrix p ψ) U n) := by
  refine nonempty_cohomologySpecializationQuotient_equiv p f hf
    (Approximation.twistMap (charMatrix p ψ) (Approximation.specialize p φ U))
    (Approximation.twistMap_equivariant (charMatrix p ψ) (Approximation.specialize p φ U)
      (Approximation.specialize_equivariant p φ U))
    (toApproxCompleted p φ ψ eX heX) (ofApproxCompleted p φ ψ eX heX) ?_
    (toApproxFinite p φ ψ U eY heY) (ofApproxFinite p φ ψ U eY heY) ?_ ?_ ?_ n
  · apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun z ↦ funext fun i ↦ ?_
    obtain rfl := Subsingleton.elim i 0
    exact eX.apply_symm_apply _
  · apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    exact ContinuousLinearMap.ext fun z ↦ eY.symm_apply_apply z
  · apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun z ↦ funext fun i ↦ ?_
    obtain rfl := Subsingleton.elim i 0
    exact eY.apply_symm_apply _
  · intro x
    funext i y
    exact (hc x y).symm

end Compare

/-- **The global approximation quotient** of `lem:approx` for `V = ℤ_p(1)` is the cokernel of
the rational regular specialization `H²(Π, Λ(1)) → H²(Π, ℚ_p[Γ/U](1))`, up to its span. -/
theorem nonempty_ratSpecQuotient_equiv [IsTopologicalGroup (Gamma ρ)] [CompactSpace (Gamma ρ)]
    (hρ : Continuous ρ) (U : OpenNormalSubgroup (Gamma ρ)) :
    Nonempty ((continuousCohomology 2 (ratPermRep p s χ U.toSubgroup) ⧸
        Submodule.span ℚ_[p] (Set.range (ratSpec p s χ U))) ≃ₗ[ℚ_[p]]
      ApproximationQuotient
        ⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩
        (charMatrix p (χ.comp (OuterPullback.proj ρ))) U 2) := by
  refine nonempty_approximationQuotient_equiv p
    ⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩
    (χ.comp (OuterPullback.proj ρ)) U (ratSpecCLM p s χ U)
    (ratSpecCLM_equivariant p s χ U) (ContinuousLinearEquiv.refl _ _) ?_
    (ContinuousLinearEquiv.refl _ _) ?_ ?_ 2
  · intro g x
    rfl
  · intro g y
    funext x
    induction x using QuotientGroup.induction_on with
    | H γ => rfl
  · intro x y
    rfl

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
  have := totallyDisconnectedSpace_gamma ρ hD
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

omit [IsTopologicalGroup G] in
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
  refine nonempty_approximationQuotient_equiv p
    ((⟨AbelianSplitting.toGammaHom ρ s, AbelianSplitting.continuous_toGammaHom ρ s hρ⟩ :
      OuterPullback ρ →ₜ* Gamma ρ).comp (OuterPullback.comapHom ρ ι hι))
    ((χ.comp ι).comp (OuterPullback.proj (ρ.comp ι))) U
    (X := TopRep.res (OuterPullback.comap ρ ι) (lambdaRep p s χ))
    (Y := TopRep.res (OuterPullback.comap ρ ι) (ratPermRep p s χ U.toSubgroup))
    (ratSpecCLM p s χ U) (fun g ↦ ratSpecCLM_equivariant p s χ U (OuterPullback.comap ρ ι g))
    (ContinuousLinearEquiv.refl _ _) ?_ (ContinuousLinearEquiv.refl _ _) ?_ ?_ 2
  · intro g x
    rfl
  · intro g y
    funext x
    induction x using QuotientGroup.induction_on with
    | H γ => rfl
  · intro x y
    rfl

omit [IsTopologicalGroup G] in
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
  have := totallyDisconnectedSpace_gamma ρ hD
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
  have hpp := (Fact.out : p.Prime)
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hp
  have := compactSpace_gamma ρ hρ
  have := compactSpace_topologicalAbelianization (GeomProP K F p)
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have hT (n : ℕ) : IsOpen (powSubgroup (GeomTate K F p) (p ^ n) : Set (GeomTate K F p)) :=
    isOpen_powSubgroup_topologicalAbelianization hD (pow_ne_zero _ hpp.ne_zero)
  have : IsClosed ((commutator (GeomProP K F p)).topologicalClosure : Set (GeomProP K F p)) :=
    Subgroup.isClosed_topologicalClosure _
  have hA : TauCeti.IsProP p (GeomTate K F p) :=
    (isProP_geomProP K F p).quotient _
  obtain ⟨c⟩ := PartI.UniformLevels.exists_addEquiv_pi_padicInt hA
    (isTopologicallyFinitelyGenerated_topologicalAbelianization hD)
    (index_powRange_geomTate K F hF p)
  exact PartI.UniformLevels.exists_uniform_affineLevels_of_coord c hp2 hT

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
        (resH (localGalHom S k ι)
          (continuous_localGalHom S k ι) p (ratPermRep p s χ Q) 2).hom.toLinearMap) := by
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
    [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
      Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)]
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] :
    ∃ (U : OpenNormalSubgroup (Gamma ρ)) (c : metroCohomology p s χ)
      (d : metroCohomology p (s.comap (localGalHom S k ι)
        (continuous_localGalHom S k ι))
        (χ.comp (localGalHom S k ι))),
      ratRegPair (ρ := ρ) (localGalHom S k ι)
        (continuous_localGalHom S k ι) p s χ U d c ≠
        0 := by
  classical
  have hιv := continuous_localGalHom S k ι
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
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
  have hfin2 := hasFinitePCohomology_outerPullback_local (ρ := ρ.comp (localGalHom S k ι)) p p
    k hF hg (hρ.comp hιv)
  have hGl := tendsto_finrank_ratSpecQuotient p s χ hD hρ hχ hfin1 P hP L hL
  have : IsTopologicalGroup (Field.absoluteGaloisGroup k) := inferInstance
  have hLo := tendsto_finrank_ratSpecResQuotient (G' := Field.absoluteGaloisGroup k) (ρ := ρ)
    (localGalHom S k ι) hιv p s χ hD hρ hχ hfin2 P hP L hL
  obtain ⟨hfinG, htG⟩ := hGl
  obtain ⟨hfinL, htL⟩ := hLo
  have hev := (htG.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).and
    (htL.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  refine hev.exists.elim fun j hj ↦ ?_
  have hjG := hj.1
  have hjL := hj.2
  have hHj := (hLH j).1
  have hUj := (hLH j).2
  have hP2 := localPairing_perfect p s χ (galSHom S) p k ι hF (by omega) hρ hχ
    (continuous_galSHom S) hπ hcyc (L j).toSubgroup (L j).isOpen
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
  have hex := exists_ratRegPair_ne_zero_of_finrank (localGalHom S k ι) hιv p s χ hD hρ
    (L j) hL1 hflip (hidx.trans hW) hjG hjL
  refine hex.elim fun d hd ↦ hd.elim fun c h ↦ ?_
  exact ⟨L j, c, d, h⟩

end Assembly

end SectionConjecture
