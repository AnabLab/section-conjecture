import SectionConjecture.PartI.GeometricCohomology
import SectionConjecture.PartI.IntegralMeasure

/-!
# The global classes `c_n` (eq:metroclasses)

Step G3 of the plan for the proof of Theorem 5.1 (#557, #704); the interface is on #704. In §5 of
the draft (`splitglobal.tex` l.115–172): `Λ = ℤ_p[[Γ]]`, `𝒞 = H²(Π, Λ(1))`; "send a group element
in `Λ` to the basis vector at its translate of `0` in `ℤ_p[T_n]`, using the affine action", and the
Hochschild–Serre edge classes `c_n` of the specializations of `c · (δ_a − 1)`.

Setting: `ρ : G →* Out Δ`, `Π = OuterPullback ρ`, `s : AbelianSplitting ρ`, `Γ = Gamma ρ` with
`s.toGammaHom : Π → Γ` (#666), and a twist `χ : G →* ℤ_[p]ˣ` (the cyclotomic character for
`G = G_{K,S}`).

* `twistRep χ M`: the twist `M(χ)` of a representation.
* `lambdaRep p s χ`: `Λ(1)`, with `Γ` acting by left translation; `rightMul p s χ μ` is right
  multiplication by `μ ∈ Λ`, which acts on `𝒞 = metroCohomology p s χ`.
* `gammaLevel ρ q`: the stabiliser in `Γ` of the origin of `T/q`; its preimage in `Π` is
  `AbelianSplitting.levelSubgroup s q` (`AbelianSplitting.levelSubgroup_eq_comap`).
* `levelRep p s χ q`: `ℤ_p[T/q](1)`, the permutation module of `Γ/gammaLevel ρ q`;
  `levelPush` pushes forward along `T/q' → T/q` for `q ∣ q'`.
* `spec p s χ q U hU x : lambdaRep ⟶ levelRep`: `λ ↦ λ • x` for `x ∈ ℤ_p[T/q]`, with `Λ` acting
  through a finite quotient `Γ/U` (l.132–134, l.446); it does not depend on `U` (`spec_eq`).
  `rightMul_comp_spec`: `spec x ∘ rightMul μ = spec (μ • x)`, so the classes `c_{n,x}` of
  `c' = c · R_ℋ` (l.444–449) are specializations of `c`; `spec_comp_levelPush`: specialization
  commutes with pushforward.
* `resGeom_spec_eq_zero`: **the specialized classes have geometric degree zero** (l.156–160):
  if the coefficients of `x` sum to zero, the specialization of any `c ∈ 𝒞` at `x` restricts to
  zero on `Δ`, given that the trace to level zero is injective on `H²(Δ, ·)`.
* `levelRepResIso`: as a `Δ`-module, `ℤ_p[T/q](1)` is the permutation module of
  `Δ/geomLevel ρ s q`, and the pushforward to level one is the trace
  (`levelPush_comp_levelEvalOne`). So the injectivity follows from the geometric trace
  (`injective_levelPush`), and for `Δ = GeomProP K F p` from `bijective_sum_two` (SG, #702):
  `resGeom_spec_eq_zero_geomProP`.

The edge classes `c_n` themselves are the Hochschild–Serre edges of these specializations; they
are added with the edge map (#698).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

section Twist

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- The action of `E` on the twist `M(χ)`: `x` acts by `χ(x) • M.ρ x`. -/
def twistAction (χ : E →* Rˣ) (M : TopRep R E) : E →* (M →L[R] M) where
  toFun x := ((χ x : Rˣ) : R) • M.ρ x
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

/-- **The twist** `M(χ)` of a representation `M` by a character `χ`: the same module, with `x`
acting by `χ(x) • M.ρ x`. For `χ` the cyclotomic character this is `M(1)`. -/
abbrev twistRep (χ : E →* Rˣ) (M : TopRep R E) : TopRep R E :=
  TopRep.of (ContRepresentation.ofMonoidHom (twistAction χ M))

/-- A map of representations as a map of their twists. -/
def twistMap (χ : E →* Rˣ) {M N : TopRep R E} (f : M ⟶ N) : twistRep χ M ⟶ twistRep χ N :=
  TopRep.ofHom
    { toContinuousLinearMap := f.hom.toContinuousLinearMap
      isIntertwining' := fun x ↦ by
        ext v
        change f.hom.toContinuousLinearMap (((χ x : Rˣ) : R) • M.ρ x v) =
          ((χ x : Rˣ) : R) • N.ρ x (f.hom.toContinuousLinearMap v)
        rw [map_smul]
        congr 1
        exact congrArg (fun φ : M →L[R] N ↦ φ v) (f.hom.isIntertwining' x) }

end Twist

section Lambda

open scoped Semidirect

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (p : ℕ) [Fact p.Prime]

variable (ρ) in
/-- **The completed group ring** `Λ = ℤ_p[[Γ]]` (draft §5, splitglobal.tex l.115–118; #568). -/
abbrev Lam : Type := completedGroupAlgebra ℤ_[p] (Gamma ρ)

/-- Left multiplication by `a ∈ Λ` as a continuous linear map. -/
def lamMulLeft (a : Lam ρ p) : Lam ρ p →L[ℤ_[p]] Lam ρ p :=
  ⟨LinearMap.mulLeft ℤ_[p] a, continuous_const.mul continuous_id⟩

/-- Right multiplication by `μ ∈ Λ` as a continuous linear map. -/
def lamMulRight (μ : Lam ρ p) : Lam ρ p →L[ℤ_[p]] Lam ρ p :=
  ⟨LinearMap.mulRight ℤ_[p] μ, continuous_id.mul continuous_const⟩

variable (ρ) in
/-- The left translation action of `Γ` on `Λ`. -/
def lamLeft : Gamma ρ →* (Lam ρ p →L[ℤ_[p]] Lam ρ p) where
  toFun γ := lamMulLeft p (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) γ)
  map_one' := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change completedGroupAlgebra.of ℤ_[p] (Gamma ρ) 1 * x = x
    rw [map_one, one_mul]
  map_mul' γ δ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (γ * δ) * x =
      completedGroupAlgebra.of ℤ_[p] (Gamma ρ) γ * (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) δ * x)
    rw [map_mul, mul_assoc]

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **`Λ(1)` as a representation of `Π`** (draft §5, splitglobal.tex l.115–120): `x ∈ Π` acts by
`χ(x)` times left translation by its image in `Γ`. -/
abbrev lambdaRep : TopRep ℤ_[p] (OuterPullback ρ) :=
  twistRep (χ.comp (OuterPullback.proj ρ))
    (TopRep.res s.toGammaHom (TopRep.of (ContRepresentation.ofMonoidHom (lamLeft ρ p))))

/-- **Right multiplication** by `μ ∈ Λ` on `Λ(1)`, a map of representations; "its right
multiplications act on cohomology" (draft §5, splitglobal.tex l.119–120). -/
def rightMul (μ : Lam ρ p) : lambdaRep p s χ ⟶ lambdaRep p s χ :=
  TopRep.ofHom
    { toContinuousLinearMap := lamMulRight p μ
      isIntertwining' := fun x ↦ by
        refine ContinuousLinearMap.ext fun l ↦ ?_
        change (((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) •
            (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (AbelianSplitting.toGammaHom ρ s x) * l)) *
              μ =
          ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) •
            (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (AbelianSplitting.toGammaHom ρ s x) * (l * μ))
        rw [smul_mul_assoc, mul_assoc] }

/-- **`𝒞 = H²(Π, Λ(1))`** (draft §5, splitglobal.tex l.115–118). -/
abbrev metroCohomology := continuousCohomology 2 (lambdaRep p s χ)

end Lambda

section Level

open scoped Semidirect

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}

variable (ρ) in
/-- **The stabiliser of the origin of `T/q`** in `Γ = T ⋊ G` for the affine action:
`T^q ⋊ G`. For `q = p^n` the quotient `Γ/gammaLevel ρ q` is `T_n` (draft §5, splitglobal.tex
l.132–134). -/
def gammaLevel (q : ℕ) : Subgroup (Gamma ρ) where
  carrier := {γ | γ.left ∈ powSubgroup (TopologicalAbelianization D) q}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.one_left]
    exact one_mem _
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.mul_left] at hx hy ⊢
    exact mul_mem hx (map_mem_powSubgroup q _ hy)
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.inv_left] at hx ⊢
    exact map_mem_powSubgroup q _ (inv_mem hx)

omit [IsTopologicalGroup G] in
/-- The preimage of `gammaLevel ρ q` in `Π` is `s.levelSubgroup q`. -/
theorem AbelianSplitting.levelSubgroup_eq_comap (s : AbelianSplitting ρ) (q : ℕ) :
    s.levelSubgroup q = (gammaLevel ρ q).comap s.toGammaHom :=
  Subgroup.ext fun _ ↦ Iff.rfl

omit [TopologicalSpace D] [IsTopologicalGroup D] in
theorem powSubgroup_le_of_dvd (T : Type) [Group T] {q q' : ℕ} (h : q ∣ q') :
    powSubgroup T q' ≤ powSubgroup T q := by
  obtain ⟨k, rfl⟩ := h
  refine Subgroup.closure_le _ |>.mpr ?_
  rintro _ ⟨u, rfl⟩
  exact Subgroup.subset_closure ⟨u ^ k, by rw [← pow_mul, mul_comm]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem gammaLevel_le_of_dvd {q q' : ℕ} (h : q ∣ q') : gammaLevel ρ q' ≤ gammaLevel ρ q :=
  fun _ hx ↦ powSubgroup_le_of_dvd _ h hx

variable (p : ℕ) [Fact p.Prime]

/-- The action of `Γ` on functions on `Γ ⧸ H`: `(γ • φ)(x) = φ(γ⁻¹ • x)`. This is
`Standard.permAction` for a group without a topology. -/
def gammaPermAction (H : Subgroup (Gamma ρ)) :
    Gamma ρ →* ((Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] (Gamma ρ ⧸ H → ℤ_[p])) where
  toFun g := ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (g⁻¹ • x)
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp [mul_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem gammaPermAction_apply (H : Subgroup (Gamma ρ)) (g : Gamma ρ) (φ : Gamma ρ ⧸ H → ℤ_[p])
    (x : Gamma ρ ⧸ H) : gammaPermAction p H g φ x = φ (g⁻¹ • x) :=
  rfl

variable (ρ) in
/-- The permutation module `ℤ_p[Γ/H]` as a representation of `Γ`. -/
abbrev gammaPermRep (H : Subgroup (Gamma ρ)) : TopRep ℤ_[p] (Gamma ρ) :=
  TopRep.of (ContRepresentation.ofMonoidHom (gammaPermAction p H))

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **The permutation module `ℤ_p[T/q](1)`** of the cover `C_n` for `q = p^n`, as a representation
of `Π` (draft §5, splitglobal.tex l.132–134): functions on `Γ/gammaLevel ρ q ≅ T/q`, with `Π`
acting through `Γ` by the affine action, twisted by `χ`. -/
abbrev levelRep (q : ℕ) : TopRep ℤ_[p] (OuterPullback ρ) :=
  twistRep (χ.comp (OuterPullback.proj ρ))
    (TopRep.res s.toGammaHom (gammaPermRep ρ p (gammaLevel ρ q)))

open scoped Classical in
/-- **Pushforward** `ℤ_p[Γ/H] → ℤ_p[Γ/H']` for `H ≤ H'`: the sum over the fibres of
`Γ/H → Γ/H'`. -/
def gammaPush {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] :
    gammaPermRep ρ p H ⟶ gammaPermRep ρ p H' :=
  letI := Fintype.ofFinite (Gamma ρ ⧸ H)
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun y ↦
        ∑ x, if Subgroup.quotientMapOfLE h x = y then ContinuousLinearMap.proj x else 0
      isIntertwining' := fun g ↦ by
        ext φ y
        change (∑ x, (if Subgroup.quotientMapOfLE h x = y then
            ContinuousLinearMap.proj x else 0 : (Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] ℤ_[p]))
              (fun z ↦ φ (g⁻¹ • z)) =
          (∑ x, (if Subgroup.quotientMapOfLE h x = g⁻¹ • y then
            ContinuousLinearMap.proj x else 0 : (Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] ℤ_[p])) φ
        simp only [sum_apply]
        refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun x ↦ ?_
        have hm : Subgroup.quotientMapOfLE h (g⁻¹ • x) =
            g⁻¹ • Subgroup.quotientMapOfLE h x := by
          induction x using QuotientGroup.induction_on with
          | H x => rfl
        simp only [MulAction.toPerm_apply, hm, smul_left_cancel_iff]
        split_ifs <;> rfl }

/-- **Pushforward between levels** `ℤ_p[T/q'](1) → ℤ_p[T/q](1)` for `q ∣ q'` (draft §5,
splitglobal.tex l.157–159 and l.169–171). -/
def levelPush {q q' : ℕ} (h : q ∣ q') [Finite (Gamma ρ ⧸ gammaLevel ρ q')] :
    levelRep p s χ q' ⟶ levelRep p s χ q :=
  twistMap _ ((TopRep.resFunctor s.toGammaHom).map (gammaPush p (gammaLevel_le_of_dvd h)))

end Level

section Spec

open scoped Semidirect
open IntegralMeasure

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (p : ℕ) [Fact p.Prime]

/-- The action of `Γ ⧸ U` on `ℤ_p[Γ/H]`, for an open normal subgroup `U ≤ H`. -/
def quotPermAction (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) :
    Gamma ρ ⧸ U.toSubgroup →* Module.End ℤ_[p] (Gamma ρ ⧸ H → ℤ_[p]) :=
  QuotientGroup.lift U.toSubgroup
    (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (gammaPermAction p H))
    fun u hu ↦ MonoidHom.mem_ker.mpr <| LinearMap.ext fun φ ↦ funext fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H g =>
        change φ (u⁻¹ • (g : Gamma ρ ⧸ H)) = φ g
        congr 1
        rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
        apply hU
        simpa [mul_assoc] using U.isNormal'.conj_mem u hu g⁻¹

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
@[simp]
theorem quotPermAction_mk (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) (g : Gamma ρ) (φ : Gamma ρ ⧸ H → ℤ_[p]) (x : Gamma ρ ⧸ H) :
    quotPermAction p U hU (g : Gamma ρ ⧸ U.toSubgroup) φ x = φ (g⁻¹ • x) :=
  rfl

/-- The action of `Λ` on `ℤ_p[Γ/H]` through `Γ ⧸ U`, for an open normal subgroup `U ≤ H`. -/
abbrev lamAct (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) : Lam ρ p →ₐ[ℤ_[p]] Module.End ℤ_[p] (Gamma ρ ⧸ H → ℤ_[p]) :=
  specializeQuotient U (quotPermAction p U hU)

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The action of `λ ∈ Λ` as a finite sum over `Γ ⧸ U`. -/
theorem lamAct_apply_apply (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) [Fintype (Gamma ρ ⧸ U.toSubgroup)] (l : Lam ρ p)
    (x : Gamma ρ ⧸ H → ℤ_[p]) :
    lamAct p U hU l x = ∑ g : Gamma ρ ⧸ U.toSubgroup,
      (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U l).coeff g • quotPermAction p U hU g x := by
  rw [lamAct, specializeQuotient, AlgHom.comp_apply, MonoidAlgebra.lift_apply,
    Finsupp.sum_fintype _ _ fun g ↦ by simp, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The action of `Λ` on `ℤ_p[Γ/H]` does not depend on the open normal subgroup `U ≤ H`. -/
theorem lamAct_eq (U V : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) (hV : V.toSubgroup ≤ H) : lamAct p U hU = lamAct p V hV :=
  specializeQuotient_eq _ _ fun _ ↦ rfl

/-- **Specialization at `x`**, `λ ↦ λ • x`, as a continuous linear map `Λ → ℤ_p[Γ/H]`. -/
def specCLM (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) (x : Gamma ρ ⧸ H → ℤ_[p]) :
    Lam ρ p →L[ℤ_[p]] (Gamma ρ ⧸ H → ℤ_[p]) where
  toLinearMap := (LinearMap.applyₗ x).comp (lamAct p U hU).toLinearMap
  cont := by
    let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
    change Continuous fun l ↦ lamAct p U hU l x
    simp only [lamAct_apply_apply]
    exact continuous_finsetSum _ fun g _ ↦
      (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] (Gamma ρ) U g).smul continuous_const

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem specCLM_apply (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) (x : Gamma ρ ⧸ H → ℤ_[p]) (l : Lam ρ p) :
    specCLM p U hU x l = lamAct p U hU l x :=
  rfl

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **Specialization** `Λ(1) → ℤ_p[T/q](1)` at `x ∈ ℤ_p[T/q]`: `λ ↦ λ • x`, with `Λ` acting through
the finite quotient `Γ ⧸ U`. For `x` the basis vector at the origin this is "send a group element
in `Λ` to the basis vector at its translate of `0` in `ℤ_p[T_n]`, using the affine action" (draft
§5, splitglobal.tex l.132–134); for `x` a basis vector it is `δ_β ↦ ρ_n(β)x` (l.446). It does
not depend on `U` (`IntegralMeasure.specializeQuotient_eq`). -/
def spec (q : ℕ) (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
    (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) : lambdaRep p s χ ⟶ levelRep p s χ q :=
  TopRep.ofHom
    { toContinuousLinearMap := specCLM p U hU x
      isIntertwining' := fun y ↦ by
        refine ContinuousLinearMap.ext fun l ↦ ?_
        change lamAct p U hU (((χ (OuterPullback.proj ρ y) : ℤ_[p]ˣ) : ℤ_[p]) •
            (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (AbelianSplitting.toGammaHom ρ s y) * l)) x =
          ((χ (OuterPullback.proj ρ y) : ℤ_[p]ˣ) : ℤ_[p]) •
            gammaPermAction p _ (AbelianSplitting.toGammaHom ρ s y) (lamAct p U hU l x)
        rw [map_smul, LinearMap.smul_apply, map_mul, lamAct, specializeQuotient_of]
        rfl }

omit [IsTopologicalGroup G] in
/-- Specialization does not depend on the open normal subgroup `U`. -/
theorem spec_eq (q : ℕ) (U V : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
    (hV : V.toSubgroup ≤ gammaLevel ρ q) (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) :
    spec p s χ q U hU x = spec p s χ q V hV x := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  change lamAct p U hU l x = lamAct p V hV l x
  rw [lamAct_eq p U V hU hV]

omit [IsTopologicalGroup G] in
/-- Specialization after right multiplication by `μ` is specialization at `μ • x`. -/
theorem rightMul_comp_spec (μ : Lam ρ p) (q : ℕ) (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ gammaLevel ρ q) (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) :
    rightMul p s χ μ ≫ spec p s χ q U hU x = spec p s χ q U hU (lamAct p U hU μ x) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  change lamAct p U hU (l * μ) x = lamAct p U hU l (lamAct p U hU μ x)
  rw [map_mul]
  rfl

omit [IsTopologicalGroup G] in
/-- Specialization commutes with the pushforward between levels. -/
theorem spec_comp_levelPush {q q' : ℕ} (h : q ∣ q') [Finite (Gamma ρ ⧸ gammaLevel ρ q')]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q')
    (x : Gamma ρ ⧸ gammaLevel ρ q' → ℤ_[p]) :
    spec p s χ q' U hU x ≫ levelPush p s χ h =
      spec p s χ q U (hU.trans (gammaLevel_le_of_dvd h))
        ((gammaPush p (gammaLevel_le_of_dvd h)).hom.toContinuousLinearMap x) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  change (gammaPush p (gammaLevel_le_of_dvd h)).hom.toContinuousLinearMap (lamAct p U hU l x) =
    lamAct p U _ l ((gammaPush p (gammaLevel_le_of_dvd h)).hom.toContinuousLinearMap x)
  rw [lamAct_apply_apply, lamAct_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul]
  congr 1
  induction g using QuotientGroup.induction_on with
  | H g =>
    exact congrArg (fun f ↦ f x) ((gammaPush p (gammaLevel_le_of_dvd h)).hom.isIntertwining' g)

end Spec

section Cohomology

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The zero map of coefficients induces the zero map on continuous cohomology. -/
theorem ContinuousCohomology.map_zero_coeff (φ : H →ₜ* G) {X : TopRep k G} {Y : TopRep k H}
    (n : ℕ) : ContinuousCohomology.map φ (0 : TopRep.res (φ : H →* G) X ⟶ Y) n = 0 := by
  have h : ∀ i, ContinuousCohomology.resolutionMap φ (0 : TopRep.res (φ : H →* G) X ⟶ Y) i = 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [ContinuousCohomology.resolutionMap_succ, ih]
      ext F x
      rfl
  have hc : ContinuousCohomology.cochainsMap φ (0 : TopRep.res (φ : H →* G) X ⟶ Y) = 0 := by
    ext i : 1
    rw [ContinuousCohomology.cochainsMap_f, h]
    rfl
  simp only [ContinuousCohomology.map, hc, HomologicalComplex.homologyMap_zero]

/-- Continuous cohomology is functorial in the coefficients. -/
theorem ContinuousCohomology.map_id_comp {X Y Z : TopRep k G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (f ≫ g) n =
      ContinuousCohomology.map (ContinuousMonoidHom.id G) f n ≫
        ContinuousCohomology.map (ContinuousMonoidHom.id G) g n :=
  ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g n

/-- Restriction commutes with maps of coefficients. -/
theorem ContinuousCohomology.map_comp_res (φ : H →ₜ* G) {X Y : TopRep k G} (f : X ⟶ Y) (n : ℕ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) f n ≫
        ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : H →* G) Y)) n =
      ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : H →* G) X)) n ≫
        ContinuousCohomology.map (ContinuousMonoidHom.id H)
          ((TopRep.resFunctor (φ : H →* G)).map f) n :=
  (ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) φ f (𝟙 _) n).symm.trans
    (ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id H) (𝟙 _)
      ((TopRep.resFunctor (φ : H →* G)).map f) n)

/-- The zero map of coefficients induces the zero map on continuous cohomology. -/
theorem ContinuousCohomology.map_id_zero {X Y : TopRep k G} (n : ℕ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (0 : X ⟶ Y) n = 0 :=
  ContinuousCohomology.map_zero_coeff _ n

end Cohomology

section Link

open scoped Semidirect

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (s : AbelianSplitting ρ)

/-- The map `Δ → Γ`, `d ↦ (d̄, 1)`. -/
abbrev geomToGamma : D →* Gamma ρ :=
  (AbelianSplitting.toGammaHom ρ s).comp (OuterPullback.incl ρ)

omit [IsTopologicalGroup G] in
theorem geomToGamma_apply (d : D) :
    geomToGamma s d = SemidirectProduct.inl (d : TopologicalAbelianization D) := by
  refine SemidirectProduct.ext ?_ (Subtype.ext ?_)
  · change (s.toHom (OuterPullback.incl ρ d)).left = _
    rw [AbelianSplitting.toHom_incl]
    rfl
  · change ((toGamma ρ (s.toHom (OuterPullback.incl ρ d))).right :
      ContinuousAut (TopologicalAbelianization D)) = _
    rw [coe_toGamma_right, AbelianSplitting.toHom_incl, SemidirectProduct.right_inl, map_one,
      map_one]
    rfl

variable (ρ) in
/-- **The geometric level subgroup** `Δ ∩ s⁻¹(T^q ⋊ G)`: the preimage of `T^q` in `Δ`, the
geometric fundamental group of the cover `C_n` for `q = p^n`. It is
`(s.levelSubgroup q).comap (incl ρ)` of #737. -/
abbrev geomLevel (q : ℕ) : Subgroup D := (gammaLevel ρ q).comap (geomToGamma s)

omit [IsTopologicalGroup G] in
/-- `Δ` meets every coset of `gammaLevel ρ q`. -/
theorem exists_geomToGamma_inv_mul_mem (q : ℕ) (γ : Gamma ρ) :
    ∃ d, (geomToGamma s d)⁻¹ * γ ∈ gammaLevel ρ q := by
  obtain ⟨d, hd⟩ := QuotientGroup.mk'_surjective _ γ.left
  refine ⟨d, ?_⟩
  change ((geomToGamma s d)⁻¹ * γ).left ∈ powSubgroup (TopologicalAbelianization D) q
  rw [geomToGamma_apply, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, inv_one, map_one, MulAut.one_apply,
    SemidirectProduct.inv_right, SemidirectProduct.right_inl, inv_one, map_one, MulAut.one_apply]
  change (QuotientGroup.mk' _ d)⁻¹ * γ.left ∈ _
  rw [hd, inv_mul_cancel]
  exact one_mem _

variable (ρ) in
/-- The bijection `Δ / geomLevel ≃ Γ / gammaLevel`, `d ↦ d̄`. -/
def geomLevelEquiv (q : ℕ) : D ⧸ geomLevel ρ s q ≃ Gamma ρ ⧸ gammaLevel ρ q :=
  Equiv.ofBijective
    (Quotient.map' (geomToGamma s) fun d d' h ↦ by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      simpa using h)
    ⟨by
      rintro ⟨d⟩ ⟨d'⟩ h
      change ((geomToGamma s d : Gamma ρ) : Gamma ρ ⧸ gammaLevel ρ q) = geomToGamma s d' at h
      refine QuotientGroup.eq.mpr ?_
      rw [QuotientGroup.eq] at h
      simpa using h,
    by
      rintro ⟨γ⟩
      obtain ⟨d, hd⟩ := exists_geomToGamma_inv_mul_mem s q γ
      exact ⟨(d : D ⧸ geomLevel ρ s q), QuotientGroup.eq.mpr hd⟩⟩

omit [IsTopologicalGroup G] in
theorem geomLevelEquiv_mk (q : ℕ) (d : D) :
    geomLevelEquiv ρ s q d = (geomToGamma s d : Gamma ρ ⧸ gammaLevel ρ q) :=
  rfl

omit [IsTopologicalGroup G] in
theorem geomLevelEquiv_smul (q : ℕ) (d : D) (y : D ⧸ geomLevel ρ s q) :
    geomLevelEquiv ρ s q (d • y) = geomToGamma s d • geomLevelEquiv ρ s q y := by
  induction y using QuotientGroup.induction_on with
  | H y => simp [geomLevelEquiv_mk]

instance (q : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)] : (geomLevel ρ s q).FiniteIndex :=
  have := Finite.of_equiv _ (geomLevelEquiv ρ s q).symm
  Subgroup.finiteIndex_of_finite_quotient

variable (p : ℕ) [Fact p.Prime] (χ : G →* ℤ_[p]ˣ)

/-- **The level module restricted to `Δ` is a permutation module of `Δ`**: `ℤ_p[T/q](1)` as a
`Δ`-module is `ℤ_p[Δ/geomLevel]`; the twist is trivial on `Δ`. -/
def levelRepResIso (q : ℕ) :
    TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelRep p s χ q) ≅
      permRep ℤ_[p] ℤ_[p] (geomLevel ρ s q) where
  hom := TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun y ↦ ContinuousLinearMap.proj (geomLevelEquiv ρ s q y)
      isIntertwining' := fun d ↦ by
        ext φ y
        change (((χ (OuterPullback.proj ρ (OuterPullback.incl ρ d)) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((geomToGamma s d)⁻¹ • geomLevelEquiv ρ s q y)) =
          φ (geomLevelEquiv ρ s q (d⁻¹ • y))
        rw [OuterPullback.proj_incl, map_one, Units.val_one, one_smul, geomLevelEquiv_smul,
          map_inv] }
  inv := TopRep.ofHom
    { toContinuousLinearMap :=
        ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj ((geomLevelEquiv ρ s q).symm x)
      isIntertwining' := fun d ↦ by
        ext φ x
        change φ (d⁻¹ • (geomLevelEquiv ρ s q).symm x) =
          ((χ (OuterPullback.proj ρ (OuterPullback.incl ρ d)) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((geomLevelEquiv ρ s q).symm ((geomToGamma s d)⁻¹ • x))
        rw [OuterPullback.proj_incl, map_one, Units.val_one, one_smul]
        congr 1
        rw [eq_comm, Equiv.symm_apply_eq, geomLevelEquiv_smul, Equiv.apply_symm_apply,
          map_inv] }
  hom_inv_id := by
    ext φ x
    change φ (geomLevelEquiv ρ s q ((geomLevelEquiv ρ s q).symm x)) = φ x
    rw [Equiv.apply_symm_apply]
  inv_hom_id := by
    ext φ y
    change φ ((geomLevelEquiv ρ s q).symm (geomLevelEquiv ρ s q y)) = φ y
    rw [Equiv.symm_apply_apply]

end Link

section GeomDegree

open scoped Semidirect

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

variable (ρ) in
/-- **Restriction to the geometric group**, `Hⁿ(Π, M) → Hⁿ(Δ, M)`. -/
abbrev resGeom (M : TopRep ℤ_[p] (OuterPullback ρ)) (n : ℕ) :
    continuousCohomology n M ⟶
      continuousCohomology n (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) M) :=
  ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) n

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
theorem gammaLevel_one : gammaLevel ρ 1 = ⊤ :=
  eq_top_iff.mpr fun γ _ ↦ Subgroup.subset_closure ⟨γ.left, pow_one _⟩

/-- **The specialized classes have geometric degree zero** (draft §5, splitglobal.tex l.156–160):
if the coefficients of `x ∈ ℤ_p[T/q]` sum to zero, the specialization of any `c ∈ 𝒞` at `x`
restricts to zero on `Δ`. "On the last term of (eq:metrogeo) pushforward to level zero is an
isomorphism, by geometric trace, and at level zero the difference vanishes." The geometric trace
is the hypothesis `hinj`; for `Δ = GeomProP K F p` it is `bijective_sum_two` (SG). -/
theorem resGeom_spec_eq_zero (q : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
    (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) (hx : ∑ᶠ y, x y = 0)
    (hinj : Function.Injective (ContinuousCohomology.map (ContinuousMonoidHom.id D)
      (X := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelRep p s χ q))
      ((TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
        (levelPush p s χ (one_dvd q))) 2).hom)
    (c : metroCohomology p s χ) :
    (resGeom ρ p (levelRep p s χ q) 2).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (X := lambdaRep p s χ)
        (spec p s χ q U hU x) 2).hom c) = 0 := by
  let _ := Fintype.ofFinite (Gamma ρ ⧸ gammaLevel ρ q)
  have hpush : (gammaPush p (gammaLevel_le_of_dvd (one_dvd q))).hom.toContinuousLinearMap x =
      0 := by
    funext y
    have hy : ∀ z, Subgroup.quotientMapOfLE (gammaLevel_le_of_dvd (one_dvd q)) z = y := by
      intro z
      induction z using QuotientGroup.induction_on with
      | H z =>
        induction y using QuotientGroup.induction_on with
        | H y =>
          refine QuotientGroup.eq.mpr ?_
          rw [gammaLevel_one]
          trivial
    simp only [gammaPush, TopRep.hom_ofHom, ContinuousLinearMap.pi_apply, sum_apply, hy,
      ite_true, ContinuousLinearMap.proj_apply]
    rw [← finsum_eq_sum_of_fintype]
    convert hx
  have hzero : spec p s χ q U hU x ≫ levelPush p s χ (one_dvd q) = 0 := by
    rw [spec_comp_levelPush, hpush]
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun l ↦ ?_
    exact map_zero (lamAct p U _ l)
  have h2 : ContinuousCohomology.map (ContinuousMonoidHom.id _) (X := lambdaRep p s χ)
      (spec p s χ q U hU x) 2 ≫
      resGeom ρ p (levelRep p s χ q) 2 ≫
        ContinuousCohomology.map (ContinuousMonoidHom.id D)
          (X := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelRep p s χ q))
          ((TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
            (levelPush p s χ (one_dvd q))) 2 = 0 := by
    rw [← ContinuousCohomology.map_comp_res, ← Category.assoc,
      ← ContinuousCohomology.map_id_comp]
    erw [hzero, ContinuousCohomology.map_zero_coeff, Limits.zero_comp]
  apply hinj
  rw [map_zero]
  simpa using congrArg (fun f ↦ f.hom c) h2

end GeomDegree

section Trace

open scoped Semidirect

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
theorem gammaLevel_one_eq (a b : Gamma ρ) :
    (a : Gamma ρ ⧸ gammaLevel ρ 1) = (b : Gamma ρ ⧸ gammaLevel ρ 1) :=
  QuotientGroup.eq.mpr (by rw [gammaLevel_one]; trivial)

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
theorem subsingleton_gammaLevel_one : Subsingleton (Gamma ρ ⧸ gammaLevel ρ 1) :=
  ⟨fun a b ↦ by
    induction a using QuotientGroup.induction_on with
    | H a =>
      induction b using QuotientGroup.induction_on with
      | H b => exact gammaLevel_one_eq a b⟩

/-- Evaluation at the unique point of `T/1`, a map of `Δ`-modules `ℤ_p[T/1](1) → ℤ_p`. -/
def levelEvalOne :
    TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelRep p s χ 1) ⟶
      trivialRep ℤ_[p] ℤ_[p] D :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.proj ((1 : Gamma ρ) : Gamma ρ ⧸ gammaLevel ρ 1)
      isIntertwining' := fun d ↦ by
        ext φ
        change ((χ (OuterPullback.proj ρ (OuterPullback.incl ρ d)) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((geomToGamma s d)⁻¹ • ((1 : Gamma ρ) : Gamma ρ ⧸ gammaLevel ρ 1)) =
          φ ((1 : Gamma ρ) : Gamma ρ ⧸ gammaLevel ρ 1)
        rw [OuterPullback.proj_incl, map_one, Units.val_one, one_smul,
          MulAction.Quotient.smul_mk]
        exact congrArg φ (gammaLevel_one_eq _ _) }

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The pushforward to level one is the trace of `Δ`, under `levelRepResIso`. -/
theorem levelPush_comp_levelEvalOne (q : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)] :
    (TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
        (levelPush p s χ (one_dvd q)) ≫ levelEvalOne p s χ =
      (levelRepResIso s p χ q).hom ≫ permRep.sum (geomLevel ρ s q) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  have : Subsingleton (Gamma ρ ⧸ gammaLevel ρ 1) := subsingleton_gammaLevel_one
  let _ := Fintype.ofFinite (Gamma ρ ⧸ gammaLevel ρ q)
  let _ := Fintype.ofFinite (D ⧸ geomLevel ρ s q)
  simp only [levelEvalOne, levelPush, twistMap, gammaPush, levelRepResIso, permRep.sum,
    TopRep.hom_comp, TopRep.hom_ofHom, eq_iff_true_of_subsingleton, ite_true]
  change (∑ x : Gamma ρ ⧸ gammaLevel ρ q, ContinuousLinearMap.proj (R := ℤ_[p])
      (φ := fun _ : Gamma ρ ⧸ gammaLevel ρ q ↦ ℤ_[p]) x) φ =
    (∑ y : D ⧸ geomLevel ρ s q, ContinuousLinearMap.proj (R := ℤ_[p])
      (φ := fun _ : D ⧸ geomLevel ρ s q ↦ ℤ_[p]) y) (fun y ↦ φ (geomLevelEquiv ρ s q y))
  simp only [sum_apply, ContinuousLinearMap.proj_apply]
  exact (Fintype.sum_equiv (geomLevelEquiv ρ s q) _ _ fun _ ↦ rfl).symm

omit [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- **The geometric trace gives the injectivity in `resGeom_spec_eq_zero`**: if the trace
`ℤ_p[Δ/geomLevel] → ℤ_p` is injective on `H²(Δ, ·)`, so is the pushforward of `ℤ_p[T/q](1)` to
level one. -/
theorem injective_levelPush (q : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
    (hsum : Function.Injective (ContinuousCohomology.map (ContinuousMonoidHom.id D)
      (X := permRep ℤ_[p] ℤ_[p] (geomLevel ρ s q)) (permRep.sum (geomLevel ρ s q)) 2).hom) :
    Function.Injective (ContinuousCohomology.map (ContinuousMonoidHom.id D)
      (X := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelRep p s χ q))
      ((TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
        (levelPush p s χ (one_dvd q))) 2).hom := by
  have hcomp := ContinuousCohomology.map_id_comp
    ((TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
      (levelPush p s χ (one_dvd q))) (levelEvalOne p s χ) 2
  erw [levelPush_comp_levelEvalOne p s χ q, ContinuousCohomology.map_id_comp] at hcomp
  have hid : ContinuousCohomology.map (ContinuousMonoidHom.id D) (levelRepResIso s p χ q).hom 2 ≫
      ContinuousCohomology.map (ContinuousMonoidHom.id D)
        (X := permRep ℤ_[p] ℤ_[p] (geomLevel ρ s q)) (levelRepResIso s p χ q).inv 2 = 𝟙 _ := by
    rw [← ContinuousCohomology.map_id_comp]
    erw [Iso.hom_inv_id]
    exact ContinuousCohomology.map_id _ 2
  have hE : Function.Injective
      (ContinuousCohomology.map (ContinuousMonoidHom.id D)
        (X := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelRep p s χ q))
        (levelRepResIso s p χ q).hom 2).hom := by
    intro u v huv
    have h := congrArg
      (ContinuousCohomology.map (ContinuousMonoidHom.id D)
        (X := permRep ℤ_[p] ℤ_[p] (geomLevel ρ s q)) (levelRepResIso s p χ q).inv 2).hom huv
    have hu := congrArg (fun f ↦ f.hom u) hid
    have hv := congrArg (fun f ↦ f.hom v) hid
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply, TopModuleCat.hom_id,
      ContinuousLinearMap.id_apply] at hu hv
    rw [← hu, ← hv, h]
  intro a b hab
  refine hE (hsum ?_)
  have h1 := congrArg (fun f ↦ f.hom a) hcomp
  have h2 := congrArg (fun f ↦ f.hom b) hcomp
  simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1, h2, hab]

end Trace

section GeomProP

open scoped Semidirect

variable {K F : Type} [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **Geometric degree zero for the curve** (draft §5, splitglobal.tex l.156–160): for
`Δ = GeomProP K F p` and a continuous outer action, the specialization of any `c ∈ 𝒞` at an
`x ∈ ℤ_p[T/q]` whose coefficients sum to zero restricts to zero on `Δ`. From
`resGeom_spec_eq_zero` and the geometric trace `bijective_sum_two` (SG, #702). -/
theorem resGeom_spec_eq_zero_geomProP [CharZero F] (hF : IsCurveFunctionField K F)
    (hg : 1 ≤ genus K F) (hρ : Continuous ρ) (q : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
    (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) (hx : ∑ᶠ y, x y = 0) (c : metroCohomology p s χ) :
    (resGeom ρ p (levelRep p s χ q) 2).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (X := lambdaRep p s χ)
        (spec p s χ q U hU x) 2).hom c) = 0 := by
  have hc : Continuous (geomToGamma s) :=
    (AbelianSplitting.continuous_toGammaHom ρ s hρ).comp (OuterPullback.continuous_incl ρ)
  have hopen : IsOpen (geomLevel ρ s q : Set (GeomProP K F p)) :=
    Subgroup.isOpen_mono (Subgroup.comap_mono hU) (U.isOpen.preimage hc)
  exact resGeom_spec_eq_zero p s χ q U hU x hx
    (injective_levelPush p s χ q (bijective_sum_two p hF hg (geomLevel ρ s q) hopen).1) c

end GeomProP

end SectionConjecture

end
