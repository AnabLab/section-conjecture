import SectionConjecture.PartI.KummerPairs

/-!
# Global Kummer pairs are natural for `π₁(X)`

Ingredients of `IsGlobalKummerPair.galois` (`KummerComparison.lean`; draft §5, splitglobal.tex
l.151–152, "The induced arithmetic action is that of the pointed cover").
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre

open scoped Semidirect TensorProduct

section Shapiro

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [TotallyDisconnectedSpace (geomKernel ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  (m : ℕ) [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hH : IsOpen (H : Set (Gamma ρ))) (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

omit [CompactSpace D] [TotallyDisconnectedSpace (geomKernel ρ)] [Finite (Gamma ρ ⧸ H)] in
variable {s H} in
/-- Conjugation by `x ∈ Π` preserves the stabilizer `Δ_H` when `s(x) ∈ H`. -/
theorem inverseConjugationHom_mem_levelStab {x : OuterPullback ρ}
    (hx : AbelianSplitting.toGammaHom ρ s x ∈ H) {u : geomKernel ρ} (hu : u ∈ levelStab s H) :
    Subgroup.inverseConjugationHom (geomKernel ρ) x u ∈ levelStab s H := by
  rw [mem_levelStab, Subgroup.inverseConjugationHom_apply]
  change AbelianSplitting.toGammaHom ρ s (x⁻¹ * (u : OuterPullback ρ) * x) ∈ H
  rw [map_mul, map_mul, map_inv]
  exact H.mul_mem (H.mul_mem (H.inv_mem hx) hu) hx

/-- **Shapiro and the action of `Π`**: if `s(x) ∈ H` fixes the origin of `Γ/H`, then the Shapiro
character of `x • v` is `u ↦ χ(x) Sh(v)(x⁻¹ u x)`. -/
theorem levelShapiro_smul {x : OuterPullback ρ} (hx : AbelianSplitting.toGammaHom ρ s x ∈ H)
    (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) (u : levelStab s H) :
    Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG
        ((x : OuterPullback ρ ⧸ geomKernel ρ) • v)) u) =
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
        Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG v)
          ⟨Subgroup.inverseConjugationHom (geomKernel ρ) x u,
            inverseConjugationHom_mem_levelStab hx u.2⟩) := by
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have := compactSpace_geomKernel ρ
  change H1 (geomKernel ρ) (LevelMod p s χ H m) at v
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    change Multiplicative.toAdd (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG
      (explicitConj1 (geomKernel ρ) x (c : H1 (geomKernel ρ) (LevelMod p s χ H m)))) u) = _
    rw [explicitConj1_apply_eq_smul, smul_mk, levelShapiro_mk, levelShapiro_mk,
      cocyclesMap1_apply, DistribSMul.toAddMonoidHom_apply, LevelMod.smul_apply,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    congr 2
    rw [QuotientGroup.eq, inv_inv, mul_one]
    exact hx

end Shapiro

section Point

open Limits

/-- Every `k`-point of `X_k` is `rationalPointOfSpec q` for its projection `q : Spec k → X`. -/
theorem SmoothProjCurve.exists_rationalPointOfSpec_eq {K k : Type} [Field K] [Field k]
    [Algebra K k] (X : SmoothProjCurve K) (y : X.Point k) :
    ∃ q : SAV.spec K k ⟶ X.toOver, X.rationalPointOfSpec q = y := by
  have hy : y.left ≫ pullback.snd _ _ = 𝟙 _ := Over.w y
  refine ⟨Over.homMk (y.left ≫ pullback.fst _ _) ?_, ?_⟩
  · change (y.left ≫ pullback.fst _ _) ≫ X.toOver.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap K k))
    rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.id_comp]
  · ext1
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans hy.symm

end Point

section Generic

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k] [Field L]
  [Algebra (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L]

/-- A ring map composed with `extendConstants σ` (the extension of `σ ⊗ 1` to
`L = Frac(k ⊗_K E)`) is determined by its values on pure tensors. -/
theorem ConstantExtension.comp_extendConstants_eq {T : Type} [CommRing T] (σ : Gal(k/K))
    (φ ψ : L →+* T)
    (h : ∀ (a : k) (x : E), φ (algebraMap (k ⊗[K] E) L (σ a ⊗ₜ x)) =
      ψ (algebraMap (k ⊗[K] E) L (a ⊗ₜ x))) :
    φ.comp (ConstantExtension.extendConstants (E := E) (L := L) σ).toRingHom = ψ := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (k ⊗[K] E)) (RingHom.ext fun w ↦ ?_)
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, ConstantExtension.extendConstants_algebraMap,
      ConstantExtension.congr_refl_tmul]
    exact h a x
  | add w w' hw hw' => rw [map_add, map_add, hw, hw']

end Generic

section Field

variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p n : ℕ}

/-- **An element of `Gal(Ω/F)` over `f(G_K)·Δ_n` fixes `F_n`**, the fixed field of
`coverSubgroup f p n`. -/
theorem apply_eq_of_mem_coverSubgroup {γ : Gal(Ω F/F)}
    (hγ : (γ : Pi1 K F) ∈ coverSubgroup f p n) {x : Ω F} (hx : x ∈ coverField f p n) :
    γ x = x :=
  (IntermediateField.mem_fixedField_iff _ _).mp hx γ hγ

open ConstantExtension in
/-- **`γ` acts on `K̄ · F_n` as `g ⊗ 1`**: if `γ ∈ Gal(Ω/F)` fixes `F_n`, it acts on
`K̄ · F_n = Frac(K̄ ⊗_K F_n)` as `extendConstants` of its restriction `g = res γ` to `K̄`. -/
theorem coe_extendConstants_coverGeomField
    [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)]
    (γ : Gal(Ω F/F)) (hfix : ∀ x ∈ coverField f p n, γ x = x) (z : coverGeomField f p n) :
    ((extendConstants (E := coverField f p n) (L := coverGeomField f p n) (res K F γ) z :
      coverGeomField f p n) : Ω F) = γ (z : Ω F) := by
  have key := comp_extendConstants_eq (E := coverField f p n) (L := coverGeomField f p n)
    (res K F γ) (coverGeomField f p n).val.toRingHom
    (γ.toRingHom.comp (coverGeomField f p n).val.toRingHom) fun c x ↦ by
      change algebraMap (Kbar K F) (Ω F) (res K F γ c) * (x : Ω F) =
        γ (algebraMap (Kbar K F) (Ω F) c * (x : Ω F))
      rw [map_mul, hfix x x.2]
      exact congrArg (· * (x : Ω F)) (res_apply_coe K F γ c)
  exact DFunLike.congr_fun key z

end Field

section Kummer

open Standard.GeometricTower

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)] (hH : IsOpen (H : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)
  (r : Pi1 K F →* G) (hr : ρ.comp r = outerPi1 K F p)

omit [CharZero F] [Fact p.Prime] in
/-- **Conjugation in `Gal(Ω/F)` and in `Π`**: the image in `incl Δ` of `γ⁻¹ σ γ` is the
conjugate of that of `σ` by the image of `γ` in `Π` (`project_conj`). -/
theorem inclK_project_conj (γ : Gal(Ω F/F)) (σ : (res K F).ker) :
    inclK (ρ := ρ) (project K F p (MulAut.conjNormal γ⁻¹ σ)) =
      Subgroup.inverseConjugationHom (geomKernel ρ) (toDescended ρ r hr (γ : Pi1 K F))
        (inclK (project K F p σ)) := by
  rw [Subgroup.inverseConjugationHom_apply]
  apply Subtype.ext
  change OuterPullback.incl ρ (project K F p (MulAut.conjNormal γ⁻¹ σ)) =
    (toDescended ρ r hr (γ : Pi1 K F))⁻¹ * OuterPullback.incl ρ (project K F p σ) *
      toDescended ρ r hr (γ : Pi1 K F)
  rw [project_conj, ← act_toDescended ρ r hr, ← OuterPullback.mul_incl_mul_inv,
    map_inv (QuotientGroup.mk' (inertiaKernel K F)), QuotientGroup.mk'_apply, map_inv, inv_inv]

variable {s H r hr} in
omit [CharZero F] [Fact p.Prime] [Finite (Gamma ρ ⧸ H)] in
/-- If `γ ∈ Gal(Ω/F)` maps into `H` under `Π → Γ`, conjugation by `γ` preserves the preimage of
`Δ_H` in `Gal(Ω/F)`. -/
theorem conj_mem_geomPreimage {γ : Gal(Ω F/F)}
    (hγ : AbelianSplitting.toGammaHom ρ s (toDescended ρ r hr (γ : Pi1 K F)) ∈ H)
    {σ : Gal(Ω F/F)} (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    γ⁻¹ * σ * γ ∈ geomPreimage K F p (geomStab s H) := by
  obtain ⟨hσ₀, hσ₁⟩ := (mem_geomPreimage _).mp hσ
  have he : ((MulAut.conjNormal γ⁻¹ (⟨σ, hσ₀⟩ : (res K F).ker) : (res K F).ker) :
      Gal(Ω F/F)) = γ⁻¹ * σ * γ := by
    rw [MulAut.conjNormal_apply, inv_inv]
  rw [← he]
  refine (mem_geomPreimage _).mpr ⟨(MulAut.conjNormal γ⁻¹ (⟨σ, hσ₀⟩ : (res K F).ker)).2, ?_⟩
  change inclK (project K F p (MulAut.conjNormal γ⁻¹ (⟨σ, hσ₀⟩ : (res K F).ker))) ∈
    levelStab s H
  rw [inclK_project_conj r hr γ ⟨σ, hσ₀⟩]
  exact inverseConjugationHom_mem_levelStab hγ hσ₁

variable {s H r hr} in
/-- **The Shapiro character of a translate, at a conjugate**: if `γ ∈ Gal(Ω/F)` maps into `H`
under `Π → Γ`, then `Sh(γ • v)(σ̄) = χ(γ) Sh(v)(γ⁻¹ σ γ)` (`levelShapiro_smul`,
`inclK_project_conj`). -/
theorem stabValue_smul {γ : Gal(Ω F/F)}
    (hγ : AbelianSplitting.toGammaHom ρ s (toDescended ρ r hr (γ : Pi1 K F)) ∈ H) (m : ℕ)
    (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) {σ : Gal(Ω F/F)}
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    stabValue s χ hD hρ hχ H hH hHG m
        ((toDescended ρ r hr (γ : Pi1 K F) : OuterPullback ρ ⧸ geomKernel ρ) • v) σ hσ =
      PadicInt.toZModPow m ((χ (r γ) : ℤ_[p]ˣ) : ℤ_[p]) *
        stabValue s χ hD hρ hχ H hH hHG m v (γ⁻¹ * σ * γ) (conj_mem_geomPreimage hγ hσ) := by
  have := totallyDisconnectedSpace_geomKernel ρ hD
  unfold stabValue
  rw [levelShapiro_smul p s χ H m hρ hχ hH hHG hγ, proj_toDescended]
  refine congrArg (fun u ↦ _ * Multiplicative.toAdd (Additive.toMul
    (levelShapiro p s χ H m hρ hχ hH hHG v) u)) (Subtype.ext ?_)
  refine (inclK_project_conj r hr γ _).symm.trans (congrArg (fun d ↦ inclK (project K F p d))
    (Subtype.ext ?_))
  rw [MulAut.conjNormal_apply, inv_inv]

variable {s H r hr} in
/-- **Kummer pairs are transported by `Gal(Ω/F)`**: if `a` has the Kummer character `ζ_m^{Sh(v)}`
(`HasShapiroKummer`), and `γ ∈ Gal(Ω/F)` maps into `H` under `Π → Γ` and acts on `ζ_m` through
`χ(γ)`, then `γ a` has the Kummer character `ζ_m^{Sh(γ • v)}`. For a `p^m`-th root `α` of `γ a`,
`σ α = γ (σ' (γ⁻¹ α))` with `σ' = γ⁻¹ σ γ`, and `Sh(γ • v)(σ) = χ(γ) Sh(v)(σ')`
(`stabValue_smul`). -/
theorem HasShapiroKummer.map {γ : Gal(Ω F/F)}
    (hγ : AbelianSplitting.toGammaHom ρ s (toDescended ρ r hr (γ : Pi1 K F)) ∈ H)
    (ζ : ℕ → Ω F) {m : ℕ} (hζ : ζ m ^ (p ^ m) = 1)
    (hγζ : γ (ζ m) = ζ m ^ (PadicInt.toZModPow m ((χ (r γ) : ℤ_[p]ˣ) : ℤ_[p])).val)
    {v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V} {a : Ω F}
    (ha : HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m v a) :
    HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m
      ((toDescended ρ r hr (γ : Pi1 K F) : OuterPullback ρ ⧸ geomKernel ρ) • v) (γ a) := by
  intro α hα σ hσ
  have hinv (z : Ω F) : γ (γ⁻¹ z) = z := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hβ : (γ⁻¹ α) ^ (p ^ m) = a := by
    rw [← map_pow, hα, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have h1 := ha (γ⁻¹ α) hβ (γ⁻¹ * σ * γ) (conj_mem_geomPreimage hγ hσ)
  have h2 : σ α = γ ((γ⁻¹ * σ * γ) (γ⁻¹ α)) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hinv, hinv]
  rw [h2, h1, map_mul, map_pow, hγζ, hinv, stabValue_smul (hγ := hγ), ← pow_mul, ZMod.val_mul,
    ← pow_eq_pow_mod _ hζ]

end Kummer

section Abel

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p) (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K)
  (hE : ∀ n, IsCurveFunctionField K (coverField f p n))

open ConstantExtension in
/-- **The Abel–Jacobi sums of `K̄ · F_n` are Galois equivariant**: for `g ∈ G_K`, acting on
`K̄ · F_n = Frac(K̄ ⊗_K F_n)` as `g ⊗ 1` (`extendConstants`), and a divisor `D` of degree zero,
`Σ g D = g (Σ D)` in `J_n(K̄)`. The Abel–Jacobi value of `g R` is `g` of that of `R`, up to a
constant (`tensorCentre_transport`, `abelValue_specMap`), and the constant drops out of the sums
over divisors of degree zero (`abelSum_transport_add`). -/
theorem abelSum_coverAbel_transport (n : ℕ)
    [IsFractionRing (Kbar K F ⊗[K] coverField f p n) (coverGeomField f p n)] (g : GK K F)
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) (hD : TauCeti.Divisor.degree D = 0) :
    AbelKummer.abelSum (coverAbel 𝒞 ι hE n) (AbelKummer.transport g.toRingEquiv
        (extendConstants (E := coverField f p n) (L := coverGeomField f p n) g)
        (extendConstants_algebraMap_const g) D) =
      (ofTC (𝒞.𝒥 n).J).map g.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D) := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hL := isFunctionField_coverGeomField (hE n)
  obtain ⟨q₀, hq₀⟩ := (𝒞.C n).exists_rationalPointOfSpec_eq
    (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n))
  have hα (R : TauCeti.Place (Kbar K F) (coverGeomField f p n)) :
      coverAbel 𝒞 ι hE n (TauCeti.Place.equivOfRingEquiv g.toRingEquiv
        (extendConstants (E := coverField f p n) (L := coverGeomField f p n) g)
        (extendConstants_algebraMap_const g) R) =
      (ofTC (𝒞.𝒥 n).J).map g.toAlgHom (coverAbel 𝒞 ι hE n R) +
        abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).abelJacobi (Kbar K F)
          ((𝒞.C n).rationalPointOfSpec q₀)) (AlgHom.id K _) (SAV.specMap g.toAlgHom ≫ q₀) := by
    simp only [coverAbel, ← hq₀]
    exact (congrArg (abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).abelJacobi (Kbar K F)
      ((𝒞.C n).rationalPointOfSpec q₀)) (AlgHom.id K _))
      (tensorCentre_transport (𝒞.ηC n) hL g R)).trans (abelValue_specMap (𝒞.𝒥 n) g q₀ _)
  rw [abelSum_transport_add _ _ _
    (fun R ↦ R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL) _ _ _ hα D, hD, zero_smul,
    add_zero]

end Abel

section Descended

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {G : Type} [Group G]
  {ρ : G →* ContinuousOut (GeomProP K F p)}

/-- **Elements of `π₁(X)` over the same element of `G_K` have the same image in `Π/Δ`**: they
differ by an element of `Δ_X`, which `toDescended` maps into `Δ` (`toDescended_of_mem`). -/
theorem mk_toDescended_eq_of_pi1Res_eq (π : GK K F →* G)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p) {y y' : Pi1 K F}
    (hy : pi1Res K F y = pi1Res K F y') :
    (toDescended ρ (π.comp (pi1Res K F)) hπ y : OuterPullback ρ ⧸ geomKernel ρ) =
      (toDescended ρ (π.comp (pi1Res K F)) hπ y' : OuterPullback ρ ⧸ geomKernel ρ) := by
  have hd : y⁻¹ * y' ∈ (pi1Res K F).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy, inv_mul_cancel]
  rw [QuotientGroup.eq, ← map_inv (toDescended ρ (π.comp (pi1Res K F)) hπ),
    ← map_mul (toDescended ρ (π.comp (pi1Res K F)) hπ)]
  exact ⟨_, (toDescended_of_mem ρ (π.comp (pi1Res K F)) hπ
    (fun d hd ↦ by rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp hd, map_one]) ⟨_, hd⟩).symm⟩

end Descended

section Pair

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ)
  (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K)
  (hE : ∀ n, IsCurveFunctionField K (coverField f p n))

open ConstantExtension in
/-- **Global Kummer pairs are natural for the section** (draft §5, splitglobal.tex l.151–152,
"The induced arithmetic action is that of the pointed cover"): if `x` is a partner of `v`
(`IsGlobalKummerPair`), then for `g ∈ G_K`, `ι g ι⁻¹ (x)` is a partner of `r(f g) • v`, where
`r = toDescended`. Let `γ ∈ Gal(Ω/F)` lift `f(g)`. It fixes `F_n`, so it acts on `K̄ · F_n` as
`g ⊗ 1` (`coe_extendConstants_coverGeomField`), and a witness `(a, D)` for `(v, x)` gives the
witness `(γ a, γ D)`: `div (γ a) = p^m γ D` (`AbelKummer.transport_principal`),
`Σ γ D = g (Σ D)` (`abelSum_coverAbel_transport`), and `γ a` has the Kummer character
`ζ_m^{Sh(r(f g) • v)}` (`HasShapiroKummer.map`), as `γ ζ_m = ζ_m^{χ(π g)}` by `hcyc`. -/
theorem IsGlobalKummerPair.galois_section (hres : ∀ g, pi1Res K F (f g) = g)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (ζ : ℕ → Ω F) {n m : ℕ} [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (hζ : ζ m ^ (p ^ m) = 1) (g : GK K F)
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V}
    {x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure K)) m}
    (h : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v x) :
    IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq
      ((QuotientGroup.mk (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) :
        OuterPullback ρ ⧸ geomKernel ρ) • v)
      (TateModule.levelMap ((ofTC (𝒞.𝒥 n).J).map (ι.autCongr g).toAlgHom) m x) := by
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F) (f g)
  have hγ' : (γ : Pi1 K F) = f g := hγ
  have hgγ : res K F γ = g := (congrArg (pi1Res K F) hγ').trans (hres g)
  subst hgγ
  have hfix (z : Ω F) (hz : z ∈ coverField f p n) : γ z = z :=
    apply_eq_of_mem_coverSubgroup (hγ' ▸ mem_coverSubgroup f p n (res K F γ)) hz
  have := isFractionRing_coverGeomField (hE n)
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  refine ⟨Units.map (extendConstants (E := coverField f p n) (L := coverGeomField f p n)
      (res K F γ) : coverGeomField f p n →* coverGeomField f p n) a,
    AbelKummer.transport (res K F γ).toRingEquiv (extendConstants (E := coverField f p n)
      (L := coverGeomField f p n) (res K F γ)) (extendConstants_algebraMap_const _) D,
    ?_, ?_, ?_⟩
  · rw [← map_zsmul, hD₁, AbelKummer.transport_principal]
  · have hdeg : TauCeti.Divisor.degree D = 0 := by
      have h1 := congrArg TauCeti.Divisor.degree hD₁
      rw [map_zsmul, TauCeti.Divisor.degree_principal, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp.ne')
    rw [abelSum_coverAbel_transport 𝒞 ι hE n _ D hdeg, TateModule.levelMap_apply, ← hD₂,
      ← SAV.AbVar.map_comp, ← SAV.AbVar.map_comp]
    congr 2
    refine AlgHom.ext fun c ↦ ?_
    simp [AlgEquiv.autCongr_apply]
  · have hval : ((Units.map (extendConstants (E := coverField f p n)
        (L := coverGeomField f p n) (res K F γ) : coverGeomField f p n →* coverGeomField f p n)
        a : coverGeomField f p n) : Ω F) = γ ((a : coverGeomField f p n) : Ω F) :=
      coe_extendConstants_coverGeomField γ hfix _
    have hγmem : AbelianSplitting.toGammaHom ρ s
        (toDescended ρ (π.comp (pi1Res K F)) hπ (γ : Pi1 K F)) ∈ gammaLevel ρ (p ^ n) := by
      rw [hγ']
      change toGamma ρ (s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f (res K F γ)))) ∈ _
      rw [hs]
      exact inr_mem_gammaLevel n _
    have hζK : ζ m ∈ Kbar K F :=
      mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hp (by rw [hζ]; exact isAlgebraic_one))
    have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
    have : CharZero (Kbar K F) :=
      charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
    have : NeZero ((p : ℕ) : Kbar K F) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
    have : ∀ i, HasEnoughRootsOfUnity (Kbar K F) (p ^ i) := fun i ↦ inferInstance
    have hγζ : γ (ζ m) = ζ m ^ (PadicInt.toZModPow m
        ((χ ((π.comp (pi1Res K F)) (γ : Pi1 K F)) : ℤ_[p]ˣ) : ℤ_[p])).val := by
      have h1 := cyclotomicCharacter.spec p (res K F γ).toRingEquiv (⟨ζ m, hζK⟩ : Kbar K F)
        (n := m) (Subtype.ext (by simpa using hζ))
      rw [MonoidHom.comp_apply, show pi1Res K F (γ : Pi1 K F) = res K F γ from rfl, hcyc]
      exact (res_apply_coe K F γ ⟨ζ m, hζK⟩).symm.trans
        ((congrArg Subtype.val h1).trans (by simp))
    rw [hval, ← hγ']
    exact HasShapiroKummer.map χ hD hρ hχ hq (inr_mem_gammaLevel n) hγmem ζ hζ hγζ hD₃

end Pair

end SectionConjecture
