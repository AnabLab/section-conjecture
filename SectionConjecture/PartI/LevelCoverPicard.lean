import SectionConjecture.PartI.KummerDeck
import SectionConjecture.PartI.KummerPairsTransition
import SectionConjecture.PartI.KummerPartner
import SectionConjecture.PartI.LevelCoverZQuotient
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.PartI.SplitField.Point
import SectionConjecture.Standard.ConstantPrincipalDescent
import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.GaloisTensor
import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.PicardDivisible
import SectionConjecture.Standard.TateFormAlgClosed
import SectionConjecture.Standard.TsenCurve

/-!
# `Pic⁰(B_H) → J'_n(k̄)` is well defined and injective

Steps of `CoverTower.abelSum_eq_zero_iff_of_zQuotientHom` (`KummerGraphNorm.lean`; draft §5,
splitglobal.tex l.174–183; splitlocal.tex l.52–60). Let `B_H = L_{Δ_H} ∩ K̄ · F_n` be the field of
the local level `H` (`levelCoverField`), and `α` the values on its places of `g(ι(Σ R))` for the
places `R` of `K̄ · F_n` above them.

* `CoverTower.abelSum_principal_levelCoverField`: `Σ_α` vanishes on principal divisors of `B_H`.
  By Tsen's theorem every `c ∈ B_Hˣ` is a norm from `K̄ · F_n`, and the norm of divisors carries
  Abel sums on `K̄ · F_n` to Abel sums on `B_H`, so this is Abel's theorem on `C_{n,K̄}`;
* `ConstantExtension.exists_principal_of_abelSum_eq_zero`: if `Frac(k̄ ⊗_{K₀} B) = Frac(k̄ ⊗_k E_Z)`
  is the function field of a curve `Z/k` and the values `α` on the places of `B/K₀` are its
  Abel–Jacobi values at the prolongations of the places, up to a constant, then a degree-zero
  divisor of `B` with `Σ_α = 0` is principal: Abel's theorem for `Z_{k̄}`
  (`JacobianData.abel_jacobi`) and the descent of principal divisors along the extension `k̄/K₀`
  of the constants (`ConstantExtension.exists_principal_eq_of_principal_eq_mapDomain`).
* `CoverTower.exists_isFractionRing_zQuotient`: `Frac(B_H ⊗_{K̄} k̄)` is the function field of
  `Z_{n,k̄}`, and under it `α` is the Abel–Jacobi map of `Z_n` up to a constant
  (`CoverTower.exists_isFractionRing_zQuotient_centre` and
  `CoverTower.exists_zQuotient_coverAbel_eq_abelValue_add`, `LevelCoverZQuotient.lean`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry SAV TauCeti SplitLocal LocalCover Standard.GeometricTower
open scoped Semidirect TensorProduct

local notation "k̄" => AlgebraicClosure

/-! ### Principal divisors of `B_H` -/

section Norm

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p) (ι : Kbar K F ≃ₐ[K] k̄ K)
  (hE : ∀ n, IsCurveFunctionField K (coverField f p n))

/-- **Abel sums on `L_U ∩ K̄ · F_n` vanish on principal divisors** (draft §5, splitglobal.tex
l.174–183): let `g` be an additive map on `J_n(K̄)` and `α` values on the places of
`L_U ∩ K̄ · F_n` (`levelCoverField`) with `α(R|_{L_U}) = g(Σ R)` (`coverAbel`) for every place `R`
of `K̄ · F_n`. Then `Σ_α div c = 0` for every `c`. By Tsen's theorem `c = N(a)` is a norm from
`K̄ · F_n` (`Standard.norm_surjective_of_curve`), `div N(a) = N(div a)`
(`WeilReciprocity.principal_normU`), so `Σ_α div c = g(Σ div a)` (`abelSum_divisorNorm`), and
`Σ div a = 0` by Abel's theorem on `C_{n,K̄}` (`abelSum_coverAbel_principal`). -/
theorem CoverTower.abelSum_principal_levelCoverField (n : ℕ) (U : Subgroup (GeomProP K F p))
    {M : Type*} [AddCommGroup M] (g : (ofTC (𝒞.𝒥 n).J).Point (Kbar K F) →+ M)
    (α : TauCeti.Place (Kbar K F) (levelCoverField f p n U) → M)
    (hα : ∀ R : TauCeti.Place (Kbar K F) (coverGeomField f p n),
      α (R.restrict (Kbar K F) (levelCoverField f p n U)) = g (coverAbel 𝒞 ι hE n R))
    (c : (levelCoverField f p n U)ˣ) :
    AbelKummer.abelSum α
      (TauCeti.Divisor.principal (isFunctionField_levelCoverField U (hE n)) c) = 0 := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hB := isFunctionField_levelCoverField U (hE n)
  have hC := isFunctionField_coverGeomField (hE n)
  -- `K̄ · F_n` is finite over `L_U ∩ K̄ · F_n`
  have := hC.essFiniteType
  have := Algebra.EssFiniteType.of_comp (Kbar K F) (levelCoverField f p n U)
    (coverGeomField f p n)
  have : FiniteDimensional (levelCoverField f p n U) (coverGeomField f p n) :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  -- Tsen: `c` is a norm
  obtain ⟨a, ha⟩ := Standard.norm_surjective_of_curve (L := coverGeomField f p n)
    (PicardDivisible.isCurveFunctionField_of_isAlgClosed hB) (c : levelCoverField f p n U)
  have ha0 : a ≠ 0 := by
    have := Module.Free.of_divisionRing (levelCoverField f p n U) (coverGeomField f p n)
    rintro rfl
    rw [Algebra.norm_zero] at ha
    exact c.ne_zero ha.symm
  have hc : WeilReciprocity.normU (levelCoverField f p n U) (Units.mk0 a ha0) = c :=
    Units.ext ha
  rw [← hc, WeilReciprocity.principal_normU hB hC,
    abelSum_divisorNorm α (coverAbel 𝒞 ι hE n) g 0 (fun R ↦ by rw [hα, add_zero])
      (fun R ↦ R.degree_eq_one_of_isAlgClosed_of_isFunctionField hC),
    abelSum_coverAbel_principal, map_zero, smul_zero, add_zero]

end Norm

/-! ### Injectivity through the function field of `Z_{n,k̄}` -/

namespace ConstantExtension

/-- **`Pic⁰(B) → J(k̄)` is injective** when `Frac(k̄ ⊗_{K₀} B)` is the function field of `Z_{k̄}`
(draft §5, splitglobal.tex l.174–183; splitlocal.tex l.52–60, for `B = B_H` and `Z = Z_n`). Let
`B` be a function field over an algebraically closed field `K₀`, `Z/k` a curve with generic point
`η_Z : Spec E_Z → Z` and Jacobian `𝒥`, `k̄ ⊇ k, K₀` algebraically closed, and `L_Z` the fraction
field both of `k̄ ⊗_k E_Z` and of `k̄ ⊗_{K₀} B`. If the values `α` on the places `P` of `B` are the
Abel–Jacobi values at the centres of the prolongations `Q` of `P` to `L_Z`
(`IsConstantPlace`), up to a constant `c₀`, then a degree-zero divisor `D` of `B` with
`Σ_α D = 0` is principal. Its conorm `D'` to `L_Z` has degree zero and `Σ D' = Σ_α D = 0` on
`J(k̄)`, so it is principal by Abel's theorem for `Z_{k̄}` (`JacobianData.abel_jacobi`), and so is
`D` (`exists_principal_eq_of_principal_eq_mapDomain`). -/
theorem exists_principal_of_abelSum_eq_zero {K₀ B k kb EZ LZ : Type} [Field K₀] [IsAlgClosed K₀]
    [Field B] [Algebra K₀ B] [Field k] [Field kb] [IsAlgClosed kb] [Algebra k kb] [Algebra K₀ kb]
    [Field EZ] [Algebra k EZ] [Field LZ] [Algebra kb LZ] [Algebra (kb ⊗[k] EZ) LZ]
    [IsScalarTower kb (kb ⊗[k] EZ) LZ] [IsFractionRing (kb ⊗[k] EZ) LZ]
    [Algebra (kb ⊗[K₀] B) LZ] [IsScalarTower kb (kb ⊗[K₀] B) LZ]
    [IsFractionRing (kb ⊗[K₀] B) LZ] {Z : SmoothProjCurve k} (𝒥 : JacobianData k Z)
    (ηZ : SAV.spec k EZ ⟶ Z.toOver) (hflat : Flat ηZ.left) (hmono : Mono ηZ.left)
    (hB : TauCeti.IsFunctionField K₀ B) (hLZ : TauCeti.IsFunctionField kb LZ) (y₀ : Z.Point kb)
    (α : TauCeti.Place K₀ B → (ofTC 𝒥.J).Point kb) (c₀ : (ofTC 𝒥.J).Point kb)
    (hα : ∀ (P : TauCeti.Place K₀ B) (Q : TauCeti.Place kb LZ), IsConstantPlace P Q →
      α P = abelValue (ofTC 𝒥.J) (𝒥.abelJacobi kb y₀) (AlgHom.id k kb)
        (tensorCentre ηZ hLZ Q) + c₀)
    (D : TauCeti.Divisor K₀ B) (hD : TauCeti.Divisor.degree D = 0)
    (h0 : AbelKummer.abelSum α D = 0) :
    ∃ c : Bˣ, D = TauCeti.Divisor.principal hB c := by
  classical
  have hdeg (P : TauCeti.Place K₀ B) : P.degree = 1 :=
    P.degree_eq_one_of_isAlgClosed_of_isFunctionField hB
  choose Q hQ using fun P : TauCeti.Place K₀ B ↦ exists_isConstantPlace hLZ P (hdeg P)
  set β := fun R : TauCeti.Place kb LZ ↦
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi kb y₀) (AlgHom.id k kb) (tensorCentre ηZ hLZ R)
  -- `Σ_α D = Σ_β D' + deg(D) c₀` and `deg D' = deg D` for the conorm `D'` of `D`
  have hsum (D' : TauCeti.Divisor K₀ B) : AbelKummer.abelSum α D' =
      AbelKummer.abelSum β (Finsupp.mapDomain Q D') + TauCeti.Divisor.degree D' • c₀ := by
    induction D' using Finsupp.induction_linear with
    | zero => simp
    | add D₁ D₂ h₁ h₂ =>
      rw [Finsupp.mapDomain_add, map_add, map_add, map_add, h₁, h₂, add_smul]
      abel
    | single P m =>
      rw [Finsupp.mapDomain_single, AbelKummer.abelSum_single, AbelKummer.abelSum_single,
        hα P (Q P) (hQ P), TauCeti.Divisor.degree_single, hdeg, Nat.cast_one, mul_one, smul_add]
  have hdegQ (D' : TauCeti.Divisor K₀ B) :
      TauCeti.Divisor.degree (Finsupp.mapDomain Q D') = TauCeti.Divisor.degree D' := by
    induction D' using Finsupp.induction_linear with
    | zero => simp
    | add D₁ D₂ h₁ h₂ => rw [Finsupp.mapDomain_add, map_add, map_add, h₁, h₂]
    | single P m =>
      rw [Finsupp.mapDomain_single, TauCeti.Divisor.degree_single,
        TauCeti.Divisor.degree_single, hdeg,
        (Q P).degree_eq_one_of_isAlgClosed_of_isFunctionField hLZ]
  obtain ⟨-, h₂, -⟩ := 𝒥.abel_jacobi ηZ hflat hmono hLZ y₀
  have hβ : AbelKummer.abelSum β (Finsupp.mapDomain Q D) = 0 := by
    have h := hsum D
    rwa [h0, hD, zero_smul, add_zero, eq_comm] at h
  obtain ⟨f, hf⟩ := h₂ (Finsupp.mapDomain Q D) (by rw [hdegQ, hD]) hβ
  obtain ⟨g, hg⟩ := exists_principal_eq_of_principal_eq_mapDomain hB hLZ Q hQ D f hf
  exact ⟨g, hg.symm⟩

end ConstantExtension

/-! ### The function field of `Z_{n,k̄}` -/

section Geometry

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

/-- **`Frac(B_H ⊗_{K̄} k̄)` is the function field of `Z_{n,k̄}`, and `α` is its Abel–Jacobi map up
to a constant** (draft §5, splitglobal.tex l.174–183; splitlocal.tex l.52–60; steps 1–3 of the
sketch of `CoverTower.abelSum_eq_zero_iff_of_zQuotientHom`). In the setting of
`CoverTower.abelSum_eq_zero_iff_of_zQuotientHom`, with `g = zQuotientHom` written out, let
`η_Z : Spec E_Z → Z_n` be a generic point of `Z_n` (a flat monomorphism), `L_Z = Frac(k̄ ⊗_k E_Z)`
the function field of `Z_{n,k̄}`, `y₀ ∈ Z_n(k̄)`, and `K̄ → k̄` the map `ι_v`. Then `L_Z` is also
the fraction field of `k̄ ⊗_{K̄} B_H`, for an algebra map over `k̄`, and for some constant `c₀`,
`α(P)` is the Abel–Jacobi value on `J'_n` (based at `y₀`) of the centre of the prolongation `Q` of
`P` to `L_Z` (`ConstantExtension.IsConstantPlace`), plus `c₀`, for every place `P` of `B_H`.

Proof sketch. `ι_K` extends to `Frac(B_H ⊗_{K̄} k̄) ≅ k̄(Z_n)` over the inclusion
`B_H ⊆ K̄ · F_n` and `π_n ∘ φ` (`B_H ⊗_{K̄} k̄` is a domain, not a field): `Gal(K̄ · F_n / B_H)`
is `Δ_H/Δ_n`, and it acts on `C_{n,k̄}` as the group `A` of translations with `Z_n = C_n / A`
(`CoverQuotient.descΩ`), since `θ` maps the image `p^b L + p^n T` of `Δ_H` onto `p^b L' + p^n T`
(`hLθ`; the deck transformations as in `CoverTower.zQuotientHom_coverAbel_eq_of_restrict_eq`).
Under it a place `P` of `B_H` becomes the point `π_n φ(y)` of `Z_n(k̄)`, for `y` the centre of a
place `R` above `P`, and `α(P) = g(ι(Σ R))` is the Abel–Jacobi value of that point on `J'_n` up to
a constant (`AbelJacobiSystem.abelJacobi_pushforward`, `abelValue_abelJacobi_translate`).

Proof: from `CoverTower.exists_isFractionRing_zQuotient_centre` (the field and the centres) and
`CoverTower.exists_zQuotient_coverAbel_eq_abelValue_add` (the Abel–Jacobi values). -/
theorem CoverTower.exists_isFractionRing_zQuotient (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (ι : Kbar K F ≃ₐ[K] k̄ K) (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    {θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T}
    {θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n}
    (hθT : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
      θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
        Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t))))
    (hθ : ∀ n, 𝒞.IsDeckLevel ι n (θ n)) {k : Type} [Field k] [CharZero k] [Algebra K k]
    (ιv : Kbar K F →ₐ[K] k̄ k) (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O) {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv]
    [Algebra k Ωv] {V : ValuationSubring Ωv} (hV : V.comap (algebraMap k Ωv) = O)
    (j : k̄ k →ₐ[k] Ωv) {L : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hLθ : ∀ t, t ∈ L ↔
      ((Standard.tateMapEquiv ((ofTC 𝒞.𝒥X.J).baseChange k) p j
        (Standard.tateCongr p (AV.baseChangePointEquiv (k := k) (ofTC 𝒞.𝒥X.J) (k̄ k)).symm
          (Standard.tateMapEquiv (ofTC 𝒞.𝒥X.J) p (ιv.comp ι.symm.toAlgHom)
            (θT (Additive.ofMul t))))) : tate (𝒞.𝒥X.baseChange k) Ωv p) ∈
        connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL : IsImageStable (ρ.comp ιG) L) (b n : ℕ)
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    {C : SmoothProjCurve k} (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (𝒥C : C.AbelJacobiSystem) (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    (hφ : φ.hom ≫ isoC.hom ≫ toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫
      (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom = (baseChangeOver K k).map (𝒞.π n))
    (α : TauCeti.Place (Kbar K F)
        (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) →
      (ofTC 𝒥Z.J).Point (k̄ k))
    (hα : ∀ R : TauCeti.Place (Kbar K F) (coverGeomField f p n),
      α (R.restrict (Kbar K F)
          (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))) =
        AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)
          (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)
            (AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)
              ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom) ((ofTC (𝒞.𝒥 n).J).map
                ι.toAlgHom (coverAbel 𝒞 ι hE n R))))))
    {EZ : Type} [Field EZ] [Algebra k EZ] (ηZ : SAV.spec k EZ ⟶ qZ.curve.toOver)
    (hflat : Flat ηZ.left) (hmono : Mono ηZ.left) {LZ : Type} [Field LZ] [Algebra (k̄ k) LZ]
    [Algebra (k̄ k ⊗[k] EZ) LZ] [IsScalarTower (k̄ k) (k̄ k ⊗[k] EZ) LZ]
    [IsFractionRing (k̄ k ⊗[k] EZ) LZ] (hLZ : TauCeti.IsFunctionField (k̄ k) LZ)
    (y₀ : qZ.curve.Point (k̄ k)) [Algebra (Kbar K F) (k̄ k)]
    (hιv : ∀ x, algebraMap (Kbar K F) (k̄ k) x = ιv x) :
    ∃ (_ : Algebra (k̄ k ⊗[Kbar K F]
        levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) LZ),
      IsScalarTower (k̄ k) (k̄ k ⊗[Kbar K F]
        levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) LZ ∧
      IsFractionRing (k̄ k ⊗[Kbar K F]
        levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) LZ ∧
      ∃ c₀ : (ofTC 𝒥Z.J).Point (k̄ k), ∀ (P : TauCeti.Place (Kbar K F)
          (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))))
        (Q : TauCeti.Place (k̄ k) LZ), ConstantExtension.IsConstantPlace P Q →
          α P = abelValue (ofTC 𝒥Z.J) (𝒥Z.abelJacobi (k̄ k) y₀) (AlgHom.id k (k̄ k))
            (ConstantExtension.tensorCentre ηZ hLZ Q) + c₀ := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have := isFractionRing_coverGeomField (hE n)
  let : Algebra K Ωv := Algebra.compHom Ωv (algebraMap K k)
  have : IsScalarTower K k Ωv := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, hT, hFr, hcentre⟩ := 𝒞.exists_isFractionRing_zQuotient_centre s hF hg hcont hres
    hab ι hE hθT hθ ιv ιG hιc 𝒢 hV j hLθ hL b n qZ isoC φ hφ ηZ hflat hmono hLZ hιv
  obtain ⟨c₀, hc₀⟩ := 𝒞.exists_zQuotient_coverAbel_eq_abelValue_add ι hE ιv j qZ 𝒥Z isoC 𝒥C φ y₀
  refine ⟨_, hT, hFr, c₀, fun P Q hPQ ↦ ?_⟩
  -- Every place of `B_H` lies under a place of `K̄ · F_n`.
  obtain ⟨R, rfl⟩ := TauCeti.Place.restrict_surjective (k := Kbar K F) (k' := Kbar K F)
    (isFunctionField_coverGeomField (hE n)) P
  rw [hα, hc₀ R, hcentre R Q hPQ]

end Geometry

end SectionConjecture
