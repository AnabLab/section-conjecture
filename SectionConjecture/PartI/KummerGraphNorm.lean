import SectionConjecture.PartI.KummerDeck
import SectionConjecture.PartI.LevelCoverDeck
import SectionConjecture.PartI.LevelCoverPicard
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.PartI.QuotientNormTorsion
import SectionConjecture.PartI.SplitField.Point
import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.GaloisTensor
import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.TateFormAlgClosed

/-!
# The norm to `B_H` and the Jacobian of `Z_n`

Steps of `CoverTower.abelSum_divisorRestrict_zQuotient` (`KummerGraphGeom.lean`; draft §5,
splitglobal.tex l.174–183: "The same local calculation applies to `Z_n`"; splitlocal.tex
l.52–60). Let `φ : C_{n,k} ≅ C_n` be an isomorphism over `X_k`, `π_n : C_n → Z_n` the quotient
map of a `ZQuotient`, and `B_H = L_{Δ_H} ∩ K̄ · F_n` the field of the local level `H`
(`levelCoverField`).

* `CoverTower.zQuotientHom`: the map `g : J_n(K̄) → J_n(k̄) = J_{n,k}(k̄) → J_{C_n}(k̄) → J'_n(k̄)`
  along `ι_K = ι_v ∘ ι⁻¹`, `φ` and `π_n`.

Stated with `sorry`:
* `CoverTower.zQuotientHom_coverAbel_eq_of_restrict_eq`: `g(ι(Σ R))` depends only on the place
  `R|_{B_H}` below `R`, since `Gal(K̄ · F_n / B_H)` acts on `C_{n,k̄}` through translations by
  the group `A` with `Z_n = C_n / A`;
* `CoverTower.abelSum_eq_zero_iff_of_zQuotientHom`: the resulting values `α` on the places of
  `B_H` are the Abel–Jacobi map of `Z_{n,k̄}`, as `Frac(B_H ⊗_{K̄} k̄)` is its function field, and
  `Pic⁰(B_H) → J'_n(k̄)` is injective;
* `CoverTower.exists_zQuotientHom_eq_of_torsion`: `g` is onto the `p^m`-torsion of `J'_n(k̄)`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry SAV TauCeti SplitLocal LocalCover Standard.GeometricTower
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Geometry

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ)

/-- **The map `g : J_n(K̄) → J'_n(k̄)`** (draft §5, splitglobal.tex l.174–183): `J_n(K̄) → J_n(k̄)`
along `ι_K = ι_v ∘ ι⁻¹` (written as `ι` followed by `ι_v ∘ ι⁻¹`), `J_n(k̄) = J_{n,k}(k̄)`, the
Jacobian norm along `φ : C_{n,k} ≅ C_n`, and the Jacobian norm along `π_n : C_n → Z_n`. -/
def CoverTower.zQuotientHom (ι : Kbar K F ≃ₐ[K] k̄ K) {k : Type} [Field k] [CharZero k]
    [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k) {z : (𝒞.X.baseChangeCurve k).Point k}
    {O : ValuationSubring k} {𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O} {Ωv : Type} [Field Ωv]
    [Algebra k Ωv] {V : ValuationSubring Ωv} {hV : V.comap (algebraMap k Ωv) = O} {b n : ℕ}
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    {C : SmoothProjCurve k} (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (𝒥C : C.AbelJacobiSystem) (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver) :
    (ofTC (𝒞.𝒥 n).J).Point (Kbar K F) →+ (ofTC 𝒥Z.J).Point (k̄ k) :=
  (AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)).comp
    ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
      ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
        (((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)).comp
          ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom))))

/-- **`g ∘ ι ∘ Σ` factors through the norm to `B_H`** (draft §5, splitglobal.tex l.174–183;
splitlocal.tex l.52–60). In the setting of `CoverTower.abelSum_divisorRestrict_zQuotient`, with
`θ = localTate ∘ θT` written out (`CoverTower.localTate` is defined in `KummerGraphGeom.lean`): if
two places `R`, `R'` of `K̄ · F_n` lie over the same place of `B_H`, then
`g(ι(Σ R)) = g(ι(Σ R'))` for the Abel–Jacobi values `coverAbel` and `g = zQuotientHom`.

Proof sketch. `K̄ · F_n / B_H` is Galois with group `Δ_H/Δ_n` (`geomStab`), so `R' = δ R` for some
`δ`, and the centre of `δ R` on `C_{n,K̄}` is the image of that of `R` under the deck
transformation `τ_n(θ_n δ)^{±1}` (`CoverTower.IsDeckLevel`). Through `ι_K`, `j`, `φ` and `isoC`,
`τ_n(t)` is the translation of the local cover by the image of `t` in `J[p^n](Ω)`: the map
`(π_n, φ_n − φ_n(z'))` of `CoverTower.existsUnique_localCoverIso` intertwines them, and two
isomorphisms over `X_k` differ by a deck transformation, which commutes with translations. Since
`θ` maps the image `p^b L + p^n T` of `Δ_H` onto `p^b L' + p^n T`, these translations lie in the
group `A` with `Z_n = C_n / A`, under which `π_n` is invariant (`CoverQuotient.invariant`). Finally
`g(AJ_{c₀}(y)) = AJ_{π_n φ(c₀)}(π_n φ(y))`, as the Jacobian norm is compatible with the
Abel–Jacobi maps (`AbelJacobiSystem.abelJacobi_pushforward`).

Proof: from `CoverTower.exists_mem_rationalPointOfSpec_tensorCentre_eq`,
`CoverTower.deck_comp_baseChangeMap_eq` and `CoverTower.zQuotient_coverAbel_eq_of_deck`. -/
theorem CoverTower.zQuotientHom_coverAbel_eq_of_restrict_eq (hF : IsCurveFunctionField K F)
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
    (R R' : TauCeti.Place (Kbar K F) (coverGeomField f p n))
    (hR : R.restrict (Kbar K F)
        (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) =
      R'.restrict (Kbar K F)
        (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))) :
    𝒞.zQuotientHom ι ιv qZ 𝒥Z isoC 𝒥C φ (coverAbel 𝒞 ι hE n R) =
      𝒞.zQuotientHom ι ιv qZ 𝒥Z isoC 𝒥C φ (coverAbel 𝒞 ι hE n R') := by
  have := isFractionRing_coverGeomField (hE n)
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let : Algebra K Ωv := Algebra.compHom Ωv (algebraMap K k)
  have : IsScalarTower K k Ωv := IsScalarTower.of_algebraMap_eq' rfl
  -- The centres of `R` and `R'` differ by a deck transformation `τ_n(θ_n d)`, `d ∈ Δ_H`.
  obtain ⟨d, hd, hc⟩ := 𝒞.exists_mem_rationalPointOfSpec_tensorCentre_eq hF hcont hres
    (fun g h ↦ hab g h n) ι (hE n) (hθ n) _ hR
  obtain ⟨σ', hσ'⟩ := SmoothProjCurve.exists_aut_baseChange (k := k) (𝒞.C n)
    ((j.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom))
    (𝒞.τ n (θ n ((d : GeomTate K F p) : TLevel (GeomProP K F p) (p ^ n))))
  exact 𝒞.zQuotient_coverAbel_eq_of_deck ι hE ιv j qZ 𝒥Z isoC 𝒥C φ σ' hσ'
    (𝒞.deck_comp_baseChangeMap_eq (ιv.comp ι.symm.toAlgHom) j (hθT n) hLθ qZ isoC φ hφ
      ((inclK_mem_levelStab_gammaSubgroup (s.comap ιG hιc)
        (isImageStable_bnSubgroup hL b n) d).mp hd) σ' hσ') hc

/-- **`Pic⁰(B_H) → J'_n(k̄)` is well defined and injective** (draft §5, splitglobal.tex
l.174–183; splitlocal.tex l.52–60). In the setting of
`CoverTower.zQuotientHom_coverAbel_eq_of_restrict_eq`, let `α` assign to each place of `B_H` the
value `g(ι(Σ R))` of a place `R` of `K̄ · F_n` above it. Then a degree-zero divisor `E` of `B_H`
has `Σ_α E = 0` if and only if it is principal.

Proof sketch. `ι_K` extends to `Frac(B_H ⊗_{K̄} k̄) ≅ k̄(Z_n)` over the inclusion
`B_H ⊆ K̄ · F_n` and `π_n ∘ φ` (`B_H ⊗_{K̄} k̄` is a domain, not a field), since
`Gal(K̄ · F_n / B_H) = Δ_H/Δ_n` acts through the group `A` with `Z_n = C_n / A` (as in
`CoverTower.zQuotientHom_coverAbel_eq_of_restrict_eq`). Under it a place `P` of `B_H` becomes
the point `π_n φ(y)` of `Z_n(k̄)`, for `y` the centre of a place above `P`, and `α(P)` is the
Abel–Jacobi value of that point on `J'_n` up to a constant
(`AbelJacobiSystem.abelJacobi_pushforward`), which degree-zero divisors do not see. So `Σ_α` is
the composite of the Abel–Jacobi isomorphism `Pic⁰(B_H) ≅ J_{Z'}(K̄)` for the curve `Z'/K̄` with
function field `B_H` (`JacobianData.abel_jacobi`), the injection `J_{Z'}(K̄) → J_{Z'}(k̄)`, and
`J_{Z'}(k̄) = J'_n(k̄)`.

Proof: from `CoverTower.abelSum_principal_levelCoverField` (Tsen's theorem),
`CoverTower.exists_isFractionRing_zQuotient` and
`ConstantExtension.exists_principal_of_abelSum_eq_zero` (`JacobianData.abel_jacobi`,
`ConstantExtension.exists_principal_eq_of_principal_eq_mapDomain`). -/
theorem CoverTower.abelSum_eq_zero_iff_of_zQuotientHom (hF : IsCurveFunctionField K F)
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
        𝒞.zQuotientHom ι ιv qZ 𝒥Z isoC 𝒥C φ (coverAbel 𝒞 ι hE n R))
    (E : TauCeti.Divisor (Kbar K F)
      (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))))
    (hE0 : TauCeti.Divisor.degree E = 0) :
    AbelKummer.abelSum α E = 0 ↔
      ∃ c : (levelCoverField f p n
          (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ,
        E = TauCeti.Divisor.principal (isFunctionField_levelCoverField
          (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)) c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · -- read `E` on the function field `L_Z = Frac(k̄ ⊗_k E_Z)` of `Z_{n,k̄}`
    obtain ⟨EZ, _, _, ηZ, hflat, hmono⟩ := qZ.curve.exists_genericPoint
    have := qZ.curve.isDomain_tensor ηZ hflat hmono (k̄ k)
    let LZ := FractionRing (TensorProduct k (k̄ k) EZ)
    have hLZ := qZ.curve.isFunctionField_tensor ηZ hflat hmono (k̄ k) LZ
    obtain ⟨Q₀⟩ := TauCeti.Place.nonempty hLZ
    let : Algebra (Kbar K F) (k̄ k) := ιv.toRingHom.toAlgebra
    obtain ⟨_, _, _, c₀, hval⟩ := 𝒞.exists_isFractionRing_zQuotient s hF hg hcont hres hab ι hE
      hθT hθ ιv ιG hιc 𝒢 hV j hLθ hL b n qZ 𝒥Z isoC 𝒥C φ hφ α hα ηZ hflat hmono hLZ
      (qZ.curve.rationalPointOfSpec (ConstantExtension.tensorCentre ηZ hLZ Q₀)) fun _ ↦ rfl
    have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
    exact ConstantExtension.exists_principal_of_abelSum_eq_zero 𝒥Z.toJacobianData ηZ hflat hmono
      (isFunctionField_levelCoverField _ (hE n)) hLZ _ α c₀ hval E hE0 h0
  · rw [hc]
    exact 𝒞.abelSum_principal_levelCoverField ι hE n _ _ α hα c

/-- **`g` is onto the `p^m`-torsion of `J'_n(k̄)`** (draft §5, splitglobal.tex l.174–183;
splitlocal.tex l.52–60): every `x ∈ J'_n[p^m](k̄)` is `g(y)` for some `y ∈ J_n(K̄)`
(`zQuotientHom`).

Proof sketch. `J_n(K̄) → J_n(k̄)` is bijective on torsion, since torsion points of an abelian
variety do not change under extension of algebraically closed fields of characteristic zero
(`Standard.tateMapEquiv`); `J_n(k̄) = J_{n,k}(k̄) → J_{C_n}(k̄)` is the Jacobian norm along an
isomorphism, hence bijective; and the Jacobian norm `π_{n,*}` along the finite surjective quotient
map `π_n : C_n → Z_n` is onto the `p^m`-torsion: `π_{n,*} π_n^* = [deg π_n]`, and
`[deg π_n]` is onto `J'_n[p^∞](k̄)`, which is divisible.

Proof: from `LocalCover.CoverQuotient.exists_pointHom_pushforward_eq` and
`SmoothProjCurve.AbelJacobiSystem.exists_pointHom_pushforward_toBaseChange_map_eq`. -/
theorem CoverTower.exists_zQuotientHom_eq_of_torsion (ι : Kbar K F ≃ₐ[K] k̄ K) {k : Type}
    [Field k] [CharZero k] [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k)
    {z : (𝒞.X.baseChangeCurve k).Point k} {O : ValuationSubring k}
    (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O) {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv]
    [Algebra k Ωv] {V : ValuationSubring Ωv} (hV : V.comap (algebraMap k Ωv) = O) (b n : ℕ)
    (qZ : ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    {C : SmoothProjCurve k} (isoC : C.toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (𝒥C : C.AbelJacobiSystem) (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver) (m : ℕ)
    (x : TateModuleLevel p ((ofTC 𝒥Z.J).Point (k̄ k)) m) :
    ∃ y : (ofTC (𝒞.𝒥 n).J).Point (Kbar K F),
      𝒞.zQuotientHom ι ιv qZ 𝒥Z isoC 𝒥C φ y = (x : (ofTC 𝒥Z.J).Point (k̄ k)) := by
  have hp (i : ℕ) : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos i
  obtain ⟨M, hM, w, hw, hwx⟩ := LocalCover.CoverQuotient.exists_pointHom_pushforward_eq (hp n) qZ
    𝒥Z isoC 𝒥C (IsAlgClosed.lift : k̄ k →ₐ[k] Ωv) (hp m) _
    (AddSubgroup.torsionBy.nsmul_iff.mp x.2)
  obtain ⟨u, hu⟩ := SmoothProjCurve.AbelJacobiSystem.exists_pointHom_pushforward_toBaseChange_map_eq
    (𝒞.𝒥 n) 𝒥C φ (ιv.comp ι.symm.toAlgHom) hM w hw
  refine ⟨(ofTC (𝒞.𝒥 n).J).map ι.symm.toAlgHom u, ?_⟩
  have hι : (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom ((ofTC (𝒞.𝒥 n).J).map ι.symm.toAlgHom u) = u := by
    rw [← SAV.AbVar.map_comp,
      show ι.toAlgHom.comp ι.symm.toAlgHom = AlgHom.id K (k̄ K) from
        AlgHom.ext fun a ↦ ι.apply_symm_apply a,
      SAV.AbVar.map_id]
  change AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ qZ.π)) (k̄ k)
    (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)
      (AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)
        ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)
          ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom ((ofTC (𝒞.𝒥 n).J).map ι.symm.toAlgHom u))))) = _
  rw [hι, hu, hwx]

end Geometry

end SectionConjecture
