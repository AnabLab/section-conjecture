import SectionConjecture.PartI.SplitFactor
import SectionConjecture.PartI.SplitLocalStatements
import SectionConjecture.PartI.MetroTower
import SectionConjecture.Foundations.JacobianPushforward
import SectionConjecture.Foundations.AbelJacobiBaseChange

/-!
# The local comparison of `H¹(Δ, ℤ/p^m[T_{b,n}](1))` with `J'_n[p^m]`

Draft §5, splitglobal.tex l.174–183, for step G3 (#704): "The same local calculation applies to
`Z_n` of Section 4, with the local permutation module `ℤ_p[T_{b,n}]` for `Π_v`. The coefficient
map `π_{n,*}` corresponds to norm on the geometric middle group by trace in Shapiro." This is the
local form of `eq:metrogeo` in degree one (l.132–154), whose global form is `LevelComparison`
(`MetroComparison.lean`).

The local group is `Π_v = OuterPullback ρ` for an outer action `ρ : G_k → Out(Δ)` of the absolute
Galois group of `k`, with a splitting `s` and a twist `χ`; in the proof of Theorem 5.1 these are
`ρ ∘ ι_v`, `s.comap ι_v _` and `χ ∘ ι_v` (as in `splitfactor`). On the geometric side are the
objects of §4 (`SplitLocal.lean`, splitlocal.tex l.13–75) for a curve `X/k` with a point `z`: the
Tate module `T_pJ(Ω)` with its connected part, the quotients `Z_n = C_n / (p^b L)` of the local
covers with their Jacobians `J'_n`, and curves `C_n` isomorphic to the local covers
`X ×_{J,[p^n]} J` with their Jacobians, given in the same form as in `splitnorm` (Theorem 4.3).

**Why a structure.** As for `LevelComparison`, the identification of `Δ^ab` with `T_pJ` exists
only as an existence statement, so the comparison is bundled, and statements take it as a
parameter. The subgroups `L, W ≤ Δ^ab` of the group side are parameters, since the levels
`T_{b,n} = Δ^ab / (p^b L + p^n Δ^ab)` depend on them; the structure says that they correspond to
the connected part `L ⊆ T_pJ(Ω)` and to a given `W ⊆ T_pJ(Ω)` under an isomorphism `θ`.

* `LocalLevelComparison`: an isomorphism `θ : Δ^ab ≃ T_pJ(Ω)` carrying `L` and `W` to the
  connected part and to `W`, and isomorphisms
  `eC n m : H¹(Δ, ℤ/p^m[T/p^n](1)) ≃ J_{C_n}[p^m](k̄)` and
  `eZ n m : H¹(Δ, ℤ/p^m[T_{b,n}](1)) ≃ J'_n[p^m](k̄)` that are
  * equivariant for `Π_v`, which acts on points through `Π_v → G_k`;
  * compatible with the reductions `ℤ/p^{m'} → ℤ/p^m`, which become multiplication by
    `p^{m'-m}`;
  * compatible with `π_{n,*}`: the pushforward `ℤ/p^m[T/p^n] → ℤ/p^m[T_{b,n}]` becomes the
    Jacobian norm along `C_n ≅ X ×_{J,[p^n]} J → Z_n` (l.176–177);
  * compatible with the projector: the sum of the translations by `p^{b-1} W` on
    `ℤ/p^m[T_{b,n}]` (`levelEdgePushPull`) becomes `|W| − |W| E = |W| − i_n a_n` on `J'_n`
    (eq:smallE, splitlocal.tex l.63–74; splitglobal.tex l.507–509).
* `LocalLevelComparison.nonempty` (`sorry`): such a comparison exists for the local data of a
  splitting `f` at a point `z ∈ X(k)` that lifts through the tower of `f`.

The compatibility with the global comparison (the restriction of `LevelComparison` to `Π_v`,
under `C_{n,k} ≅ X_k ×_{J,[p^n]} J` of `CoverTower.existsUnique_localCoverIso`) is not here.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre SplitLocal LocalCover
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Comparison

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {k : Type} [Field k] [CharZero k] {ρ : Field.absoluteGaloisGroup k →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] (s : AbelianSplitting ρ) (χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ)
  {L W : Subgroup (TopologicalAbelianization D)} {hL : IsImageStable ρ L}
  (hW : IsImageStable ρ W) {b : ℕ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  [∀ n : ℕ, Finite (Gamma ρ ⧸ localLevel ρ p hL b n)]
  [∀ n : ℕ, Finite (Gamma ρ ⧸
    gammaSubgroup ρ (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
  (hρ : Continuous ρ) (hχ : Continuous χ)
  (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))
  (hH : ∀ n : ℕ, IsOpen (localLevel ρ p hL b n : Set (Gamma ρ)))
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k}
  {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} (W' : Submodule ℤ_[p] (tate 𝒥 Ω p))
  (qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem)
  {Cn : ℕ → SmoothProjCurve k} (isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover 𝒥 z (p ^ n))
  (𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem)

/-- **The comparison of `H¹(Δ, ℤ/p^m[T_{b,n}](1))` with `J'_n[p^m]`** (draft §5,
splitglobal.tex l.174–183, the local form of `eq:metrogeo`, l.132–154), as data for the statements
about the local classes. The group side is `Π_v = OuterPullback ρ` for `ρ : G_k → Out(Δ)`, with
levels `T/p^n` and `T_{b,n} = T/(p^b L + p^n T)` for `L ≤ T = Δ^ab`; the geometric side is that of
§4 (splitlocal.tex l.13–75): `Z_n = qZ n` with Jacobian `J'_n` given by `𝒥Z n`, and a curve
`C_n ≅ X ×_{J,[p^n]} J` (`isoC n`) with Jacobian `𝒥C n`. The fields:
* `θ`, `mem_L`, `mem_W`: an isomorphism `T ≃ T_pJ(Ω)` carrying `L` to the connected part
  (splitlocal.tex l.15–21) and `W` to `W'`;
* `eC n m` and `eZ n m`: the identifications of the coefficients `V_{n,m}` of the edge classes at
  the levels `T/p^n` and `T_{b,n}` with `J_{C_n}[p^m](k̄)` and `J'_n[p^m](k̄)`;
* `galoisC`, `galoisZ`: `Π_v` acts on `V_{n,m}` through `Π_v/Δ`, and on points through
  `Π_v → G_k`;
* `castC`, `castZ`: the reduction `ℤ/p^{m'} → ℤ/p^m` is multiplication by `p^{m'-m}` on points;
* `push`: the pushforward `π_{n,*} : ℤ/p^m[T/p^n] → ℤ/p^m[T_{b,n}]` is the Jacobian norm along
  `C_n → Z_n` ("the coefficient map `π_{n,*}` corresponds to norm on the geometric middle group
  by trace in Shapiro", l.176–177);
* `pushPull`: the pushforward to `T/(p^{b-1}W + p^b L + p^n T)` followed by the pullback, which is
  the sum `N_W` of the translations by `p^{b-1} w` for `w ∈ W`, is `|W| − smallE` on `J'_n`, where
  `smallE = |W| E = i_n a_n` (eq:smallE, splitlocal.tex l.63–74; "`(i_n a_n)_* = p^f E = p^f − N_W`
  is the coefficient map", as used in splitglobal.tex l.507–509 and l.522). -/
structure LocalLevelComparison where
  /-- The identification `T = Δ^ab ≃ T_pJ(Ω)`. -/
  θ : Additive (TopologicalAbelianization D) ≃+ tate 𝒥 Ω p
  /-- `θ` carries `L` to the connected part of `T_pJ(Ω)`. -/
  mem_L : ∀ t, t ∈ L ↔ θ (Additive.ofMul t) ∈ connected 𝒥 z 𝒢 hV p
  /-- `θ` carries `W` to `W'`. -/
  mem_W : ∀ t, t ∈ W ↔ θ (Additive.ofMul t) ∈ W'
  /-- The comparison at the level `T/p^n` with `J_{C_n}[p^m](k̄)`. -/
  eC : ∀ n m : ℕ, (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V ≃+
    TateModuleLevel p ((ofTC (𝒥C n).J).Point (k̄ k)) m
  /-- The comparison at the level `T_{b,n}` with `J'_n[p^m](k̄)`. -/
  eZ : ∀ n m : ℕ, (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V ≃+
    TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m
  /-- Equivariance for `Π_v` at the level `T/p^n`. -/
  galoisC : ∀ (n m : ℕ) (x : OuterPullback ρ)
      (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V),
    eC n m ((QuotientGroup.mk x : OuterPullback ρ ⧸ geomKernel ρ) • v) =
      TateModule.levelMap ((ofTC (𝒥C n).J).map (OuterPullback.proj ρ x).toAlgHom) m (eC n m v)
  /-- Equivariance for `Π_v` at the level `T_{b,n}`. -/
  galoisZ : ∀ (n m : ℕ) (x : OuterPullback ρ)
      (v : (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V),
    eZ n m ((QuotientGroup.mk x : OuterPullback ρ ⧸ geomKernel ρ) • v) =
      TateModule.levelMap ((ofTC (𝒥Z n).J).map (OuterPullback.proj ρ x).toAlgHom) m (eZ n m v)
  /-- The reduction `ℤ/p^{m'} → ℤ/p^m` is multiplication by `p^{m'-m}`, at the level `T/p^n`. -/
  castC : ∀ (n : ℕ) {m m' : ℕ} (h : m ≤ m')
      (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m' hρ hχ (hq n)).V),
    (eC n m ((levelEdgeCoeffsCast p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) h).u v) :
        (ofTC (𝒥C n).J).Point (k̄ k)) =
      p ^ (m' - m) • (eC n m' v : (ofTC (𝒥C n).J).Point (k̄ k))
  /-- The reduction `ℤ/p^{m'} → ℤ/p^m` is multiplication by `p^{m'-m}`, at the level
  `T_{b,n}`. -/
  castZ : ∀ (n : ℕ) {m m' : ℕ} (h : m ≤ m')
      (v : (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m' hρ hχ (hH n)).V),
    (eZ n m ((levelEdgeCoeffsCast p s χ (localLevel ρ p hL b n) hρ hχ (hH n) h).u v) :
        (ofTC (𝒥Z n).J).Point (k̄ k)) =
      p ^ (m' - m) • (eZ n m' v : (ofTC (𝒥Z n).J).Point (k̄ k))
  /-- `π_{n,*}` is the Jacobian norm along `C_n ≅ X ×_{J,[p^n]} J → Z_n`. -/
  push : ∀ (n m : ℕ) (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V),
    eZ n m ((levelEdgeCoeffsPush p s χ m (gammaLevel_le_localLevel hL b n) hρ hχ (hq n)
      (hH n)).u v) =
      TateModule.levelMap (AbelianVariety.pointHom
        ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π)) (k̄ k)) m (eC n m v)
  /-- `N_W = Σ_{w ∈ W} [p^{b-1} w]` is `|W| − smallE` on `J'_n`. -/
  pushPull : ∀ (n m : ℕ) (v : (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V),
    eZ n m ((levelEdgeCoeffsPushPull p s χ m
      (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n)) hρ hχ (hH n)).u v) =
      TateModule.levelMap (AbelianVariety.pointHom
        (AlgebraicGeometry.AbelianVariety.End.toHom
          ((Nat.card (wImage 𝒢 hV p b n W') : ℤ) • 1 - smallE (qZ n) (𝒥Z n) W')) (k̄ k)) m
        (eZ n m v)

end Comparison

section Nonempty

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **The local comparison exists** (draft §5, splitglobal.tex l.174–183, with l.132–154). Let
`F/K` be a curve function field in characteristic zero, `f` a splitting of the geometrically pro-`p`
abelian quotient of `π₁(X)` with tower `𝒞`, and `π : G_K → G` a homomorphism through which the
outer action of `π₁(X)` on `Δ` descends to `ρ`, with `s` the splitting of `f` and `χ ∘ π` the
cyclotomic character, as in `LevelComparison.nonempty`. Let `k` be a field of characteristic zero
over `K` with an embedding `ι : K̄ → k̄`, and `ι_v = π ∘ decompHom ι : G_k → G`, so that the local
group is `Π_v = OuterPullback (ρ ∘ ι_v)` with the splitting `s.comap ι_v _`. Let `z ∈ X(k)` lift to
`C_n(k)` for every `n` (the hypothesis `hloc` of `metrotower`), take good models `𝒢` of
`J_{X_k}` at `z`, a geometric point `Ω` with valuation ring `V` over `O`, and `b`. Let
`W' ⊆ L' ⊆ T_pJ(Ω)`, where `L'` is the connected part, both stable under `Aut(Ω/k)`. Then there are
subgroups `W ≤ L` of `Δ^ab`, stable under `Γ_v`, such that for all choices of `Z_n`, `C_n` and of
the Jacobians there is a `LocalLevelComparison` for the levels `T_{b,n}` given by `L` and `W`.

Proof sketch. By `CoverTower.existsUnique_localCoverIso`, `C_{n,k}` is the local cover
`X_k ×_{J,[p^n]} J` at `z`, compatibly in `n` (`CoverTower.localCoverIso_comp`), so the
geometric fundamental group of `X_k` at `z`, with its `G_k`-action given by the lifts of `z`, is
`Δ` with the action through `Π_v` and `s`. Its abelianization is `T_pJ(Ω)` (#739 for `X_k`), which
gives `θ`, and `L`, `W` are the preimages of `L'`, `W'`. Shapiro identifies `V_{n,m}` with
`H¹(Δ ∩ H, μ_{p^m})` for the stabilizer `H` of the origin, which is the geometric fundamental group
of `C_n` resp. `Z_n` (splitlocal.tex l.21–60); Kummer theory gives `J_{C_n}[p^m]` resp.
`J'_n[p^m]` (J. S. Milne, *Étale cohomology*, Princeton, 1980, III.4.11). Corestriction is the
sum over the fibres and corresponds to the norm. The translations of `T_{b,n}` act on
`H¹(Δ ∩ H, μ_{p^m})` through the deck transformations of `Z_n` (up to inversion, which does not
change the sum over `W`), so `N_W` is `Σ_{w ∈ W} [p^{b-1} w] = |W| − |W| E`, and `|W| E` is the
base change of `smallE` since `L'` and `W'` are Galois stable (`exists_smallE_descent`). -/
theorem LocalLevelComparison.nonempty (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    {k : Type} [Field k] [CharZero k] [Algebra K k] (ι : Kbar K F →ₐ[K] k̄ k)
    (ιv : Field.absoluteGaloisGroup k →* G)
    (hιv : ιv = π.comp (Standard.decompHom ι).toMonoidHom) (hιc : Continuous ιv)
    {z : (𝒞.X.baseChangeCurve k).Point k}
    (hz : ∀ n, ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
      z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z)
    {O : ValuationSubring k} (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {V : ValuationSubring Ω}
    (hV : V.comap (algebraMap k Ω) = O) (b : ℕ)
    (W' : Submodule ℤ_[p] (tate (𝒞.𝒥X.baseChange k) Ω p))
    (hW'L : W' ≤ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p,
      galoisTate (𝒞.𝒥X.baseChange k) p σ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hW' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ w ∈ W', galoisTate (𝒞.𝒥X.baseChange k) p σ w ∈ W')
    (qZ : ∀ n : ℕ, ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ω hV p b n)
    (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem) {Cn : ℕ → SmoothProjCurve k}
    (isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
    (𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem) :
    ∃ (L W : Subgroup (TopologicalAbelianization (GeomProP K F p)))
      (hL : IsImageStable (ρ.comp ιv) L) (hW : IsImageStable (ρ.comp ιv) W), W ≤ L ∧
      ∀ [∀ n : ℕ, Finite (Gamma (ρ.comp ιv) ⧸ gammaLevel (ρ.comp ιv) (p ^ n))]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιv) ⧸ gammaSubgroup (ρ.comp ιv) (bnwSubgroup p L W b n)
          (isImageStable_bnwSubgroup hL hW b n))]
        (hq : ∀ n : ℕ, IsOpen (gammaLevel (ρ.comp ιv) (p ^ n) : Set (Gamma (ρ.comp ιv))))
        (hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιv) p hL b n : Set (Gamma (ρ.comp ιv)))),
        Nonempty (LocalLevelComparison (s.comap ιv hιc) (χ.comp ιv) hW (hρ.comp hιc)
          (hχ.comp hιc) hq hH W' qZ 𝒥Z isoC 𝒥C) := by
  sorry

end Nonempty

end SectionConjecture

end
