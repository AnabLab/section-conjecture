import SectionConjecture.PartI.MetroComparison
import SectionConjecture.PartI.RetainedComparison
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.AbVarBaseChange

/-!
# The local comparison restricts the global one

Draft §5, splitglobal.tex l.132–154 and l.174–183, for step G3 (#704). The global comparison
`LevelComparison` (`MetroComparison.lean`) identifies `H¹(Δ, ℤ/p^m[T/p^n](1))` with `J_n[p^m](K̄)`,
and the local comparison `LocalLevelComparison` (`MetroComparisonLocal.lean`) identifies the same
group, for the local group `Π_v`, with `J_{C_n}[p^m](k̄)`. "The same local calculation applies"
(l.174): both are Shapiro and Kummer theory for the same geometric group `Δ` and the same cover,
over `K̄` and over `k̄`, so when both are chosen together the local comparison is the restriction
of the global one. The proof of Theorem 5.1 needs this, to move the classes `c_{n,x}` to `k`
(l.562–563).

* `geomKernelComap`: `incl(Δ)` for `Π_v` maps to `incl(Δ)` for `Π`.
* `levelModRes`, `levelModRes_smul`: the restriction `ℤ/p^m[T/q](1) → ℤ/p^m[T/q](1)` from `Π` to
  `Π_v`, equivariant along `Π_v → Π`.
* `levelEdgeCoeffsRes`: the restriction of the edge coefficients `H¹(Δ, ℤ/p^m[T/q](1))` from `Π`
  to `Π_v` (TauCeti's `explicitMap1`).
* `LocalLevelComparison.IsCompatible ℒ 𝓛 ι_K`: for every `n`, there is an isomorphism
  `φ : C_{n,k} ≅ C_n` over `k` such that `eC` of `ℒ` after restriction is `e` of `𝓛` followed by
  `J_n(K̄) → J_n(k̄)` along `ι_K` and the norm along `φ`.
* `globalToLocalPoint`: `J_n(K̄) → J_{C_n}(k̄)` along `ι_K : K̄ → k̄` and the norm along `φ`.
* `exists_deckComparison_localLevelComparison` (`sorry`): a global comparison with the deck action
  (`DeckComparison`) together with subgroups `W ≤ L` and, for every `b` and all choices of the
  local curves, a compatible local comparison, for the local data of a point `z ∈ X(k)` that lifts
  through the tower.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre SplitLocal
  LocalCover
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Restriction

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- `Π_v → Π` maps `incl(Δ)` for `Π_v` into `incl(Δ)` for `Π`. -/
theorem comapHom_mem_geomKernel (x : geomKernel (ρ.comp ι)) :
    OuterPullback.comapHom ρ ι hι x ∈ geomKernel ρ := by
  obtain ⟨d, hd⟩ := x.2
  exact ⟨d, by rw [← hd, OuterPullback.comapHom_apply, OuterPullback.comap_incl]⟩

omit [CompactSpace D] in
/-- `incl(Δ)` for `Π_v = OuterPullback (ρ ∘ ι)` maps to `incl(Δ)` for `Π = OuterPullback ρ`. -/
def geomKernelComap : geomKernel (ρ.comp ι) →ₜ* geomKernel ρ where
  toMonoidHom := ((OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ).comp
    (geomKernel (ρ.comp ι)).subtype).codRestrict (geomKernel ρ)
      (comapHom_mem_geomKernel ι hι)
  continuous_toFun :=
    ((OuterPullback.comapHom ρ ι hι).continuous.comp continuous_subtype_val).subtype_mk _

/-- **Restriction** `ℤ/p^m[T/q](1) → ℤ/p^m[T/q](1)` from `Π` to `Π_v`: a function on `T/q` for
`Γ` composed with the map from the cosets of `Γ_v`, which is a bijection of `T/q`. This is the
`ℤ/p^m` analogue of `resLevelPull` (`SplitFactor.lean`), which has coefficients `ℤ_p`. -/
def levelModRes (q m : ℕ) :
    LevelMod p s χ (gammaLevel ρ q) m →+
      LevelMod p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m where
  toFun φ := LevelMod.mk _ _ _ _ m fun x ↦
    LevelMod.toFun p s χ (gammaLevel ρ q) m φ (gammaQuotMap ι q x)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The restriction is equivariant along `Π_v → Π`. -/
theorem levelModRes_smul (q m : ℕ) (g : OuterPullback (ρ.comp ι))
    (φ : LevelMod p s χ (gammaLevel ρ q) m) :
    levelModRes ι hι p s χ q m (OuterPullback.comapHom ρ ι hι g • φ) =
      g • levelModRes ι hι p s χ q m φ := funext fun x ↦ by
  induction x using QuotientGroup.induction_on with
  | H γ =>
    change PadicInt.toZModPow m
          ((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℤ_[p]ˣ) : ℤ_[p]) *
        φ ((AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g))⁻¹ •
          (QuotientGroup.mk (gammaComap ρ ι γ) : Gamma ρ ⧸ gammaLevel ρ q)) =
      PadicInt.toZModPow m ((χ (ι (OuterPullback.proj _ g)) : ℤ_[p]ˣ) : ℤ_[p]) *
        φ (QuotientGroup.mk (gammaComap ρ ι
          ((AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g)⁻¹ * γ)))
    rw [map_mul, map_inv, gammaComap_toGammaHom ι s hι, OuterPullback.proj_comap]
    rfl

variable (q m : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
  (hqv : IsOpen (gammaLevel (ρ.comp ι) q : Set (Gamma (ρ.comp ι))))

/-- **Restriction of the edge coefficients** `H¹(Δ, ℤ/p^m[T/q](1)) → H¹(Δ, ℤ/p^m[T/q](1))` from
`Π` to `Π_v`: the class of a cocycle `c` on `incl(Δ)` goes to the class of the restriction of
`c ∘ (incl(Δ)_v → incl(Δ))`. -/
def levelEdgeCoeffsRes :
    (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).V →+
      (levelEdgeCoeffs p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m (hρ.comp hι)
        (hχ.comp hι) hqv).V :=
  haveI := LevelMod.continuousSMul p s χ (gammaLevel ρ q) m hρ hχ hq
  haveI := LevelMod.continuousSMul p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
    (hρ.comp hι) (hχ.comp hι) hqv
  explicitMap1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ q) m) (geomKernel (ρ.comp ι))
    (LevelMod p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m) (geomKernelComap ι hι)
    (levelModRes ι hι p s χ q m) continuous_of_discreteTopology
    fun g φ ↦ levelModRes_smul ι hι p s χ q m g φ

end Restriction

section Compat

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {𝒞 : CoverTower f p}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {r : Pi1 K F →* OuterPullback ρ} {ι : Kbar K F ≃ₐ[K] k̄ K}
  {k : Type} [Field k] [CharZero k] [Algebra K k] {ιG : Field.absoluteGaloisGroup k →* G}
  {hιc : Continuous ιG}
  {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
  {hL : IsImageStable (ρ.comp ιG) L} {hW : IsImageStable (ρ.comp ιG) W} {b : ℕ}
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaLevel (ρ.comp ιG) (p ^ n))]
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
    (isImageStable_bnwSubgroup hL hW b n))]
  {hqv : ∀ n : ℕ, IsOpen (gammaLevel (ρ.comp ιG) (p ^ n) : Set (Gamma (ρ.comp ιG)))}
  {hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))}
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k}
  {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {W' : Submodule ℤ_[p] (tate 𝒥 Ω p)}
  {qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n} {𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem}
  {Cn : ℕ → SmoothProjCurve k} {isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover 𝒥 z (p ^ n)}
  {𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem}

variable (𝒞 k) in
/-- `J_n[p^m](K̄) → J_{C_n}[p^m](k̄)`: the points of `J_n` over `K̄` go to points over `k̄` along
`ι_K : K̄ → k̄`, then to points of `J_{n,k}`, then to `J_{C_n}` by the norm along an isomorphism
`φ : C_{n,k} ≅ C_n` over `k`. -/
def globalToLocalPoint (ιK : k̄ K →ₐ[K] k̄ k) (n : ℕ) {C : SmoothProjCurve k}
    (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver) (𝒥C : C.AbelJacobiSystem) :
    (ofTC (𝒞.𝒥 n).J).Point (k̄ K) →+ (ofTC 𝒥C.J).Point (k̄ k) :=
  (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
    ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp ((ofTC (𝒞.𝒥 n).J).map ιK))

/-- **The local comparison restricts the global one** (draft §5, splitglobal.tex l.174–183):
for every `n` there is an isomorphism `φ : C_{n,k} ≅ C_n` over `k` such that, for
`v ∈ H¹(Δ, ℤ/p^m[T/p^n](1))` of `Π`, `eC n m` of `ℒ` at the restriction of `v` to `Π_v` is the
image of `e n m v ∈ J_n[p^m](K̄)` under `J_n(K̄) → J_n(k̄)` (along `ι_K : K̄ → k̄`),
`J_n(k̄) = J_{n,k}(k̄)` and the norm `J_{n,k} → J_{C_n}` along `φ`. -/
def LocalLevelComparison.IsCompatible
    (ℒ : LocalLevelComparison (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc) hqv
      hH W' qZ 𝒥Z isoC 𝒥C)
    (𝓛 : LevelComparison 𝒞 s χ hρ hχ hq r ι) (ιK : k̄ K →ₐ[K] k̄ k) : Prop :=
  ∀ n : ℕ, ∃ φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ (Cn n).toOver, ∀ (m : ℕ)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V),
    ℒ.eC n m (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n) v) =
      TateModule.levelMap (globalToLocalPoint 𝒞 k ιK n φ (𝒥C n)) m (𝓛.e n m v)

end Compat

section Existence

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

/-- **The global comparison with the deck action and compatible local comparisons exist** (draft
§5, splitglobal.tex l.132–154 and l.174–183). Let `F/K` be a curve function field in
characteristic zero, `f` a splitting of the geometrically pro-`p` abelian quotient of `π₁(X)` with
tower `𝒞`, and `π : G_K → G` a homomorphism through which the outer action of `π₁(X)` on `Δ`
descends to `ρ`, with `s` the splitting of `f` and `χ ∘ π` the cyclotomic character. Let `k` be a
field of characteristic zero over `K` with an embedding `ι_v : K̄ → k̄`, and
`ι_G = π ∘ decompHom ι_v : G_k → G`, so that the local group is `Π_v = OuterPullback (ρ ∘ ι_G)`
with the splitting `s.comap ι_G _`. Let `z ∈ X(k)` lift to `C_n(k)` for every `n` (the hypothesis
`hloc` of `metrotower`, here for `X_k` and `C_{n,k}`), take good models `𝒢` of `J_{X_k}` at `z`,
and an algebraically closed `Ω` with a valuation ring `V` over `O`. Let `W' ⊆ L' ⊆ T_pJ(Ω)`, where
`L'` is the connected part, both stable under `Aut(Ω/k)`.

Then there are a `DeckComparison` `𝒟` for `r = toDescended` and subgroups `W ≤ L` of `Δ^ab`,
stable under `Γ_v`, such that for every `b` and all choices of `Z_n`, `C_n` and of the Jacobians
there is a `LocalLevelComparison` for the levels `T_{b,n}` given by `L` and `W` which is compatible
with `𝒟` along `ι_K = ι_v ∘ ι⁻¹ : K̄ → k̄`. `L` and `W` come before `b`, since the coordinates of
Prop. 4.4 adapted to `(L, W)`, and with them `b₀`, are fixed before `b` (l.493–497).

The global comparison is produced here rather than given. `LevelComparison` determines `e` only up
to automorphisms that commute with the Galois action and the norms between the levels, and such an
automorphism need not preserve the kernels of the norms `J_{C_n} → J'_n` that the local `push`
requires. Producing both together avoids this: both are Shapiro's lemma and Kummer theory.

Proof sketch. For `𝒟` (l.143–150): `θT : Δ^ab ⊗ ℤ_p ≅ T_pJ_X` as `G_K`-modules (S. Lang,
*Abelian varieties*, Interscience, 1959, Chapter VI, Theorem 3; J.-P. Serre, *Algebraic groups and
class fields*, Springer, 1988, Chapter VI, Proposition 9). Modulo `p^n` it identifies the deck
group `Δ/Δ_n = T/p^n` of `C_{n,K̄}/X_{K̄}` with `J_X[p^n]`, which gives `θ`. Shapiro identifies
`V_{n,m}` with `H¹(Δ ∩ H_n, μ_{p^m})`, and Kummer theory on `C_{n,K̄}` identifies that with
`J_n[p^m]` (J. S. Milne, *Étale cohomology*, Princeton, 1980, III.4.11). Translation by `t` is
conjugation by a lift of `t` in `Δ`, which there is the deck transformation `τ_n(θ t)` or its
inverse, depending on the conventions (`deck`). By `CoverTower.existsUnique_localCoverIso`,
`C_{n,k}` is the local cover `X_k ×_{J,[p^n]} J` at `z`, compatibly in `n`
(`CoverTower.localCoverIso_comp`); with `isoC n` this gives `φ_n : C_{n,k} ≅ C_n`. The geometric
fundamental group of `X_k` at `z`, with its `G_k`-action given by the lifts of `z`, is `Δ` with the
action through `Π_v` and `s`. Its abelianization is `T_pJ(Ω)` (#739 for `X_k`), which gives `θ` of
the local comparison, and `L`, `W` are the preimages of `L'`, `W'`.
* `eC` is the transport of `e` of `𝒟` along the restriction (a bijection, since
  `Γ_v/T^{p^n} = Γ/T^{p^n}` and `Δ` is the same group) and along `φ_n`. It is equivariant for
  `Π_v`, since `ι_K ∘ ι σ ι⁻¹ = g ∘ ι_K` for `σ = decompHom ι_v g`. It is again Shapiro and Kummer
  theory, now on `C_{n,k̄}`, since both commute with the base change `K̄ → k̄`.
* For `eZ`, Shapiro identifies `V_{n,m}` at the level `T_{b,n}` with `H¹(Δ ∩ H, μ_{p^m})` for the
  stabilizer `H` of the origin of `T_{b,n}`, which is the geometric fundamental group of `Z_n`
  (splitlocal.tex l.21–60), and Kummer theory gives `J'_n[p^m]`.
* `push` holds since under Shapiro the pushforward is corestriction, the sum over the fibres, which
  under Kummer theory is the norm along `C_n → Z_n`.
* The translations of `T_{b,n}` act through the deck transformations of `Z_n` (up to inversion,
  which does not change the sum over `W`). So `N_W` is `Σ_{w ∈ W} [p^{b-1} w] = |W| − |W| E`, and
  `|W| E` is the base change of `smallE` since `L'` and `W'` are Galois stable
  (`exists_smallE_descent`). -/
theorem exists_deckComparison_localLevelComparison (hF : IsCurveFunctionField K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    {k : Type} [Field k] [CharZero k] [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k)
    (ιG : Field.absoluteGaloisGroup k →* G)
    (hιG : ιG = π.comp (Standard.decompHom ιv).toMonoidHom) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k}
    (hz : ∀ n, ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
      z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z)
    {O : ValuationSubring k} (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {V : ValuationSubring Ω}
    (hV : V.comap (algebraMap k Ω) = O)
    (W' : Submodule ℤ_[p] (tate (𝒞.𝒥X.baseChange k) Ω p))
    (hW'L : W' ≤ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p,
      galoisTate (𝒞.𝒥X.baseChange k) p σ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hW' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ w ∈ W', galoisTate (𝒞.𝒥X.baseChange k) p σ w ∈ W') :
    ∃ (𝒟 : DeckComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι)
      (L W : Subgroup (TopologicalAbelianization (GeomProP K F p)))
      (hL : IsImageStable (ρ.comp ιG) L) (hW : IsImageStable (ρ.comp ιG) W), W ≤ L ∧
      ∀ (b : ℕ) (qZ : ∀ n : ℕ, ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ω hV p b n)
        (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem) (Cn : ℕ → SmoothProjCurve k)
        (isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
        (𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem)
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaLevel (ρ.comp ιG) (p ^ n))]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
          (isImageStable_bnwSubgroup hL hW b n))]
        (hqv : ∀ n : ℕ, IsOpen (gammaLevel (ρ.comp ιG) (p ^ n) : Set (Gamma (ρ.comp ιG))))
        (hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))),
        ∃ ℒ : LocalLevelComparison (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc)
          hqv hH W' qZ 𝒥Z isoC 𝒥C,
          ℒ.IsCompatible 𝒟.toLevelComparison (ιv.comp ι.symm.toAlgHom) := by
  sorry

end Existence

end SectionConjecture

end
