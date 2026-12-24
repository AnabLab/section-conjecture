import SectionConjecture.PartI.GeomKernelFinite
import SectionConjecture.PartI.MetroClassesLocal
import SectionConjecture.PartI.LocalGamma
import SectionConjecture.Standard.HochschildSerreCup
import SectionConjecture.Standard.HochschildSerreFinite
import SectionConjecture.Standard.LocalGaloisCohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.RestrictScalars
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.SingleDegree

/-!
# Lemma 5.4: the factorization through the local Kummer image (`lem:splitfactor`)

Draft §5, splitglobal.tex l.500–557, step L5 (#718) of the plan for Theorem 5.1. At the place
`v ∣ p`, with `k = K_v`, the objects `L`, `W`, `T_{b,n}` and `Z_n` of §4 are fixed, and the draft
asserts: "There is a `ℤ_p`-linear map `λ_n : H¹(k, T_pJ'_n) → R_n` such that for `x ∈ M_n`
`λ_n(π_{n,*} loc_v c_{n,x}) = p^{h₀} L_n(x)` and `λ_n ∘ (i_n a_n)_* = p^f λ_n`."

**The group side.** Everything in the lemma comes from the local group `Π_v`: the classes
`π_{n,*} loc_v c_{n,x}` are edge classes of the restriction of `c` to `Π_v`, pushed to the level
`T_{b,n}`, and `λ_n` is made from the class `d` of `eq:pair` by local cup product (l.526–536).
We state the lemma with the objects of step G3 (#704): the domain of `λ_n` is the group of
compatible systems `lim_m H¹(Π_v/Δ, H¹(Δ, ℤ/p^m[T_{b,n}](1)))` (`levelEdgeSystem` for `Π_v` at
the level `T_{b,n}`), which is `H¹(k, T_pJ'_n)` by `eq:metrogeo` for `Z_n` (Shapiro and Kummer,
l.174–176). There `(i_n a_n)_* = p^f E = p^f − N_W` is the coefficient map
`N_W = Σ_{w ∈ W} [p^{b-1} w]`, the pushforward to `T/(p^{b-1}W + p^bL + p^nT)` followed by the
pullback (`twistPermPush ≫ twistPermPull` in `MetroClassesLocal.lean`). The move to
`H¹(k, T_pJ'_n)` is made in the proof of Theorem 5.1 through the local comparison of G3.

The local group `Π_v = OuterPullback ρ_v` for `ρ_v = ρ ∘ ι` (P2's `localOuter`), its splitting
`AbelianSplitting.comap`, `Γ_v = Gamma ρ_v → Γ` and the pairing `dotLevel U x` at finite level
(the coefficient at `x ∈ Γ/U` of `(δ_α, δ_β) ↦ δ_{α⁻¹β}`, l.414–420) are in `LocalGamma.lean`.

* `localPush`: the coefficient map `π_{n,*} : ℤ_p[T_n](1) → ℤ_p[T_{b,n}](1)` from the global
  module restricted to `Π_v` (l.176).
* `levelEdgePushPull`: `N_W` on the coefficients of the edge classes at finite level.
* `IsPairingMeasure tr d c μ`: `μ ∈ Λ` is the measure of `(d, c)`: its coefficients at finite
  levels are the traces of the cup products (l.421–426).
* `splitfactor`: Lemma 5.4, from two local steps:
  * `exists_levelEdgeMod_eq_local`: every compatible system of edge classes of `Π_v`
    is the edge system of an integral class of geometric degree zero (the local twin of
    `exists_levelEdgeMod_eq`, l.124–129 and l.172–183). It is proved as the global one, from
    `levelEdge_surjective_local` and `LevelEdgeLim.finite_fixedPoints_local`, with the local
    `Standard.subsingleton_continuousCohomology_padic` and
    `Standard.finite_continuousCohomology_padic` in place of their `G_{K,S}` versions;
  * `intDotPairing_cup_eq_zero`: the cup product of two classes of geometric degree zero
    with zero edge classes vanishes ("filtration three vanishes", l.541–543).

  The rest of the proof is here: the pairing `intDotPairing` on `ℤ_p[Γ/H](1)`, its
  self-adjointness for `N_W` (`intDotPairing_cup_pushPull`), the coefficient computation
  `tr_cup_spec_localPush` (l.544–553), and the double duality over `ℤ_p` (`splitfactor_of_lift`).
* `intDotPairing_cup_eq_zero` is proved modulo `p^m` and then lifted to `ℤ_p`:
  * modulo `p^m` (`map_intTwistReduce_cup`, `levelDotPairing`), the reduction of the first class
    restricts to zero on `incl(Δ)` and that of the second is inflated from `Π_v ⧸ incl(Δ) ≅ G_k`
    (`edge_eq_zero_iff`), so their cup product lies in filtration three, which vanishes because
    `cd_p G_k = 2` (`Standard.cup_inflation_eq_zero_of_restriction_eq_zero` and
    `cohomologicalDimensionLE_quotient_geomKernel`);
  * the lift to `ℤ_p` (`eq_zero_of_map_intTwistReduce_eq_zero`) uses Tate's `lim¹` sequence
    (`Standard.eq_zero_of_map_eq_zero_of_isInverseLimit`) and the finiteness of the cohomology of
    `Π_v` with finite coefficients (`finite_continuousCohomology_local`, l.126–129). That holds
    for the extension `1 → incl(Δ) → Π_v → G_k → 1` by Hochschild–Serre
    (`Standard.finite_continuousCohomology_of_normal`), since it holds for `incl(Δ)`
    (`finite_continuousCohomology_geomKernel`) and for `G_k` (Tate,
    `Standard.finite_continuousCohomology_padic`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre Standard ContRepresentation PartI
open TauCeti.ContinuousCohomology (coeffMap)

open scoped Semidirect

section LocalPush

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- `T/p^n` for `Γ_v` maps to `T/p^n` for `Γ`. -/
theorem gammaLevel_le_comap (q : ℕ) :
    gammaLevel (ρ.comp ι) q ≤ (gammaLevel ρ q).comap (gammaComap ρ ι) :=
  fun _ h ↦ h

/-- The map `T/q → T/q` from the cosets of `Γ_v` to those of `Γ`. -/
def gammaQuotMap (q : ℕ) : Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) q → Gamma ρ ⧸ gammaLevel ρ q :=
  Quotient.map' (gammaComap ρ ι) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    rw [← map_inv, ← map_mul]
    exact gammaLevel_le_comap ι q hab

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
theorem gammaQuotMap_mk (q : ℕ) (a : Gamma (ρ.comp ι)) :
    gammaQuotMap ι q (QuotientGroup.mk a) = QuotientGroup.mk (gammaComap ρ ι a) :=
  rfl

/-- The pullback of functions `ℤ_p[T/q](1) → ℤ_p[T/q](1)` from `Γ` to `Γ_v`, as a map of
representations of `Π_v`. Both are functions on `T/q`, so this is the identity on `T/q`. -/
def resLevelPull (q : ℕ) :
    TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ (gammaLevel ρ q)) ⟶
      twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x ↦
        ContinuousLinearMap.proj (gammaQuotMap ι q x)
      isIntertwining' := fun g ↦ by
        ext φ x
        induction x using QuotientGroup.induction_on with
        | H γ =>
          change ((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℤ_[p]ˣ) : ℤ_[p]) *
              φ ((AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g))⁻¹ •
                (QuotientGroup.mk (gammaComap ρ ι γ) : Gamma ρ ⧸ gammaLevel ρ q)) =
            ((χ (ι (OuterPullback.proj _ g)) : ℤ_[p]ˣ) : ℤ_[p]) *
              φ (QuotientGroup.mk (gammaComap ρ ι
                ((AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g)⁻¹ * γ)))
          rw [map_mul, map_inv, gammaComap_toGammaHom ι s hι, OuterPullback.proj_comap]
          rfl }

variable {ι p}

/-- **The coefficient map `π_{n,*}`** (draft §5, splitglobal.tex l.176): the pushforward
`ℤ_p[T_n](1) → ℤ_p[T_{b,n}](1)` from the global module restricted to `Π_v` to the local module,
for `L ≤ T` stable under `Γ_v`. -/
def localPush {L : Subgroup (TopologicalAbelianization D)} (hL : IsImageStable (ρ.comp ι) L)
    (b n : ℕ) [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))] :
    TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ (gammaLevel ρ (p ^ n))) ⟶
      twistPermRep p (s.comap ι hι) (χ.comp ι) (localLevel (ρ.comp ι) p hL b n) :=
  resLevelPull ι hι p s χ (p ^ n) ≫ twistPermPush p _ _ (gammaLevel_le_localLevel hL b n)

end LocalPush

section PushPull

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)
  {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
  (hH' : IsOpen (H' : Set (Gamma ρ)))

/-- **Pullback at finite level** `ℤ/p^m[Γ/H'](1) → ℤ/p^m[Γ/H](1)` for `H ≤ H'`, as a map of
discrete `Π`-modules: `φ ↦ φ ∘ (Γ/H → Γ/H')`. -/
def levelModPullHom : LevelMod p s χ H' m →+[OuterPullback ρ] LevelMod p s χ H m where
  toFun φ := LevelMod.mk p s χ H m fun x ↦
    LevelMod.toFun p s χ H' m φ (Subgroup.quotientMapOfLE h x)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' g φ := funext fun x ↦ by
    change _ * φ ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • Subgroup.quotientMapOfLE h x) =
      _ * φ (Subgroup.quotientMapOfLE h ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • x))
    rw [quotientMapOfLE_smul]
    rfl

/-- The morphism of edge coefficients at level `(H, m)` induced by the pushforward to `Γ/H'`
followed by the pullback: the sum of the translations by `H'/H` when `H = M ⋊ G` and
`H' = A ⋊ G`. -/
def levelEdgeCoeffsPushPull :
    (levelEdgeCoeffs p s χ H m hρ hχ hH).Hom (levelEdgeCoeffs p s χ H m hρ hχ hH) :=
  haveI := LevelMod.continuousSMul p s χ H m hρ hχ hH
  haveI := compactSpace_geomKernel ρ
  EdgeCoefficients.canonicalHom (geomKernel ρ)
    ((levelModPullHom p s χ m h).comp (levelModPushHom p s χ m h))

/-- **`N_W` on the edge classes at finite level**: the map
`H¹(Π/Δ, H¹(Δ, ℤ/p^m[Γ/H](1))) → H¹(Π/Δ, H¹(Δ, ℤ/p^m[Γ/H](1)))` induced by the pushforward to
`Γ/H'` followed by the pullback. For `H = localLevel` and `H' = p^{b-1}W + p^bL + p^nT` this is
`N_W = Σ_{w ∈ W} [p^{b-1} w] = p^f (1 − E)` (eq:smallE). -/
def levelEdgePushPull :
    LevelEdgeH p s χ H hρ hχ hH m →+ LevelEdgeH p s χ H hρ hχ hH m where
  toFun y := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).u_smul g v) 1 y
  map_zero' := map_zero _
  map_add' := map_add _

end PushPull

section Pairing

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

variable [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

open scoped Classical in
/-- **The measure `μ` of a local and a global class** (draft §5, splitglobal.tex l.414–426):
`μ ∈ Λ` has, at every open normal `U ≤ Γ` and `x ∈ Γ/U`, the coefficient `tr(d_U ⌣ c_U)`, the
cup product for `dotLevel U x` of the images `d_U ∈ H²(Π_v, ℤ_p[Γ_v/U_v](1))` of
`d ∈ H²(Π_v, Λ_v(1))` and `c_U ∈ H²(Π_v, ℤ_p[Γ/U](1))` of the restriction of
`c ∈ H²(Π, Λ(1))`, followed by a linear map `tr : H⁴(Π_v, ℤ_p(2)) → ℤ_p`. "Take cup product and
trace in each coordinate at finite group-ring levels. Their compatibility gives an integral
measure `μ ∈ Λ`." -/
def IsPairingMeasure
    (tr : continuousCohomology (2 + 2) (intTwistRep (ρ.comp ι) p (χ.comp ι) 2) →ₗ[ℤ_[p]] ℤ_[p])
    (d : metroCohomology p (s.comap ι hι) (χ.comp ι)) (c : metroCohomology p s χ)
    (μ : Lam ρ p) : Prop :=
  ∀ (U : OpenNormalSubgroup (Gamma ρ)) (x : Gamma ρ ⧸ U.toSubgroup),
    (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff x =
      tr ((dotLevel ι hι p s χ U x).cup 2 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U) le_rfl (Pi.single 1 1)) 2 d)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (specH p s χ U le_rfl (Pi.single 1 1)) 2 c)))

end Pairing

section Precomp

variable {R : Type} [CommRing R] [TopologicalSpace R] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X Y Z X' Y' : TopRep.{0} R G}

/-- The pairing `(x', y') ↦ P (f x') (g y')`. -/
def _root_.TauCeti.TopPairing.precomp (P : TopPairing X Y Z) (f : X' ⟶ X) (g : Y' ⟶ Y) :
    TopPairing X' Y' Z where
  bil := P.bil.compl₁₂ f.hom.toContinuousLinearMap.toLinearMap
    g.hom.toContinuousLinearMap.toLinearMap
  cont := P.cont.comp ((f.hom.toContinuousLinearMap.continuous.comp continuous_fst).prodMk
    (g.hom.toContinuousLinearMap.continuous.comp continuous_snd))
  equivariant σ x y := by
    have hf := DFunLike.congr_fun (f.hom.isIntertwining' σ) x
    have hg := DFunLike.congr_fun (g.hom.isIntertwining' σ) y
    simp only [LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at hf hg
    rw [hf, hg, P.equivariant]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem _root_.TauCeti.TopPairing.precomp_bil (P : TopPairing X Y Z) (f : X' ⟶ X) (g : Y' ⟶ Y)
    (x : X'.V) (y : Y'.V) :
    (P.precomp f g).bil x y =
      P.bil (f.hom.toContinuousLinearMap x) (g.hom.toContinuousLinearMap y) :=
  rfl

/-- The cup product of the images of `a` and `b` is the cup product of `a` and `b` for the
pulled back pairing. -/
theorem _root_.TauCeti.TopPairing.cup_coeffMap_precomp (P : TopPairing X Y Z) (f : X' ⟶ X)
    (g : Y' ⟶ Y) (m n : ℕ) (a : continuousCohomology m X') (b : continuousCohomology n Y') :
    P.cup m n (coeffMap f m a) (coeffMap g n b) = (P.precomp f g).cup m n a b := by
  have h := (P.precomp f g).cup_coeffMap P f g (𝟙 Z) (fun x y ↦ rfl) m n a b
  rw [ContinuousCohomology.coeffMap_id] at h
  exact h.symm

end Precomp

section RestrictScalars

open TopRep ContCohomology _root_.ContinuousCohomology

variable {R : Type} [CommRing R] [TopologicalSpace R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{0} R G} (P : TopPairing X Y Z)

/-- **The cup product in bidegree `(2, 2)` does not see the scalars**, on cocycles: both sides
are the Alexander–Whitney formula on the same iterated function spaces. -/
theorem _root_.TauCeti.TopPairing.cupCocycles_two_two_restrictScalarsInt
    (a : cocycles (TopRep.restrictScalarsInt.obj X) 2)
    (b : cocycles (TopRep.restrictScalarsInt.obj Y) 2) :
    cocyclesRestrictScalarsIntEquiv Z (2 + 2) (P.restrictScalarsInt.cupCocycles 2 2 a b) =
      P.cupCocycles 2 2 (cocyclesRestrictScalarsIntEquiv X 2 a)
        (cocyclesRestrictScalarsIntEquiv Y 2 b) := by
  refine (homogeneousCochains Z).iCycles_injective (2 + 2) (Subtype.ext ?_)
  rw [coe_iCycles_cocyclesRestrictScalarsIntEquiv, TopPairing.iCycles_cupCocycles,
    TopPairing.iCycles_cupCocycles, TopPairing.coe_cupCochain, TopPairing.coe_cupCochain,
    coe_iCycles_cocyclesRestrictScalarsIntEquiv, coe_iCycles_cocyclesRestrictScalarsIntEquiv]
  rfl

/-- **The cup product in bidegree `(2, 2)` does not see the scalars**: under
`restrictScalarsIntEquiv`, the cup product of the underlying additive pairing is that of `P`. -/
theorem _root_.TauCeti.TopPairing.cup_two_two_restrictScalarsInt
    (a : continuousCohomology 2 (TopRep.restrictScalarsInt.obj X))
    (b : continuousCohomology 2 (TopRep.restrictScalarsInt.obj Y)) :
    restrictScalarsIntEquiv Z (2 + 2) (P.restrictScalarsInt.cup 2 2 a b) =
      P.cup 2 2 (restrictScalarsIntEquiv X 2 a) (restrictScalarsIntEquiv Y 2 b) := by
  obtain ⟨a, rfl⟩ :=
    (homogeneousCochains (TopRep.restrictScalarsInt.obj X)).homologyπ_surjective 2 a
  obtain ⟨b, rfl⟩ :=
    (homogeneousCochains (TopRep.restrictScalarsInt.obj Y)).homologyπ_surjective 2 b
  rw [TopPairing.cup_π, restrictScalarsIntEquiv_π, restrictScalarsIntEquiv_π,
    restrictScalarsIntEquiv_π, TopPairing.cup_π, P.cupCocycles_two_two_restrictScalarsInt]

end RestrictScalars

section Dot

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)]

/-- **The integral dot product** `ℤ_p[Γ/H](1) × ℤ_p[Γ/H](1) → ℤ_p(2)`, `(φ, ψ) ↦ ∑_t φ(t) ψ(t)`,
the integral form of `LocalPairing`'s `dotPairing`. -/
def intDotPairing :
    TopPairing (twistPermRep p s χ H) (twistPermRep p s χ H) (intTwistRep ρ p χ 2) :=
  letI := Fintype.ofFinite (Gamma ρ ⧸ H)
  { bil := LinearMap.mk₂ ℤ_[p]
      (fun (φ ψ : Gamma ρ ⧸ H → ℤ_[p]) ↦ ∑ t, φ t * ψ t)
      (fun φ φ' ψ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun φ ψ ψ' ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    cont := continuous_finsetSum _ fun t _ ↦
      ((continuous_apply t).comp continuous_fst).mul ((continuous_apply t).comp continuous_snd)
    equivariant := fun g φ ψ ↦ by
      have key := sum_smul_mul_smul (Uv := H) (U := H) (fun t ↦ t) (MonoidHom.id _)
        (fun _ _ ↦ rfl) (AbelianSplitting.toGammaHom ρ s g)
        ((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) φ ψ
      simp only [MonoidHom.id_apply] at key
      change ∑ t, (((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) •
            φ ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • t)) *
          (((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) •
            ψ ((AbelianSplitting.toGammaHom ρ s g)⁻¹ • t)) =
        (((χ ^ 2) (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p]) • ∑ t, φ t * ψ t
      rw [key]
      congr 1
      simp only [pow_two, MonoidHom.mul_apply, Units.val_mul] }

omit [IsTopologicalGroup G] in
theorem intDotPairing_bil (φ ψ : Gamma ρ ⧸ H → ℤ_[p]) :
    letI := Fintype.ofFinite (Gamma ρ ⧸ H)
    (intDotPairing p s χ H).bil φ ψ = ∑ t, φ t * ψ t :=
  rfl

end Dot


section Conv

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (p : ℕ) [Fact p.Prime]

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
theorem quotPermAction_smul_smul (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) (g : Gamma ρ) (α : Gamma ρ ⧸ U.toSubgroup) (y : Gamma ρ ⧸ H → ℤ_[p])
    (x : Gamma ρ ⧸ H) :
    quotPermAction p U hU (g • α) y (g • x) = quotPermAction p U hU α y x := by
  induction α using QuotientGroup.induction_on with
  | H a =>
    rw [MulAction.Quotient.smul_mk, quotPermAction_mk, quotPermAction_mk, smul_eq_mul, mul_inv_rev,
      mul_smul, inv_smul_smul]

/-- `φ ↦ ∑_α φ(α) α y`, `ℤ_p[Γ/U] → ℤ_p[Γ/H]` for `U ≤ H` open normal: specialization at `y`
factors through it (`specH_eq_comp_quotConv`). -/
def quotConv (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)} (hU : U.toSubgroup ≤ H)
    (y : Gamma ρ ⧸ H → ℤ_[p]) : gammaPermRep ρ p U.toSubgroup ⟶ gammaPermRep ρ p H :=
  letI := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  TopRep.ofHom
    { toContinuousLinearMap :=
        ∑ α, (ContinuousLinearMap.proj α).smulRight (quotPermAction p U hU α y)
      isIntertwining' := fun g ↦ by
        ext φ x
        change (∑ α, ((ContinuousLinearMap.proj α).smulRight (quotPermAction p U hU α y) :
            (Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) →L[ℤ_[p]] (Gamma ρ ⧸ H → ℤ_[p])))
              (fun z ↦ φ (g⁻¹ • z)) x =
          (∑ α, ((ContinuousLinearMap.proj α).smulRight (quotPermAction p U hU α y) :
            (Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) →L[ℤ_[p]] (Gamma ρ ⧸ H → ℤ_[p]))) φ (g⁻¹ • x)
        simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun α ↦ ?_
        rw [MulAction.toPerm_apply, quotPermAction_smul_smul] }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem quotConv_apply (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) (y : Gamma ρ ⧸ H → ℤ_[p]) (φ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) :
    letI := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
    (quotConv p U hU y).hom.toContinuousLinearMap φ = ∑ α, φ α • quotPermAction p U hU α y := by
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  change (∑ α, ((ContinuousLinearMap.proj α).smulRight (quotPermAction p U hU α y) :
    (Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) →L[ℤ_[p]] (Gamma ρ ⧸ H → ℤ_[p]))) φ = _
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
open scoped Classical in
theorem quotConv_single (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) (y : Gamma ρ ⧸ H → ℤ_[p]) :
    (quotConv p U hU y).hom.toContinuousLinearMap (Pi.single 1 1) = y := by
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  rw [quotConv_apply, Finset.sum_eq_single 1 (fun α _ hα ↦ by rw [Pi.single_eq_of_ne hα, zero_smul])
    (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul, map_one]
  rfl

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

omit [IsTopologicalGroup G] in
/-- Specialization does not depend on the open normal subgroup. -/
theorem specH_eq {H : Subgroup (Gamma ρ)} (U V : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ H) (hV : V.toSubgroup ≤ H) (y : Gamma ρ ⧸ H → ℤ_[p]) :
    specH p s χ U hU y = specH p s χ V hV y := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  change lamAct p U hU l y = lamAct p V hV l y
  rw [lamAct_eq p U V hU hV]

omit [IsTopologicalGroup G] in
open scoped Classical in
/-- **Specialization at `y` factors through `ℤ_p[Γ/U]`**: it is specialization at the basis
vector `δ_1` followed by `quotConv`. -/
theorem specH_eq_comp_quotConv (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) (y : Gamma ρ ⧸ H → ℤ_[p]) :
    specH p s χ U hU y = specH p s χ U le_rfl (Pi.single 1 1) ≫
      twistMap _ ((TopRep.resFunctor s.toGammaHom).map (quotConv p U hU y)) := by
  rw [specH_comp p s χ (quotConv p U hU y) U le_rfl hU, quotConv_single]

/-- **Right translation** `ψ ↦ ψ(· x)` on `ℤ_p[Γ/U]`, for `U` normal. -/
def rightTransl (U : OpenNormalSubgroup (Gamma ρ)) (x : Gamma ρ ⧸ U.toSubgroup) :
    gammaPermRep ρ p U.toSubgroup ⟶ gammaPermRep ρ p U.toSubgroup :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun β ↦ ContinuousLinearMap.proj (β * x)
      isIntertwining' := fun g ↦ by
        ext φ β
        change φ (g⁻¹ • (β * x)) = φ (g⁻¹ • β * x)
        rw [smul_mul_quotient] }

end Conv


section LocalCoeff

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {ι : G' →* G} (hι : Continuous ι) {p : ℕ} [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G'] [IsTopologicalGroup G']
  [Fact p.Prime] in
theorem gammaQuotMap_smul (q : ℕ) (a : Gamma (ρ.comp ι))
    (x : Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) q) :
    gammaQuotMap ι q (a • x) = gammaComap ρ ι a • gammaQuotMap ι q x := by
  induction x using QuotientGroup.induction_on with
  | H x => rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
open scoped Classical in
/-- `π_{n,*}` on functions: the sum over the fibre of `T_n → T_{b,n}`. -/
theorem localPush_apply_eq_sum {L : Subgroup (TopologicalAbelianization D)}
    (hL : IsImageStable (ρ.comp ι) L) (b n : ℕ)
    [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))]
    (F : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p])
    (t : Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n) :
    letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))
    (localPush hι s χ hL b n).hom.toContinuousLinearMap F t =
      ∑ x, if Subgroup.quotientMapOfLE (gammaLevel_le_localLevel hL b n) x = t then
        F (gammaQuotMap ι (p ^ n) x) else 0 := by
  let := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))
  change (∑ x, (if Subgroup.quotientMapOfLE (gammaLevel_le_localLevel hL b n) x = t then
      ContinuousLinearMap.proj x else 0 :
        (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n) → ℤ_[p]) →L[ℤ_[p]] ℤ_[p]))
      (fun x ↦ F (gammaQuotMap ι (p ^ n) x)) = _
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
/-- `π_{n,*}` is equivariant for `Γ_v`, acting on `T_n` through `Γ_v → Γ`. -/
theorem localPush_apply_smul {L : Subgroup (TopologicalAbelianization D)}
    (hL : IsImageStable (ρ.comp ι) L) (b n : ℕ)
    [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))] (a : Gamma (ρ.comp ι))
    (F : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p])
    (t : Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n) :
    (localPush hι s χ hL b n).hom.toContinuousLinearMap F (a • t) =
      (localPush hι s χ hL b n).hom.toContinuousLinearMap
        (fun x ↦ F (gammaComap ρ ι a • x)) t := by
  classical
  let := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))
  rw [localPush_apply_eq_sum, localPush_apply_eq_sum]
  refine Fintype.sum_equiv (MulAction.toPerm a⁻¹) _ _ fun x ↦ ?_
  simp only [MulAction.toPerm_apply, quotientMapOfLE_smul, gammaQuotMap_smul, map_inv,
    smul_inv_smul, inv_smul_eq_iff]

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

omit [IsTopologicalGroup G] [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- `(α u, π_{n,*}(β z)) = (u, π_{n,*}(α⁻¹ β z))` (draft §5, splitglobal.tex l.546–551), for
`α ∈ Γ_v/U_v` and `β ∈ Γ/U`. -/
theorem sum_quotPermAction_mul_localPush {L : Subgroup (TopologicalAbelianization D)}
    (hL : IsImageStable (ρ.comp ι) L) (b n : ℕ)
    [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))]
    [Finite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (hUv : (gammaComapONS ρ ι U).toSubgroup ≤ localLevel (ρ.comp ι) p hL b n)
    (u : Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n → ℤ_[p])
    (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p])
    (α : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup) (β : Gamma ρ ⧸ U.toSubgroup) :
    letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)
    ∑ t, quotPermAction p (gammaComapONS ρ ι U) hUv α u t *
        (localPush hι s χ hL b n).hom.toContinuousLinearMap (quotPermAction p U hU β z) t =
      ∑ t, u t * (localPush hι s χ hL b n).hom.toContinuousLinearMap
        (quotPermAction p U hU ((gammaComapQuot ρ ι U α)⁻¹ * β) z) t := by
  let := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)
  induction α using QuotientGroup.induction_on with
  | H a =>
    rw [← Equiv.sum_comp (MulAction.toPerm a : Equiv.Perm _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hF : (fun x ↦ quotPermAction p U hU β z (gammaComap ρ ι a • x)) =
        quotPermAction p U hU ((gammaComapQuot ρ ι U a)⁻¹ * β) z := by
      funext x
      induction β using QuotientGroup.induction_on with
      | H c =>
        rw [gammaComapQuot_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, quotPermAction_mk,
          quotPermAction_mk, mul_inv_rev, inv_inv, mul_smul]
    rw [MulAction.toPerm_apply, quotPermAction_mk, inv_smul_smul, localPush_apply_smul, hF]

end LocalCoeff


section Sums

variable {R : Type} [CommRing R] [TopologicalSpace R] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X Y : TopRep.{0} R G} {I : Type}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem sum_hom_apply (S : Finset I) (f : I → (X ⟶ Y)) (v : X.V) :
    (∑ i ∈ S, f i).hom.toContinuousLinearMap v = ∑ i ∈ S, (f i).hom.toContinuousLinearMap v :=
  map_sum (⟨⟨fun f : X ⟶ Y ↦ f.hom.toContinuousLinearMap v, rfl⟩, fun _ _ ↦ rfl⟩ :
    (X ⟶ Y) →+ Y.V) f S

private theorem coeffMap_sum_smul_apply (S : Finset I) (a : I → R) (f : I → (X ⟶ Y)) (n : ℕ)
    (z : continuousCohomology n X) :
    coeffMap (∑ i ∈ S, a i • f i) n z = ∑ i ∈ S, a i • coeffMap (f i) n z := by
  let F := ContinuousCohomology.continuousCohomologyFunctor R G n
  let A : (X ⟶ Y) →+ continuousCohomology n Y :=
    { toFun := fun f ↦ coeffMap f n z
      map_zero' := by
        have h := F.map_zero X Y
        change coeffMap (0 : X ⟶ Y) n = 0 at h
        rw [h]
        rfl
      map_add' := fun f f' ↦ by
        have h := F.map_add (f := f) (g := f')
        change coeffMap (f + f') n = coeffMap f n + coeffMap f' n at h
        rw [h]
        rfl }
  change A (∑ i ∈ S, a i • f i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := F.map_smul (a i) (f i)
  change coeffMap (a i • f i) n = a i • coeffMap (f i) n at h
  change coeffMap (a i • f i) n z = _
  rw [h]
  rfl

end Sums


section MapComp

variable {R : Type} [CommRing R] [TopologicalSpace R] {G H : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)

/-- `map φ g` after a coefficient map `f` is `map φ` of the composite. -/
theorem map_map_id {X X' : TopRep.{0} R G} {Y : TopRep.{0} R H} (f : X ⟶ X')
    (g : TopRep.res (φ : H →* G) X' ⟶ Y) (k : ℕ) (x : continuousCohomology k X) :
    ContinuousCohomology.map φ g k (ContinuousCohomology.map (ContinuousMonoidHom.id _) f k x) =
      ContinuousCohomology.map φ ((TopRep.resFunctor _).map f ≫ g) k x := by
  have h := ContinuousCohomology.map_comp (ContinuousMonoidHom.id _) φ f g k
  exact (ConcreteCategory.congr_hom h x).symm

/-- `map φ g` is `map φ 𝟙` followed by the coefficient map `g`. -/
theorem map_eq_coeffMap_map {X : TopRep.{0} R G} {Y : TopRep.{0} R H}
    (g : TopRep.res (φ : H →* G) X ⟶ Y) (k : ℕ) (x : continuousCohomology k X) :
    ContinuousCohomology.map φ g k x =
      coeffMap g k (ContinuousCohomology.map φ (𝟙 _) k x) := by
  have h := ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id _) (𝟙 _) g k
  rw [CategoryTheory.Functor.map_id] at h
  erw [Category.id_comp] at h
  exact ConcreteCategory.congr_hom h x

omit [IsTopologicalGroup H] in
/-- `coeffMap_comp`, applied to a class. -/
theorem coeffMap_map_id {X X' X'' : TopRep.{0} R G} (f : X ⟶ X') (g : X' ⟶ X'') (k : ℕ)
    (x : continuousCohomology k X) :
    coeffMap g k (ContinuousCohomology.map (ContinuousMonoidHom.id _) f k x) =
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (f ≫ g) k x :=
  (ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.coeffMap_comp f g k) x).symm

/-- A class whose restriction along `φ` vanishes still does after a coefficient map. -/
theorem map_map_id_eq_zero {X X' : TopRep.{0} R G} (f : X ⟶ X') (k : ℕ)
    (x : continuousCohomology k X) (hx : ContinuousCohomology.map φ (𝟙 _) k x = 0) :
    ContinuousCohomology.map φ (𝟙 _) k (ContinuousCohomology.map (ContinuousMonoidHom.id _) f k x) =
      0 := by
  rw [map_map_id, Category.comp_id, map_eq_coeffMap_map, hx, map_zero]

end MapComp


section PushPullPair

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')]

open scoped Classical in
omit [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ H')] in
/-- `N_W = Σ_{H'/H}` on functions: the sum over the fibre of `Γ/H → Γ/H'`. -/
theorem twistPermPushPull_apply (φ : Gamma ρ ⧸ H → ℤ_[p]) (t : Gamma ρ ⧸ H) :
    letI := Fintype.ofFinite (Gamma ρ ⧸ H)
    (twistPermPush p s χ h ≫ twistPermPull p s χ h).hom.toContinuousLinearMap φ t =
      ∑ x, if Subgroup.quotientMapOfLE h x = Subgroup.quotientMapOfLE h t then φ x else 0 := by
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  change (∑ x, (if Subgroup.quotientMapOfLE h x = Subgroup.quotientMapOfLE h t then
      ContinuousLinearMap.proj x else 0 : (Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] ℤ_[p])) φ = _
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> rfl

omit [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ H')] in
/-- **`N_W` is self-adjoint** for the dot product. -/
theorem intDotPairing_precomp_pushPull :
    (intDotPairing p s χ H).precomp (twistPermPush p s χ h ≫ twistPermPull p s χ h) (𝟙 _) =
      (intDotPairing p s χ H).precomp (𝟙 _) (twistPermPush p s χ h ≫ twistPermPull p s χ h) := by
  classical
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  refine TopPairing.ext (LinearMap.ext₂ fun φ ψ ↦ ?_)
  rw [TopPairing.precomp_bil, TopPairing.precomp_bil, intDotPairing_bil, intDotPairing_bil]
  change ∑ t, (twistPermPush p s χ h ≫ twistPermPull p s χ h).hom.toContinuousLinearMap φ t *
      ψ t = ∑ t, φ t *
        (twistPermPush p s χ h ≫ twistPermPull p s χ h).hom.toContinuousLinearMap ψ t
  have e1 := twistPermPushPull_apply p s χ h φ
  have e2 := twistPermPushPull_apply p s χ h ψ
  simp only [e1, e2, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hxt : Subgroup.quotientMapOfLE h x = Subgroup.quotientMapOfLE h t
  · simp [hxt]
  · simp [hxt, Ne.symm hxt]

omit [Finite (Gamma ρ ⧸ H')] in
/-- `N_W` moves across the cup product for the dot product. -/
theorem intDotPairing_cup_pushPull (X Y : continuousCohomology 2 (twistPermRep p s χ H)) :
    (intDotPairing p s χ H).cup 2 2
        (coeffMap (twistPermPush p s χ h ≫ twistPermPull p s χ h) 2 X) Y =
      (intDotPairing p s χ H).cup 2 2 X
        (coeffMap (twistPermPush p s χ h ≫ twistPermPull p s χ h) 2 Y) := by
  have h1 := (intDotPairing p s χ H).cup_coeffMap_precomp
    (twistPermPush p s χ h ≫ twistPermPull p s χ h) (𝟙 _) 2 2 X Y
  have h2 := (intDotPairing p s χ H).cup_coeffMap_precomp (𝟙 _)
    (twistPermPush p s χ h ≫ twistPermPull p s χ h) 2 2 X Y
  rw [ContinuousCohomology.coeffMap_id] at h1 h2
  rw [intDotPairing_precomp_pushPull] at h1
  exact h1.trans h2.symm

variable [CompactSpace D] [CompactSpace (OuterPullback ρ)]
  [TotallyDisconnectedSpace (OuterPullback ρ)]
  (m : ℕ) (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))

omit [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [Finite (Gamma ρ ⧸ H')] in
/-- Reduction commutes with `N_W`. -/
theorem twistPermPushPull_comp_levelReduce :
    TopRep.restrictScalarsInt.map (twistPermPush p s χ h ≫ twistPermPull p s χ h) ≫
        levelReduce p s χ H m =
      levelReduce p s χ H m ≫ ofDiscreteModuleMap
        (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).f.toIntLinearMap
        fun g v ↦ (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).f_smul g v := by
  classical
  refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun φ ↦
    funext fun y ↦ ?_))
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Gamma ρ ⧸ H → ℤ_[p], ψ = φ := ⟨φ, rfl⟩
  subst hψ
  change PadicInt.toZModPow m
      ((twistPermPush p s χ h ≫ twistPermPull p s χ h).hom.toContinuousLinearMap ψ y) =
    fiberSum p m h (fun x ↦ PadicInt.toZModPow m (ψ x)) (Subgroup.quotientMapOfLE h y)
  rw [twistPermPushPull_apply, fiberSum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

omit [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [Finite (Gamma ρ ⧸ H')] in
/-- Reduction on cohomology commutes with `N_W`. -/
theorem levelEdgeCoeffsPushPull_reduceH (Y : continuousCohomology 2 (twistPermRep p s χ H)) :
    coeffMap (ofDiscreteModuleMap (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).f.toIntLinearMap
        fun g v ↦ (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).f_smul g v) 2
        (reduceH p s χ H m 2 Y) =
      reduceH p s χ H m 2 (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (twistPermPush p s χ h ≫ twistPermPull p s χ h) 2 Y) := by
  rw [reduceH, reduceH]
  have h0 := map_restrictScalarsInt_map_symm (twistPermPush p s χ h ≫ twistPermPull p s χ h) 2 Y
  have h1 := ConcreteCategory.congr_hom (ContinuousCohomology.map_id_comp
    (TopRep.restrictScalarsInt.map (twistPermPush p s χ h ≫ twistPermPull p s χ h))
    (levelReduce p s χ H m) 2) ((ContCohomology.restrictScalarsIntEquiv _ 2).symm Y)
  have h2 := ConcreteCategory.congr_hom (ContinuousCohomology.map_id_comp
    (levelReduce p s χ H m) (ofDiscreteModuleMap
      (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).f.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH).f_smul g v) 2)
    ((ContCohomology.restrictScalarsIntEquiv _ 2).symm Y)
  rw [CategoryTheory.comp_apply] at h1 h2
  refine (h2.symm.trans ?_).trans (h1.trans (congrArg _ h0))
  erw [twistPermPushPull_comp_levelReduce p s χ h m hρ hχ hH]
  rfl

omit [Finite (Gamma ρ ⧸ H')] in
/-- **`N_W` on the edge classes**: the edge class of `N_W z` is `N_W` of the edge class of `z`,
for `z` of geometric degree zero and a centre-free `Δ`. -/
theorem levelEdgeMod_pushPull [T2Space (OuterPullback ρ)] (hc : Subgroup.center D = ⊥)
    (Y : continuousCohomology 2 (twistPermRep p s χ H))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 Y = 0) :
    levelEdgeMod p s χ H hρ hχ hH m (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (twistPermPush p s χ h ≫ twistPermPull p s χ h) 2 Y) =
      levelEdgePushPull p s χ m h hρ hχ hH (levelEdgeMod p s χ H hρ hχ hH m Y) := by
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
    have := compactSpace_geomKernel ρ
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  unfold levelEdgeMod
  rw [← levelEdgeCoeffsPushPull_reduceH]
  exact edge_coeffMap hN (levelEdgeCoeffsPushPull p s χ m h hρ hχ hH)
    (reduceH_mem_restrictionKernel p s χ H hc m Y hY)

end PushPullPair


section Helpers

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

private theorem coeffMap_add_apply' {X Y : TopRep.{0} ℤ_[p] (OuterPullback ρ)} (f f' : X ⟶ Y)
    (n : ℕ) (z : continuousCohomology n X) :
    coeffMap (f + f') n z = coeffMap f n z + coeffMap f' n z := by
  have h := (ContinuousCohomology.continuousCohomologyFunctor ℤ_[p] (OuterPullback ρ) n).map_add
    (f := f) (g := f')
  change coeffMap (f + f') n = coeffMap f n + coeffMap f' n at h
  rw [h]
  rfl

private theorem coeffMap_smul_apply' {X Y : TopRep.{0} ℤ_[p] (OuterPullback ρ)} (a : ℤ_[p])
    (f : X ⟶ Y) (n : ℕ) (z : continuousCohomology n X) :
    coeffMap (a • f) n z = a • coeffMap f n z := by
  have h :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ_[p] (OuterPullback ρ) n).map_smul a f
  change coeffMap (a • f) n = a • coeffMap f n at h
  rw [h]
  rfl

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

/-- Specialization of a class is additive in the vector. -/
theorem map_specH_add {H : Subgroup (Gamma ρ)} (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ H) (y y' : Gamma ρ ⧸ H → ℤ_[p]) (d : metroCohomology p s χ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (specH p s χ U hU (y + y')) 2 d =
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (specH p s χ U hU y) 2 d +
        ContinuousCohomology.map (ContinuousMonoidHom.id _) (specH p s χ U hU y') 2 d := by
  have h : specH p s χ U hU (y + y') = specH p s χ U hU y + specH p s χ U hU y' := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun l ↦ ?_
    exact map_add (lamAct p U hU l) y y'
  rw [h]
  exact coeffMap_add_apply' p _ _ 2 d

/-- Specialization of a class is linear in the vector. -/
theorem map_specH_smul {H : Subgroup (Gamma ρ)} (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ H) (a : ℤ_[p]) (y : Gamma ρ ⧸ H → ℤ_[p]) (d : metroCohomology p s χ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (specH p s χ U hU (a • y)) 2 d =
      a • ContinuousCohomology.map (ContinuousMonoidHom.id _) (specH p s χ U hU y) 2 d := by
  have h : specH p s χ U hU (a • y) = a • specH p s χ U hU y := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    refine ContinuousLinearMap.ext fun l ↦ ?_
    exact map_smul (lamAct p U hU l) a y
  rw [h]
  exact coeffMap_smul_apply' p a _ 2 d

omit [IsTopologicalGroup G] in
/-- `N_W` after specialization at `y` is specialization at `N_W y`. -/
theorem specH_comp_pushPull {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ H) (y : Gamma ρ ⧸ H → ℤ_[p]) :
    specH p s χ U hU y ≫ (twistPermPush p s χ h ≫ twistPermPull p s χ h) =
      specH p s χ U hU ((gammaPull p h).hom.toContinuousLinearMap
        ((gammaPush p h).hom.toContinuousLinearMap y)) := by
  rw [← Category.assoc, twistPermPush, specH_comp p s χ _ U hU (hU.trans h), twistPermPull,
    specH_comp p s χ _ U _ hU]

omit [TopologicalSpace G] [IsTopologicalGroup G]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
open scoped Classical in
/-- **Self-adjointness of `N_W`, for vectors** (draft §5, splitglobal.tex l.526–529): if a
linear form `f` on `ℤ_p[Γ/H]` kills the image of `N_W`, then its vector `t ↦ f(δ_t)` is killed
by `N_W`. -/
theorem pushPull_dual_eq_zero {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)]
    (f : (Gamma ρ ⧸ H → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p])
    (hf : ∀ y, f ((gammaPull p h).hom.toContinuousLinearMap
      ((gammaPush p h).hom.toContinuousLinearMap y)) = 0) :
    (gammaPull p h).hom.toContinuousLinearMap
      ((gammaPush p h).hom.toContinuousLinearMap fun t ↦ f (Pi.single t 1)) = 0 := by
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  have hpp : ∀ (y : Gamma ρ ⧸ H → ℤ_[p]) (t : Gamma ρ ⧸ H),
      (gammaPull p h).hom.toContinuousLinearMap ((gammaPush p h).hom.toContinuousLinearMap y) t =
        ∑ x, if Subgroup.quotientMapOfLE h x = Subgroup.quotientMapOfLE h t then y x else 0 := by
    intro y t
    rw [gammaPull_apply]
    change (∑ x, (if Subgroup.quotientMapOfLE h x = Subgroup.quotientMapOfLE h t then
      ContinuousLinearMap.proj x else 0 : (Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] ℤ_[p])) y = _
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> rfl
  funext t
  have hδ : (gammaPull p h).hom.toContinuousLinearMap
      ((gammaPush p h).hom.toContinuousLinearMap (Pi.single t 1)) =
      ∑ x, if Subgroup.quotientMapOfLE h x = Subgroup.quotientMapOfLE h t then
        (Pi.single x 1 : Gamma ρ ⧸ H → ℤ_[p]) else 0 := by
    funext x'
    rw [hpp, Finset.sum_apply, Finset.sum_eq_single t (fun x _ hx ↦ by simp [hx])
      (by simp), Finset.sum_eq_single x' (fun x _ hx ↦ by
        split_ifs <;> simp [Ne.symm hx]) (by simp)]
    by_cases hq : Subgroup.quotientMapOfLE h t = Subgroup.quotientMapOfLE h x'
    · simp [hq]
    · simp [hq, Ne.symm hq]
  rw [hpp, Pi.zero_apply]
  refine Eq.trans ?_ (hf (Pi.single t 1))
  rw [hδ, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

end Helpers

section Pairing

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {G' : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {ι : G' →* G} (hι : Continuous ι) {p : ℕ} [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)]

/-- Right translation by `x` on `ℤ_p[Γ/U](1)`, restricted to `Π_v`. -/
def resRightTransl (U : OpenNormalSubgroup (Gamma ρ)) (x : Gamma ρ ⧸ U.toSubgroup) :
    TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup) ⟶
      TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup) :=
  (TopRep.resFunctor _).map (twistMap _ ((TopRep.resFunctor s.toGammaHom).map (rightTransl p U x)))

omit [IsTopologicalGroup G] [IsTopologicalGroup G']
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The pairing `dotLevel U x` is `dotLevel U 1` after right translation by `x`. -/
theorem dotLevel_precomp_resRightTransl (U : OpenNormalSubgroup (Gamma ρ))
    (x : Gamma ρ ⧸ U.toSubgroup) :
    (dotLevel ι hι p s χ U 1).precomp (𝟙 _) (resRightTransl hι s χ U x) =
      dotLevel ι hι p s χ U x := by
  refine TopPairing.ext (LinearMap.ext₂ fun φ ψ ↦ ?_)
  rw [TopPairing.precomp_bil]
  change (dotLevel ι hι p s χ U 1).bil φ (fun β ↦ ψ (β * x)) = _
  simp only [dotLevel, LinearMap.mk₂_apply, mul_one]


variable {L : Subgroup (TopologicalAbelianization D)} (hL : IsImageStable (ρ.comp ι) L) (b n : ℕ)
  [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))]
  [Finite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)]
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
  (hUv : (gammaComapONS ρ ι U).toSubgroup ≤ localLevel (ρ.comp ι) p hL b n)
  (u : Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n → ℤ_[p])
  (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p])

/-- The coefficient `(u, π_{n,*}(x z))` for `x ∈ Γ/U`. -/
def pairCoeff (x : Gamma ρ ⧸ U.toSubgroup) : ℤ_[p] :=
  letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)
  ∑ t, u t * (localPush hι s χ hL b n).hom.toContinuousLinearMap (quotPermAction p U hU x z) t

omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
/-- **The pairing of the specializations at finite level** (draft §5, splitglobal.tex
l.544–553): `(∑_α φ(α) α u, π_{n,*} ∑_β ψ(β) β z) = ∑_α φ(α) ∑_x (u, π_{n,*}(x z)) ψ(α x)`. -/
theorem sum_quotConv_mul_localPush (φ : Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup → ℤ_[p])
    (ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) :
    letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)
    letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
    letI := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
    ∑ t, (∑ α, φ α • quotPermAction p (gammaComapONS ρ ι U) hUv α u :
          Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n → ℤ_[p]) t *
        (localPush hι s χ hL b n).hom.toContinuousLinearMap
          (∑ β, ψ β • quotPermAction p U hU β z : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) t =
      ∑ α, φ α * ∑ x, pairCoeff hι s χ hL b n U hU u z x * ψ (gammaComapQuot ρ ι U α * 1 * x) := by
  let := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)
  let := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ (gammaComapONS ρ ι U).toSubgroup)
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  calc _ = ∑ α, φ α * ∑ β, ψ β *
        pairCoeff hι s χ hL b n U hU u z ((gammaComapQuot ρ ι U α)⁻¹ * β) := by
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hE : ∀ β, pairCoeff hι s χ hL b n U hU u z ((gammaComapQuot ρ ι U α)⁻¹ * β) =
            ∑ t, quotPermAction p (gammaComapONS ρ ι U) hUv α u t *
              (localPush hι s χ hL b n).hom.toContinuousLinearMap
                (quotPermAction p U hU β z) t :=
          fun β ↦ (sum_quotPermAction_mul_localPush hι s χ hL b n U hU hUv u z α β).symm
        simp only [hE, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        congr 1
        rw [← Equiv.sum_comp (Equiv.mulLeft (gammaComapQuot ρ ι U α))]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_one]
        ring


omit [IsTopologicalGroup G] [IsTopologicalGroup G'] in
/-- The dot product of the two specializations at finite level is a combination of the pairings
`dotLevel U x`, after right translations. -/
theorem intDotPairing_precomp_eq :
    letI := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
    (intDotPairing p (s.comap ι hι) (χ.comp ι) (localLevel (ρ.comp ι) p hL b n)).precomp
        (twistMap _ ((TopRep.resFunctor (s.comap ι hι).toGammaHom).map
          (quotConv p (gammaComapONS ρ ι U) hUv u)))
        ((TopRep.resFunctor _).map (twistMap _ ((TopRep.resFunctor s.toGammaHom).map
          (quotConv p U hU z))) ≫ localPush hι s χ hL b n) =
      (dotLevel ι hι p s χ U 1).precomp (𝟙 _)
        (∑ x, pairCoeff hι s χ hL b n U hU u z x • resRightTransl hι s χ U x) := by
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  refine TopPairing.ext (LinearMap.ext₂ fun φ ψ ↦ ?_)
  rw [TopPairing.precomp_bil, TopPairing.precomp_bil, sum_hom_apply]
  change (intDotPairing p (s.comap ι hι) (χ.comp ι) (localLevel (ρ.comp ι) p hL b n)).bil
      ((quotConv p (gammaComapONS ρ ι U) hUv u).hom.toContinuousLinearMap φ)
      ((localPush hι s χ hL b n).hom.toContinuousLinearMap
        ((quotConv p U hU z).hom.toContinuousLinearMap ψ)) =
    (dotLevel ι hι p s χ U 1).bil φ
      (∑ x, pairCoeff hι s χ hL b n U hU u z x • fun β ↦ ψ (β * x))
  rw [intDotPairing_bil, quotConv_apply, quotConv_apply, sum_quotConv_mul_localPush]
  simp only [dotLevel, LinearMap.mk₂_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

omit [IsTopologicalGroup G] in
/-- **The cup product of the specializations at finite level** is the combination of the cup
products for the pairings `dotLevel U x` with the coefficients `(u, π_{n,*}(x z))`. -/
theorem cup_quotConv_localPush
    (dU : continuousCohomology 2
      (twistPermRep p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U).toSubgroup))
    (cU : continuousCohomology 2
      (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup))) :
    letI := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
    (intDotPairing p (s.comap ι hι) (χ.comp ι) (localLevel (ρ.comp ι) p hL b n)).cup 2 2
        (coeffMap (twistMap _ ((TopRep.resFunctor (s.comap ι hι).toGammaHom).map
          (quotConv p (gammaComapONS ρ ι U) hUv u))) 2 dU)
        (coeffMap ((TopRep.resFunctor _).map (twistMap _ ((TopRep.resFunctor s.toGammaHom).map
          (quotConv p U hU z))) ≫ localPush hι s χ hL b n) 2 cU) =
      ∑ x, pairCoeff hι s χ hL b n U hU u z x • (dotLevel ι hι p s χ U x).cup 2 2 dU cU := by
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  rw [TopPairing.cup_coeffMap_precomp, intDotPairing_precomp_eq, ← TopPairing.cup_coeffMap_precomp,
    ContinuousCohomology.coeffMap_id, coeffMap_sum_smul_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, ← dotLevel_precomp_resRightTransl hι s χ U x, ← TopPairing.cup_coeffMap_precomp,
    ContinuousCohomology.coeffMap_id]



omit [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ι)), Finite (Gamma (ρ.comp ι) ⧸ U.toSubgroup)] in
/-- **Restriction to `Π_v` preserves geometric degree zero**: `Δ ≤ Π_v → Π` is `Δ ≤ Π`. -/
theorem map_incl_map_comapHom_eq_zero {X : TopRep.{0} ℤ_[p] (OuterPullback ρ)}
    {Y : TopRep.{0} ℤ_[p] (OuterPullback (ρ.comp ι))}
    (g : TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
      X ⟶ Y) (k : ℕ) (x : continuousCohomology k X)
    (hx : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) k x = 0) :
    ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ι)) (𝟙 _) k
      (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) g k x) = 0 := by
  rw [map_eq_coeffMap_map (OuterPullback.comapHom ρ ι hι) g]
  apply map_map_id_eq_zero
  have h := ContinuousCohomology.map_comp (OuterPullback.comapHom ρ ι hι)
    (OuterPullback.inclHom (ρ.comp ι))
    (𝟙 (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
      X))
    (𝟙 (TopRep.res (OuterPullback.inclHom (ρ.comp ι) : D →* OuterPullback (ρ.comp ι))
      (TopRep.res (OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ)
        X))) k
  rw [CategoryTheory.Functor.map_id] at h
  erw [Category.comp_id] at h
  rw [← CategoryTheory.comp_apply, ← h]
  have e : (OuterPullback.comapHom ρ ι hι).comp (OuterPullback.inclHom (ρ.comp ι)) =
      OuterPullback.inclHom ρ :=
    ContinuousMonoidHom.ext fun d ↦ OuterPullback.comap_incl ρ ι d
  suffices ∀ ψ : D →ₜ* OuterPullback ρ, ψ = OuterPullback.inclHom ρ →
      ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : D →* OuterPullback ρ) X)) k x = 0 from
    this _ e
  rintro ψ rfl
  exact hx

open scoped Classical in
/-- **The coefficient computation** (draft §5, splitglobal.tex l.544–553): for a pairing
measure `μ` of `(d, c)`, the trace of the local cup product of the specialization of `d` at `u`
with `π_{n,*}` of the restriction of the specialization of `c` at `z` is `(u, π_{n,*}(μ z))`. -/
theorem tr_cup_spec_localPush
    (tr : continuousCohomology (2 + 2) (intTwistRep (ρ.comp ι) p (χ.comp ι) 2) →ₗ[ℤ_[p]] ℤ_[p])
    (d : metroCohomology p (s.comap ι hι) (χ.comp ι)) (c : metroCohomology p s χ) (μ : Lam ρ p)
    (hμ : IsPairingMeasure ι hι p s χ tr d c μ) (U₀ : OpenNormalSubgroup (Gamma (ρ.comp ι)))
    (hU₀ : U₀.toSubgroup ≤ localLevel (ρ.comp ι) p hL b n) :
    letI := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)
    tr ((intDotPairing p (s.comap ι hι) (χ.comp ι) (localLevel (ρ.comp ι) p hL b n)).cup 2 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p (s.comap ι hι) (χ.comp ι) U₀ hU₀ u) 2 d)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (localPush hι s χ hL b n) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU z) 2 c))) =
      ∑ t, u t * (localPush hι s χ hL b n).hom.toContinuousLinearMap (lamAct p U hU μ z) t := by
  let := Fintype.ofFinite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  have hUv : (gammaComapONS ρ ι U).toSubgroup ≤ localLevel (ρ.comp ι) p hL b n :=
    fun g hg ↦ gammaLevel_le_localLevel hL b n (hU hg)
  have hX : ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (specH p (s.comap ι hι) (χ.comp ι) U₀ hU₀ u) 2 d =
      coeffMap (twistMap _ ((TopRep.resFunctor (s.comap ι hι).toGammaHom).map
        (quotConv p (gammaComapONS ρ ι U) hUv u))) 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U) le_rfl (Pi.single 1 1)) 2
          d) := by
    rw [specH_eq p _ _ U₀ (gammaComapONS ρ ι U) hU₀ hUv, specH_eq_comp_quotConv]
    exact ConcreteCategory.congr_hom (ContinuousCohomology.map_id_comp _ _ 2) d
  have hY : ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (localPush hι s χ hL b n) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU z) 2 c) =
      coeffMap ((TopRep.resFunctor _).map (twistMap _ ((TopRep.resFunctor s.toGammaHom).map
          (quotConv p U hU z))) ≫ localPush hι s χ hL b n) 2
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (specH p s χ U le_rfl (Pi.single 1 1)) 2 c)) := by
    have h1 := ConcreteCategory.congr_hom (ContinuousCohomology.map_id_comp
      (specH p s χ U le_rfl (Pi.single 1 1))
      (twistMap _ ((TopRep.resFunctor s.toGammaHom).map (quotConv p U hU z))) 2) c
    rw [CategoryTheory.comp_apply] at h1
    rw [spec_eq_specH, specH_eq_comp_quotConv]
    erw [h1]
    rw [map_map_id, map_eq_coeffMap_map]
  rw [hX, hY, cup_quotConv_localPush, map_sum]
  have key : ∀ x, tr ((dotLevel ι hι p s χ U x).cup 2 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (specH p (s.comap ι hι) (χ.comp ι) (gammaComapONS ρ ι U) le_rfl (Pi.single 1 1)) 2 d)
      (ContinuousCohomology.map (OuterPullback.comapHom ρ ι hι) (𝟙 _) 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p s χ U le_rfl (Pi.single 1 1)) 2 c))) =
      (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U μ).coeff x := fun x ↦ (hμ U x).symm
  simp only [map_smul, smul_eq_mul, key]
  rw [lamAct_apply_apply]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pairCoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

end Pairing


section LevelDot

/-! ### The dot product modulo `p^m`

The cup product of `intDotPairing` reduced modulo `p^m` is the cup product of the reductions, for
the dot product of `ℤ/p^m[Γ/H](1)` with values in `ℤ/p^m(χ²)`. The target is written as the level
`ℤ/p^m[Γ/Γ](χ²)` of the tower `levelModRep` (functions on the one-point set `Γ ⧸ ⊤`), so that the
results of `MetroClassesLim.lean` on that tower apply to it. -/

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (m : ℕ)

/-- **The dot product modulo `p^m`** `ℤ/p^m[Γ/H](1) × ℤ/p^m[Γ/H](1) → ℤ/p^m(χ²)`,
`(φ, ψ) ↦ ∑_t φ(t) ψ(t)`, with `ℤ/p^m(χ²)` the functions on the one-point set `Γ ⧸ ⊤`. -/
def levelDot : LevelMod p s χ H m →+ LevelMod p s χ H m →+ LevelMod p s (χ ^ 2) ⊤ m :=
  letI := Fintype.ofFinite (Gamma ρ ⧸ H)
  AddMonoidHom.mk' (fun φ ↦ AddMonoidHom.mk' (fun ψ ↦ LevelMod.mk p s (χ ^ 2) ⊤ m fun _ ↦
      ∑ t, LevelMod.toFun p s χ H m φ t * LevelMod.toFun p s χ H m ψ t)
      fun ψ ψ' ↦ funext fun _ ↦ by
        change ∑ t, φ t * (ψ t + ψ' t) = ∑ t, φ t * ψ t + ∑ t, φ t * ψ' t
        simp only [mul_add, Finset.sum_add_distrib])
    fun φ φ' ↦ AddMonoidHom.ext fun ψ ↦ funext fun _ ↦ by
      change ∑ t, (φ t + φ' t) * ψ t = ∑ t, φ t * ψ t + ∑ t, φ' t * ψ t
      simp only [add_mul, Finset.sum_add_distrib]

omit [IsTopologicalGroup G] in
theorem levelDot_smul (x : OuterPullback ρ) (φ ψ : LevelMod p s χ H m) :
    levelDot p s χ H m (x • φ) (x • ψ) = x • levelDot p s χ H m φ ψ := by
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  funext y
  have key := sum_smul_mul_smul (Uv := H) (U := H) (fun t ↦ t) (MonoidHom.id _)
    (fun _ _ ↦ rfl) (AbelianSplitting.toGammaHom ρ s x)
    (PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]))
    (LevelMod.toFun p s χ H m φ) (LevelMod.toFun p s χ H m ψ)
  simp only [MonoidHom.id_apply, smul_eq_mul] at key
  change ∑ t, (PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
        LevelMod.toFun p s χ H m φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • t)) *
      (PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
        LevelMod.toFun p s χ H m ψ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • t)) =
    PadicInt.toZModPow m (((χ ^ 2) (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
      ∑ t, LevelMod.toFun p s χ H m φ t * LevelMod.toFun p s χ H m ψ t
  rw [key]
  congr 1
  simp only [pow_two, MonoidHom.mul_apply, Units.val_mul, map_mul]

/-- `levelDot` as a coefficient pairing of the discrete `Π`-modules `levelModRep`. -/
def levelDotPairing :
    TopPairing (levelModRep p s χ H m) (levelModRep p s χ H m) (levelModRep p s (χ ^ 2) ⊤ m) :=
  ofDiscreteModulePairing (levelDot p s χ H m) (levelDot_smul p s χ H m)

variable (ρ) in
/-- `ℤ_p(χ²)` as the constant functions `Γ ⧸ ⊤ → ℤ_p` of `ℤ_p[Γ/Γ](χ²)`. -/
def intTwistConst : intTwistRep ρ p χ 2 ⟶ twistPermRep p s (χ ^ 2) ⊤ :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toFun := fun c _ ↦ c
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := continuous_pi fun _ ↦ continuous_id }
      isIntertwining' := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl }

/-- **Reduction** `ℤ_p(χ²) → ℤ/p^m(χ²)`, through `intTwistConst`. -/
def intTwistReduce :
    TopRep.restrictScalarsInt.obj (intTwistRep ρ p χ 2) ⟶ levelModRep p s (χ ^ 2) ⊤ m :=
  TopRep.restrictScalarsInt.map (intTwistConst ρ p s χ) ≫ levelReduce p s (χ ^ 2) ⊤ m

omit [IsTopologicalGroup G] in
theorem intTwistReduce_comp_levelModCast :
    intTwistReduce p s χ (m + 1) ≫ levelModCast p s (χ ^ 2) ⊤ (Nat.le_succ m) =
      intTwistReduce p s χ m := by
  rw [intTwistReduce, intTwistReduce, Category.assoc, levelReduce_comp_levelModCast]

omit [IsTopologicalGroup G] in
/-- Reduction `ℤ_p(χ²) → ∏_m ℤ/p^m(χ²)` is a topological embedding. -/
theorem isEmbedding_intTwistReduce :
    Topology.IsEmbedding fun (c : TopRep.restrictScalarsInt.obj (intTwistRep ρ p χ 2)) (m : ℕ) ↦
      (intTwistReduce p s χ m).hom c := by
  change Topology.IsEmbedding fun (c : ℤ_[p]) (m : ℕ) ↦
    LevelMod.mk p s (χ ^ 2) ⊤ m fun _ ↦ PadicInt.toZModPow m c
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact continuous_pi fun m ↦ (continuous_levelReduce p s (χ ^ 2) ⊤ m).comp
      (continuous_pi fun _ ↦ continuous_id)
  · intro c c' h
    exact PadicInt.ext_of_toZModPow.mp fun n ↦
      congrFun (congrFun h n) (QuotientGroup.mk 1 : Gamma ρ ⧸ (⊤ : Subgroup (Gamma ρ)))

omit [IsTopologicalGroup G] in
/-- Every compatible family of reductions comes from `ℤ_p(χ²)`. -/
theorem exists_intTwistReduce_eq (y : ∀ m, levelModRep p s (χ ^ 2) ⊤ m)
    (hy : ∀ m, (levelModCast p s (χ ^ 2) ⊤ (Nat.le_succ m)).hom (y (m + 1)) = y m) :
    ∃ c : TopRep.restrictScalarsInt.obj (intTwistRep ρ p χ 2),
      ∀ m, (intTwistReduce p s χ m).hom c = y m := by
  obtain ⟨φ, hφ⟩ := LevelEdgeLim.exists_levelReduce_eq p s (χ ^ 2) ⊤ y hy
  let φ' : Gamma ρ ⧸ (⊤ : Subgroup (Gamma ρ)) → ℤ_[p] := φ
  refine ⟨(φ' (QuotientGroup.mk 1) : ℤ_[p]), fun m ↦ ?_⟩
  rw [← hφ m]
  change (levelReduce p s (χ ^ 2) ⊤ m).hom (fun _ ↦ φ' (QuotientGroup.mk 1)) =
    (levelReduce p s (χ ^ 2) ⊤ m).hom φ'
  congr 1
  funext t
  refine congrArg φ' ?_
  induction t using QuotientGroup.induction_on with
  | H γ => exact QuotientGroup.eq.mpr (Subgroup.mem_top _)

/-- **The cup product commutes with reduction modulo `p^m`**: the reduction of the cup product
of `X` and `Y` for `intDotPairing` is the cup product of their reductions for `levelDotPairing`. -/
theorem map_intTwistReduce_cup (X Y : continuousCohomology 2 (twistPermRep p s χ H)) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (intTwistReduce p s χ m) (2 + 2)
        ((ContCohomology.restrictScalarsIntEquiv (intTwistRep ρ p χ 2) (2 + 2)).symm
          ((intDotPairing p s χ H).cup 2 2 X Y)) =
      (levelDotPairing p s χ H m).cup 2 2 (reduceH p s χ H m 2 X) (reduceH p s χ H m 2 Y) := by
  have h1 : (ContCohomology.restrictScalarsIntEquiv (intTwistRep ρ p χ 2) (2 + 2)).symm
      ((intDotPairing p s χ H).cup 2 2 X Y) =
      (intDotPairing p s χ H).restrictScalarsInt.cup 2 2
        ((ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) 2).symm X)
        ((ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) 2).symm Y) := by
    rw [AddEquiv.symm_apply_eq, TopPairing.cup_two_two_restrictScalarsInt,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  rw [h1]
  refine (intDotPairing p s χ H).restrictScalarsInt.cup_map (levelDotPairing p s χ H m)
    (ContinuousMonoidHom.id _) (levelReduce p s χ H m) (levelReduce p s χ H m)
    (intTwistReduce p s χ m) (fun φ ψ ↦ ?_) 2 2 _ _
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  let φ' : Gamma ρ ⧸ H → ℤ_[p] := φ
  let ψ' : Gamma ρ ⧸ H → ℤ_[p] := ψ
  funext _
  change PadicInt.toZModPow m (∑ t, φ' t * ψ' t) =
    ∑ t, PadicInt.toZModPow m (φ' t) * PadicInt.toZModPow m (ψ' t)
  rw [map_sum]
  simp only [map_mul]

end LevelDot


section LocalSteps

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]
  {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  {ρ : Field.absoluteGaloisGroup k →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hH : IsOpen (H : Set (Gamma ρ)))

/-- **The local edge map is onto at each finite level** (draft §5, splitglobal.tex l.164–168,
for the local group `Π_v` of l.172–183). Let `k` be a finite extension of `ℚ_p` and
`ρ : G_k → Out(Δ)` a continuous outer action on `Δ = GeomProP K F p`. Then, for
`M = ℤ/p^m[Γ/H](1)`, every class of `H¹(Π ⧸ incl(Δ), H¹(incl(Δ), M))` is the edge class of a
class of `H²(Π, M)₁`, for any open subgroup `H ≤ Γ` of finite index. This is the local twin of
`levelEdge_surjective`, with no condition on `p`.

By #760's `edge_surjective`, it suffices that `H³(Π ⧸ incl(Δ), M^{incl(Δ)}) = 0`. Moving along
`Π ⧸ incl(Δ) ≅ G_k` (`toQuotientGeomKernel`, `LevelEdgeLim.map_injective_of_section`), this is
the vanishing of `H³(G_k, -)` on finite modules
(`Standard.subsingleton_continuousCohomology_padic`). -/
theorem levelEdge_surjective_local (m : ℕ) (w : LevelEdgeH p s χ H hρ hχ hH m) :
    ∃ z ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m) (geomKernel ρ),
      edge (levelEdgeCoeffs p s χ H m hρ hχ hH) z = w := by
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  have : Finite (LevelMod p s χ H m) := LevelEdgeLim.finite_levelMod p s χ H m
  refine edge_surjective (levelEdgeCoeffs p s χ H m hρ hχ hH) (LevelEdgeLim.isClosed_geomKernel ρ)
    ?_ w
  let M := FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ H m)
  let X := ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) M
  let φ := toQuotientGeomKernel ρ
  let ψ : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* Field.absoluteGaloisGroup k :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ g, φ (ψ g) = g := fun g ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply g
  have hfin : Standard.IsFiniteDiscrete k
      (TopRep.res (φ : Field.absoluteGaloisGroup k →* (OuterPullback ρ ⧸ geomKernel ρ)) X) :=
    { finite := inferInstanceAs (Finite M)
      discrete := inferInstanceAs (DiscreteTopology M)
      continuous_action := by
        change Continuous fun x : Field.absoluteGaloisGroup k × M ↦ φ x.1 • x.2
        exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd) }
  have := Standard.subsingleton_continuousCohomology_padic p k _ hfin (n := 3) le_rfl
  exact (LevelEdgeLim.map_injective_of_section φ ψ hφψ X 3).subsingleton

omit [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- **`Hⁿ(Π ⧸ incl(Δ), M ^ incl(Δ))` is finite** for `M = ℤ/p^m[Γ/H](1)` and the local group
(draft §5, splitglobal.tex l.124–129): it embeds into `Hⁿ(G_k, M ^ incl(Δ))` along
`Π ⧸ incl(Δ) ≅ G_k`, which is finite by `Standard.finite_continuousCohomology_padic`. This is
the local twin of `LevelEdgeLim.finite_fixedPoints`, with no condition on `p`. -/
theorem LevelEdgeLim.finite_fixedPoints_local (m n : ℕ) :
    Finite (continuousCohomology n (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
      (FixedPoints.addSubgroup (geomKernel ρ) (levelEdgeCoeffs p s χ H m hρ hχ hH).M))) := by
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  let φ := toQuotientGeomKernel ρ
  let ψ : OuterPullback ρ ⧸ geomKernel ρ →ₜ* Field.absoluteGaloisGroup k :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ q, φ (ψ q) = q := fun q ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply q
  set A := FixedPoints.addSubgroup (geomKernel ρ) (levelEdgeCoeffs p s χ H m hρ hχ hH).M
  have : Finite (levelEdgeCoeffs p s χ H m hρ hχ hH).M := LevelEdgeLim.finite_levelMod p s χ H m
  have : Finite A := inferInstance
  have hfin : Finite (continuousCohomology n
      (TopRep.res φ.toMonoidHom (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) A))) := by
    refine Standard.finite_continuousCohomology_padic p k _
      ⟨this, inferInstanceAs (DiscreteTopology A), ?_⟩ n
    exact (continuous_smul : Continuous fun x : (OuterPullback ρ ⧸ geomKernel ρ) × A ↦
      x.1 • x.2).comp ((φ.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
  exact @Finite.of_injective _ _ hfin _ (LevelEdgeLim.map_injective_of_section φ ψ hφψ _ n)

/-- **The local edge map is onto with `ℤ_p` coefficients** (draft §5, splitglobal.tex
l.124–129, l.164–168 and l.172–183). Let `k` be a finite extension of `ℚ_p`, `F/K` the function
field of a curve of genus `≥ 2` and `ρ : G_k → Out(Δ)` a continuous outer action on
`Δ = GeomProP K F p`, such as the local outer action at a place over `p`. Then every compatible
system of classes in `H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/H](1)))` is the edge system of a
class `z ∈ H²(Π, ℤ_p[Γ/H](1))` of geometric degree zero. For the local level `H` the
compatible systems are `H¹(k, T_pJ'_n)` (l.174–176), and this is how the proof of Lemma 5.4
pairs them with the edge class of the specialization of `d` by the local cup product
(l.534–537).

Proof sketch: as for `exists_levelEdgeMod_eq`, with `cd_p G_k = 2`
(`Standard.subsingleton_continuousCohomology_padic`) in place of `cd_p G_{K,S} ≤ 2`, so with no
condition on `p`. At each finite level the edge map is onto `H¹(G_k, H¹(Δ, ℤ/p^m[Γ/H](1)))`,
because the only possible obstruction lies in `H³(G_k, M^{incl(Δ)}) = 0` (#760's
`edge_surjective`, moved along `Π ⧸ incl(Δ) ≅ G_k`). The fibres are finite
(`Standard.finite_continuousCohomology_padic` and Hochschild–Serre), so their inverse limit is
nonempty, and a point of it lifts to `ℤ_p` coefficients, since the `lim¹` term only obstructs
injectivity (J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976),
Proposition 2.2). The lift has geometric degree zero, because its reductions do and
`H¹(Δ, ℤ/p^m[Γ/H](1))` is finite. -/
theorem exists_levelEdgeMod_eq_local (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m) (hy : y ∈ levelEdgeSystem p s χ H hρ hχ hH) :
    ∃ z : continuousCohomology 2 (twistPermRep p s χ H),
      ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0 ∧
        ∀ m, levelEdgeMod p s χ H hρ hχ hH m z = y m := by
  -- the fibres `E_m` of the edge map over `y_m` are finite and nonempty
  have : ∀ j, Finite ((LevelEdgeLim.fibreFunctor p s χ H hρ hχ hH hy).obj j) := fun j ↦
    LevelEdgeLim.finite_fibre p s χ H hρ hχ hH y j.unop
      (LevelEdgeLim.finite_fixedPoints_local p s χ H hρ hχ hH j.unop 2)
  have : ∀ j, Nonempty ((LevelEdgeLim.fibreFunctor p s χ H hρ hχ hH hy).obj j) := fun j ↦ by
    obtain ⟨w, hw, hwy⟩ := levelEdge_surjective_local p s χ H hρ hχ hH j.unop (y j.unop)
    exact ⟨⟨w, hw, hwy⟩⟩
  -- a compatible system of classes `w_m ∈ E_m`
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system
    (LevelEdgeLim.fibreFunctor p s χ H hρ hχ hH hy)
  let w : ∀ m, continuousCohomology 2 (levelModRep p s χ H m) := fun m ↦ (u (Opposite.op m)).1
  have hw : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (levelModCast p s χ H (Nat.le_succ m)) 2 (w (m + 1)) = w m := fun m ↦
    congrArg Subtype.val (hu (homOfLE (Nat.le_succ m)).op)
  -- its lift to `ℤ_p` coefficients
  obtain ⟨z, hz⟩ := Standard.exists_map_eq_of_isInverseLimit _ _
    (LevelEdgeLim.isFiniteDiscreteRep_levelModRep p s χ H hρ hχ hH) (fun m ↦ levelReduce p s χ H m)
    (fun m ↦ levelModCast p s χ H (Nat.le_succ m))
    (fun m ↦ LevelEdgeLim.levelModCast_surjective p s χ H (Nat.le_succ m))
    (fun m ↦ levelReduce_comp_levelModCast p s χ H (Nat.le_succ m))
    (LevelEdgeLim.isEmbedding_levelReduce p s χ H) (LevelEdgeLim.exists_levelReduce_eq p s χ H) 2
    w hw
  refine ⟨ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) 2 z, ?_, fun m ↦ ?_⟩
  · -- geometric degree zero, since the reductions of the lift are the `w_m ∈ H²(Π, M)₁`
    have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
    refine LevelEdgeLim.map_inclHom_eq_zero p s χ H hρ hχ hH
      (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) z fun m ↦ ?_
    rw [hz m]
    exact (u (Opposite.op m)).2.1
  · rw [levelEdgeMod, reduceH, AddEquiv.symm_apply_apply, hz m]
    exact (u (Opposite.op m)).2.2

/-- **`incl(Δ)` has finite cohomology with finite coefficients** (draft §5, splitglobal.tex
l.126–129): in the setting of `finite_continuousCohomology_local`, `Hᵇ(incl(Δ), A)` is finite for
every finite discrete `incl(Δ)`-module `A` and every `b`. These are the coefficients of the
`E₂` terms of the Hochschild–Serre spectral sequence of `1 → incl(Δ) → Π → G_k → 1`.

Proof (the two cases are in `PartI/GeomKernelFinite.lean`): `Δ` is the pro-`p` completion of
the surface group `Γ_g`, `g = genus K F`
(`Standard.nonempty_continuousMulEquiv_completion_surfaceGroup`), hence the one-relator pro-`p`
group `⟨x₁, …, x_{2g} ∣ (x₁, x₂) ⋯ (x_{2g-1}, x_{2g})⟩` (a pro-`p` completion of a presented
group is presented by the same generators and relators, `nonempty_continuousMulEquiv_geomProP`).
* For `g ≥ 2` (`finite_continuousCohomology_geomKernel_of_continuousMulEquiv`), `Δ` has trivial
  centre (`center_geomProP_eq_bot`), so `incl : Δ → incl(Δ)` is an isomorphism of topological
  groups (`inclRangeInv`). By Labute's criterion the one-relator group is a Demushkin group of
  rank `2g` (TauCeti's `isDemushkin_presentedProP_demushkinWordNeTwo`; J.-P. Serre, *Galois
  Cohomology*, Ch. I, §4.5), infinite, so `cd_p Δ = 2`
  (`IsDemushkin.cohomologicalDimensionAt_eq_two`) and `Hᵇ(Δ, 𝔽_p)` is finite for every `b`
  (`finite_cohomFp_of_isDemushkin`). Hence `Hᵇ(Δ, A)` is finite for finite `p`-primary `A`
  (`IsProP.finite_continuousCohomology_of_finite_cohomFp`), and it vanishes for `b > 0` when `A`
  has order prime to `p`, as `Δ` is pro-`p`. A finite `A` is an extension of a module of order
  prime to `p` by its `p`-primary part.
* For `g ≤ 1` (`finite_continuousCohomology_geomKernel_of_isMulCommutative`), `Γ_g` is trivial
  or `ℤ²`, so `Δ` is abelian (`isMulCommutative_geomProP`) and `incl(Δ)`, made of conjugations
  by elements of `Δ`, is trivial: `Hᵇ(incl(Δ), A)` vanishes for `b > 0`, and `H⁰ ⊆ A` is
  finite. -/
theorem finite_continuousCohomology_geomKernel (hF : IsCurveFunctionField K F)
    [T2Space (OuterPullback ρ)] (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction (geomKernel ρ) A] [ContinuousSMul (geomKernel ρ) A]
    [Finite A] (b : ℕ) :
    Finite (continuousCohomology b (ofDiscreteModule ℤ (geomKernel ρ) A)) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  rcases lt_or_ge (genus K F) 2 with hg | hg
  · have := isMulCommutative_geomProP hF (by omega) p
    exact finite_continuousCohomology_geomKernel_of_isMulCommutative ρ A b
  · obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
    exact finite_continuousCohomology_geomKernel_of_continuousMulEquiv ρ (by omega) e
      (center_geomProP_eq_bot hF hg p) A b

omit [CharZero F] [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- **`Π ⧸ incl(Δ)` has finite cohomology with finite coefficients**: the quotient is `G_k`
(`toQuotientGeomKernel`), whose cohomology with finite coefficients is finite
(`Standard.finite_continuousCohomology_padic`, Tate). -/
theorem finite_continuousCohomology_quotient_geomKernel [T2Space (OuterPullback ρ)]
    (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction (OuterPullback ρ ⧸ geomKernel ρ) B]
    [ContinuousSMul (OuterPullback ρ ⧸ geomKernel ρ) B] [Finite B] (a : ℕ) :
    Finite (continuousCohomology a (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) B)) := by
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  let X := ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) B
  let φ := toQuotientGeomKernel ρ
  let ψ : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* Field.absoluteGaloisGroup k :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ g, φ (ψ g) = g := fun g ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply g
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ B))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX a
  have hfin : Standard.IsFiniteDiscrete k
      (TopRep.res (φ : Field.absoluteGaloisGroup k →* (OuterPullback ρ ⧸ geomKernel ρ)) X) :=
    { finite := inferInstanceAs (Finite B)
      discrete := inferInstanceAs (DiscreteTopology B)
      continuous_action := by
        change Continuous fun x : Field.absoluteGaloisGroup k × B ↦ φ x.1 • x.2
        exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd) }
  have := Standard.finite_continuousCohomology_padic p k _ hfin a
  exact Finite.of_injective _ hinj

/-- **`incl(Δ)` has finite cohomology with finite coefficients** (draft §5, splitglobal.tex
l.126–129): in the setting of `finite_continuousCohomology_local`, `Hᵇ(incl(Δ), A)` is finite for
every finite discrete `incl(Δ)`-module `A` and every `b`. These are the coefficients of the
`E₂` terms of the Hochschild–Serre spectral sequence of `1 → incl(Δ) → Π → G_k → 1`.

Proof (the two cases are in `PartI/GeomKernelFinite.lean`): `Δ` is the pro-`p` completion of
the surface group `Γ_g`, `g = genus K F`
(`Standard.nonempty_continuousMulEquiv_completion_surfaceGroup`), hence the one-relator pro-`p`
group `⟨x₁, …, x_{2g} ∣ (x₁, x₂) ⋯ (x_{2g-1}, x_{2g})⟩` (a pro-`p` completion of a presented
group is presented by the same generators and relators, `nonempty_continuousMulEquiv_geomProP`).
* For `g ≥ 2` (`finite_continuousCohomology_geomKernel_of_continuousMulEquiv`), `Δ` has trivial
  centre (`center_geomProP_eq_bot`), so `incl : Δ → incl(Δ)` is an isomorphism of topological
  groups (`inclRangeInv`). By Labute's criterion the one-relator group is a Demushkin group of
  rank `2g` (TauCeti's `isDemushkin_presentedProP_demushkinWordNeTwo`; J.-P. Serre, *Galois
  Cohomology*, Ch. I, §4.5), infinite, so `cd_p Δ = 2`
  (`IsDemushkin.cohomologicalDimensionAt_eq_two`) and `Hᵇ(Δ, 𝔽_p)` is finite for every `b`
  (`finite_cohomFp_of_isDemushkin`). Hence `Hᵇ(Δ, A)` is finite for finite `p`-primary `A`
  (`IsProP.finite_continuousCohomology_of_finite_cohomFp`), and it vanishes for `b > 0` when `A`
  has order prime to `p`, as `Δ` is pro-`p`. A finite `A` is an extension of a module of order
  prime to `p` by its `p`-primary part.
* For `g ≤ 1` (`finite_continuousCohomology_geomKernel_of_isMulCommutative`), `Γ_g` is trivial
  or `ℤ²`, so `Δ` is abelian (`isMulCommutative_geomProP`) and `incl(Δ)`, made of conjugations
  by elements of `Δ`, is trivial: `Hᵇ(incl(Δ), A)` vanishes for `b > 0`, and `H⁰ ⊆ A` is
  finite. -/
theorem finite_continuousCohomology_geomKernel (hF : IsCurveFunctionField K F)
    [T2Space (OuterPullback ρ)] (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction (geomKernel ρ) A] [ContinuousSMul (geomKernel ρ) A]
    [Finite A] (b : ℕ) :
    Finite (continuousCohomology b (ofDiscreteModule ℤ (geomKernel ρ) A)) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  rcases lt_or_ge (genus K F) 2 with hg | hg
  · have := isMulCommutative_geomProP hF (by omega) p
    exact finite_continuousCohomology_geomKernel_of_isMulCommutative ρ A b
  · obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
    exact finite_continuousCohomology_geomKernel_of_continuousMulEquiv ρ (by omega) e
      (center_geomProP_eq_bot hF hg p) A b

omit [CharZero F] [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- **`Π ⧸ incl(Δ)` has finite cohomology with finite coefficients**: the quotient is `G_k`
(`toQuotientGeomKernel`), whose cohomology with finite coefficients is finite
(`Standard.finite_continuousCohomology_padic`, Tate). -/
theorem finite_continuousCohomology_quotient_geomKernel [T2Space (OuterPullback ρ)]
    (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction (OuterPullback ρ ⧸ geomKernel ρ) B]
    [ContinuousSMul (OuterPullback ρ ⧸ geomKernel ρ) B] [Finite B] (a : ℕ) :
    Finite (continuousCohomology a (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) B)) := by
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  let X := ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) B
  let φ := toQuotientGeomKernel ρ
  let ψ : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* Field.absoluteGaloisGroup k :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ g, φ (ψ g) = g := fun g ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply g
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ B))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX a
  have hfin : Standard.IsFiniteDiscrete k
      (TopRep.res (φ : Field.absoluteGaloisGroup k →* (OuterPullback ρ ⧸ geomKernel ρ)) X) :=
    { finite := inferInstanceAs (Finite B)
      discrete := inferInstanceAs (DiscreteTopology B)
      continuous_action := by
        change Continuous fun x : Field.absoluteGaloisGroup k × B ↦ φ x.1 • x.2
        exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd) }
  have := Standard.finite_continuousCohomology_padic p k _ hfin a
  exact Finite.of_injective _ hinj

/-- **Finite coefficients have finite cohomology** (draft §5, splitglobal.tex l.126–129: "All
the systems of finite coefficients in the computations have finite cohomology at each level,
hence zero derived inverse-limit term"), for the local group. In the setting of
`exists_levelEdgeMod_eq_local`, `Hⁿ(Π, M)` is finite for every finite discrete `Π`-module `M` and
every `n`.

Proof sketch: `Π` is an extension of `Π ⧸ incl(Δ) ≅ G_k` (`toQuotientGeomKernel`) by the image
`incl(Δ)` of `Δ`, and the Hochschild–Serre spectral sequence
`H^a(G_k, H^b(incl(Δ), M)) ⇒ H^{a+b}(Π, M)` (G. Hochschild and J.-P. Serre, *Cohomology of group
extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134; J. Neukirch, A. Schmidt and
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008, Thm. 2.4.1) reduces
finiteness to its `E₂` terms. `H^b(incl(Δ), M)` is finite for every `b`: `incl(Δ)` is a quotient of
`Δ`, the pro-`p` completion of a surface group
(`Standard.nonempty_continuousMulEquiv_completion_surfaceGroup`), whose cohomology with finite
`p`-primary coefficients is finite and vanishes above degree two (a Demushkin group, NSW Ch. III,
§9, or the trivial or abelian group in genus `0` or `1`) and whose cohomology with coefficients of
order prime to `p` vanishes in positive degrees. `H^a(G_k, -)` of a finite module is finite
(`Standard.finite_continuousCohomology_padic`). -/
theorem finite_continuousCohomology_local (hF : IsCurveFunctionField K F)
    (M : TopRep.{0} ℤ (OuterPullback ρ)) (hM : Standard.IsFiniteDiscreteRep M) (n : ℕ) :
    Finite (continuousCohomology n M) := by
  have := LevelEdgeLim.t2Space_outerPullback ρ
  let : DistribMulAction (OuterPullback ρ) M.V := TopRep.distribMulAction M
  have : Finite M.V := hM.finite
  have : DiscreteTopology M.V := hM.discrete
  have : ContinuousSMul (OuterPullback ρ) M.V := ⟨hM.continuous_action⟩
  have h := Standard.finite_continuousCohomology_of_normal (geomKernel ρ)
    (LevelEdgeLim.isClosed_geomKernel ρ)
    (fun A _ _ _ _ _ _ b ↦ finite_continuousCohomology_geomKernel p hF A b)
    (fun B _ _ _ _ _ _ a ↦ finite_continuousCohomology_quotient_geomKernel p B a) M.V n
  exact Finite.of_equiv _
    (ContCohomology.ofDiscreteModuleRestrictScalarsIntIso M n).toContinuousLinearEquiv.toEquiv

omit [CharZero F] [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- **`cd_p(Π ⧸ incl(Δ)) ≤ 2`**: the quotient is `G_k` (`toQuotientGeomKernel`), whose
cohomology with finite coefficients vanishes above degree two
(`Standard.subsingleton_continuousCohomology_padic`). -/
theorem cohomologicalDimensionLE_quotient_geomKernel [T2Space (OuterPullback ρ)] :
    CohomologicalDimensionLE.{0} p (OuterPullback ρ ⧸ geomKernel ρ) 2 := by
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  rw [cohomologicalDimensionLE_iff_forall_finite_subsingleton_succ (Fact.out : p.Prime).ne_zero]
  intro M _ _ _ _ _ _ _
  let X := ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) M
  let φ := toQuotientGeomKernel ρ
  let ψ : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* Field.absoluteGaloisGroup k :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ g, φ (ψ g) = g := fun g ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply g
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ M))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX 3
  have hfin : Standard.IsFiniteDiscrete k
      (TopRep.res (φ : Field.absoluteGaloisGroup k →* (OuterPullback ρ ⧸ geomKernel ρ)) X) :=
    { finite := inferInstanceAs (Finite M)
      discrete := inferInstanceAs (DiscreteTopology M)
      continuous_action := by
        change Continuous fun x : Field.absoluteGaloisGroup k × M ↦ φ x.1 • x.2
        exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd) }
  have := Standard.subsingleton_continuousCohomology_padic p k _ hfin (n := 3) le_rfl
  exact hinj.subsingleton

include hρ hχ in
/-- **`H⁴(Π, ℤ_p(χ²))` embeds into the inverse limit of the `H⁴(Π, ℤ/p^m(χ²))`** (draft §5,
splitglobal.tex l.126–129): a class whose reductions modulo every `p^m` vanish is zero. The
kernel is `lim¹ H³(Π, ℤ/p^m(χ²))` (`Standard.eq_zero_of_map_eq_zero_of_isInverseLimit`), which
vanishes since these groups are finite (`finite_continuousCohomology_local`). -/
theorem eq_zero_of_map_intTwistReduce_eq_zero (hF : IsCurveFunctionField K F)
    (z : continuousCohomology (2 + 2) (intTwistRep ρ p χ 2))
    (hz : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id _) (intTwistReduce p s χ m)
      (2 + 2) ((ContCohomology.restrictScalarsIntEquiv (intTwistRep ρ p χ 2) (2 + 2)).symm z) =
        0) :
    z = 0 := by
  have hχ2 : Continuous ⇑(χ ^ 2) := (continuous_pow 2).comp hχ
  have hTop : IsOpen ((⊤ : Subgroup (Gamma ρ)) : Set (Gamma ρ)) := by
    rw [Subgroup.coe_top]
    exact isOpen_univ
  have hY := fun m ↦ LevelEdgeLim.isFiniteDiscreteRep_levelModRep p s (χ ^ 2) ⊤ hρ hχ2 hTop m
  have h := Standard.eq_zero_of_map_eq_zero_of_isInverseLimit
    (TopRep.restrictScalarsInt.obj (intTwistRep ρ p χ 2))
    (fun m ↦ levelModRep p s (χ ^ 2) ⊤ m) hY (fun m ↦ intTwistReduce p s χ m)
    (fun m ↦ levelModCast p s (χ ^ 2) ⊤ (Nat.le_succ m))
    (fun m ↦ LevelEdgeLim.levelModCast_surjective p s (χ ^ 2) ⊤ (Nat.le_succ m))
    (fun m ↦ intTwistReduce_comp_levelModCast p s χ m) (isEmbedding_intTwistReduce p s χ)
    (exists_intTwistReduce_eq p s χ) 3
    (fun m ↦ finite_continuousCohomology_local p hF _ (hY m) 3)
    ((ContCohomology.restrictScalarsIntEquiv (intTwistRep ρ p χ 2) (2 + 2)).symm z) hz
  simpa using h

include hρ hχ hH in
/-- **Filtration three vanishes** (draft §5, splitglobal.tex l.541–543: "Both degree-two classes
have zero geometric degree, so their cup product in degree four uses only the middle edges.
Indeed they are in arithmetic filtration one, and filtration three vanishes."). In the setting
of `exists_levelEdgeMod_eq_local`, let `X, Y ∈ H²(Π, ℤ_p[Γ/H](1))` have geometric degree zero,
and let all the edge classes of `Y` vanish. Then the cup product of `X` and `Y` for the dot
product `ℤ_p[Γ/H](1) × ℤ_p[Γ/H](1) → ℤ_p(χ²)` vanishes in `H⁴(Π, ℤ_p(χ²))`. So the cup
product of two classes of geometric degree zero depends only on the edge system of each.

Proof: reduce modulo `p^m` (`map_intTwistReduce_cup`). The reduction of `X` restricts to zero on
`incl(Δ)`, and that of `Y` is inflated from `H²(Π ⧸ incl(Δ), M^{incl(Δ)})`, since its edge class
vanishes (`edge_eq_zero_iff`). Their cup product vanishes because `cd_p G_k = 2`
(`Standard.cup_inflation_eq_zero_of_restriction_eq_zero`,
`cohomologicalDimensionLE_quotient_geomKernel`). So the cup product reduces to zero modulo every
`p^m`, and it is zero (`eq_zero_of_map_intTwistReduce_eq_zero`). -/
theorem intDotPairing_cup_eq_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (X Y : continuousCohomology 2 (twistPermRep p s χ H))
    (hX : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X = 0)
    (hY : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 Y = 0)
    (hY0 : ∀ m, levelEdgeMod p s χ H hρ hχ hH m Y = 0) :
    (intDotPairing p s χ H).cup 2 2 X Y = 0 := by
  have := LevelEdgeLim.t2Space_outerPullback ρ
  have hN := LevelEdgeLim.isClosed_geomKernel ρ
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hc := center_geomProP_eq_bot hF hg p
  refine eq_zero_of_map_intTwistReduce_eq_zero p s χ hρ hχ hF _ fun m ↦ ?_
  rw [map_intTwistReduce_cup]
  obtain ⟨w, hw⟩ := (edge_eq_zero_iff (C := levelEdgeCoeffs p s χ H m hρ hχ hH) hN
    (reduceH_mem_restrictionKernel p s χ H hc m Y hY)).1 (hY0 m)
  rw [← hw]
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have hχ2 : Continuous ⇑(χ ^ 2) := (continuous_pow 2).comp hχ
  have hTop : IsOpen ((⊤ : Subgroup (Gamma ρ)) : Set (Gamma ρ)) := by
    rw [Subgroup.coe_top]
    exact isOpen_univ
  have := LevelMod.continuousSMul p s (χ ^ 2) ⊤ m hρ hχ2 hTop
  have hp : IsPPrimaryTorsion p (LevelMod p s (χ ^ 2) ⊤ m) :=
    isPPrimaryTorsion_iff.mpr fun φ ↦ ⟨m, funext fun t ↦ by
      change (p ^ m) • LevelMod.toFun p s (χ ^ 2) ⊤ m φ t = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  exact Standard.cup_inflation_eq_zero_of_restriction_eq_zero (geomKernel ρ) hN p
    (cohomologicalDimensionLE_quotient_geomKernel p) hp (levelDotPairing p s χ H m) _
    (reduceH_mem_restrictionKernel p s χ H hc m X hX) w

end LocalSteps

section EdgeSub

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))

private theorem levelEdgeMod_add' [T2Space (OuterPullback ρ)] (hc : Subgroup.center D = ⊥)
    (m : ℕ) {z z' : continuousCohomology 2 (twistPermRep p s χ H)}
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0)
    (hz' : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z' = 0) :
    levelEdgeMod p s χ H hρ hχ hH m (z + z') =
      levelEdgeMod p s χ H hρ hχ hH m z + levelEdgeMod p s χ H hρ hχ hH m z' := by
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
    have := compactSpace_geomKernel ρ
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have hadd : reduceH p s χ H m 2 (z + z') = reduceH p s χ H m 2 z + reduceH p s χ H m 2 z' := by
    unfold reduceH
    rw [map_add, map_add]
  unfold levelEdgeMod
  rw [hadd]
  exact edge_add hN (reduceH_mem_restrictionKernel p s χ H hc m z hz)
    (reduceH_mem_restrictionKernel p s χ H hc m z' hz')

/-- The edge classes of a difference of classes of geometric degree zero. -/
theorem levelEdgeMod_sub [T2Space (OuterPullback ρ)] (hc : Subgroup.center D = ⊥)
    (m : ℕ) {z z' : continuousCohomology 2 (twistPermRep p s χ H)}
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0)
    (hz' : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z' = 0) :
    levelEdgeMod p s χ H hρ hχ hH m (z - z') =
      levelEdgeMod p s χ H hρ hχ hH m z - levelEdgeMod p s χ H hρ hχ hH m z' := by
  have h := levelEdgeMod_add' p s χ H hρ hχ hH hc m (z := z - z') (z' := z')
    (by rw [map_sub, hz, hz', sub_zero]) hz'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

end EdgeSub


section SplitFactorSteps

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]
  {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  {ρ : Field.absoluteGaloisGroup k →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hH : IsOpen (H : Set (Gamma ρ)))

/-- **The local pairing depends only on the edge system** (draft §5, splitglobal.tex l.534–543):
for `X` of geometric degree zero, the cup product `X ⌣ Y` for `ℤ_p[Γ/H](1)` depends only on the
edge system of `Y` of geometric degree zero, because filtration three vanishes
(`intDotPairing_cup_eq_zero`). -/
theorem intDotPairing_cup_eq_of_levelEdgeMod_eq (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (X Y Y' : continuousCohomology 2 (twistPermRep p s χ H))
    (hX : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X = 0)
    (hY : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 Y = 0)
    (hY' : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 Y' = 0)
    (hYY' : ∀ m, levelEdgeMod p s χ H hρ hχ hH m Y = levelEdgeMod p s χ H hρ hχ hH m Y') :
    (intDotPairing p s χ H).cup 2 2 X Y = (intDotPairing p s χ H).cup 2 2 X Y' := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hc : Subgroup.center (GeomProP K F p) = ⊥ := center_geomProP_eq_bot hF hg p
  have h := intDotPairing_cup_eq_zero p s χ H hρ hχ hH hF hg X (Y - Y') hX
    (by rw [map_sub, hY, hY', sub_zero]) fun m ↦ by
      rw [levelEdgeMod_sub p s χ H hρ hχ hH hc m hY hY', hYY' m, sub_self]
  rwa [map_sub, sub_eq_zero] at h

/-- **The pairing kills `N_W`** (draft §5, splitglobal.tex l.554–556): if `X` has geometric
degree zero and `N_W X = 0`, then `X ⌣ Y' = 0` for every `Y'` of geometric degree zero whose
edge system is `N_W` of the edge system of a class `Y` of geometric degree zero, because `N_W`
is self-adjoint. -/
theorem intDotPairing_cup_eq_zero_of_pushPull (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H')]
    (X Y Y' : continuousCohomology 2 (twistPermRep p s χ H))
    (hX : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X = 0)
    (hXN : coeffMap (twistPermPush p s χ h ≫ twistPermPull p s χ h) 2 X = 0)
    (hY : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 Y = 0)
    (hY' : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 Y' = 0)
    (hYY' : ∀ m, levelEdgeMod p s χ H hρ hχ hH m Y' =
      levelEdgePushPull p s χ m h hρ hχ hH (levelEdgeMod p s χ H hρ hχ hH m Y)) :
    (intDotPairing p s χ H).cup 2 2 X Y' = 0 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hc : Subgroup.center (GeomProP K F p) = ⊥ := center_geomProP_eq_bot hF hg p
  have hNY := map_map_id_eq_zero (OuterPullback.inclHom ρ)
    (twistPermPush p s χ h ≫ twistPermPull p s χ h) 2 Y hY
  rw [intDotPairing_cup_eq_of_levelEdgeMod_eq p s χ H hρ hχ hH hF hg X Y' _ hX hY' hNY fun m ↦
    (hYY' m).trans (levelEdgeMod_pushPull p s χ h m hρ hχ hH hc Y hY).symm]
  erw [← intDotPairing_cup_pushPull, hXN]
  rw [map_zero, LinearMap.zero_apply]

/-- **The pairing with the edge systems, as a map to the double dual** (draft §5,
splitglobal.tex l.534–540): given classes `X φ` of geometric degree zero, linear in a linear form
`φ` on `R`, and lifts `Yl y` of geometric degree zero of the compatible systems `y`, the
functional `y ↦ (φ ↦ tr(X φ ⌣ Yl y))` is additive, since the pairing depends only on the edge
system (`intDotPairing_cup_eq_of_levelEdgeMod_eq`). -/
theorem exists_edgePairing (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (R : Type) [AddCommGroup R] [Module ℤ_[p] R]
    (tr : continuousCohomology (2 + 2) (intTwistRep ρ p χ 2) →ₗ[ℤ_[p]] ℤ_[p])
    (X : Module.Dual ℤ_[p] R →ₗ[ℤ_[p]] continuousCohomology 2 (twistPermRep p s χ H))
    (hX : ∀ φ, ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 (X φ) = 0)
    (Yl : levelEdgeSystem p s χ H hρ hχ hH → continuousCohomology 2 (twistPermRep p s χ H))
    (hYl : ∀ y, ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 (Yl y) = 0)
    (hYle : ∀ y m, levelEdgeMod p s χ H hρ hχ hH m (Yl y) =
      (y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m) m) :
    ∃ Λ : levelEdgeSystem p s χ H hρ hχ hH →+ Module.Dual ℤ_[p] (Module.Dual ℤ_[p] R),
      ∀ y φ, Λ y φ = tr ((intDotPairing p s χ H).cup 2 2 (X φ) (Yl y)) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hc : Subgroup.center (GeomProP K F p) = ⊥ := center_geomProP_eq_bot hF hg p
  refine ⟨AddMonoidHom.mk' (fun y ↦ tr ∘ₗ ((intDotPairing p s χ H).cup 2 2).flip (Yl y) ∘ₗ X)
    fun y y' ↦ ?_, fun _ _ ↦ rfl⟩
  have hadd : ∀ m, levelEdgeMod p s χ H hρ hχ hH m (Yl (y + y')) =
      levelEdgeMod p s χ H hρ hχ hH m (Yl y + Yl y') := fun m ↦
    (hYle (y + y') m).trans ((congrArg₂ (· + ·) (hYle y m).symm (hYle y' m).symm).trans
      (levelEdgeMod_add' p s χ H hρ hχ hH hc m (hYl y) (hYl y')).symm)
  refine LinearMap.ext fun φ ↦ ?_
  have h := intDotPairing_cup_eq_of_levelEdgeMod_eq p s χ H hρ hχ hH hF hg (X φ) (Yl (y + y'))
    (Yl y + Yl y') (hX φ) (hYl _) (by rw [map_add, hYl, hYl, add_zero]) hadd
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.add_apply]
  rw [h, map_add, map_add]

end SplitFactorSteps

/-- A linear form on `R^ι` is `f ↦ Σ_t ℓ(δ_t) f(t)`. -/
private theorem sum_apply_single_mul {R ι : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    (ℓ : (ι → R) →ₗ[R] R) (f : ι → R) : ∑ t, ℓ (Pi.single t 1) * f t = ℓ f := by
  conv_rhs => rw [← Finset.univ_sum_single f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have e : (Pi.single t (f t) : ι → R) = f t • Pi.single t 1 := by
    funext x
    by_cases h : x = t
    · subst h
      simp
    · simp [h]
  rw [e, map_smul, smul_eq_mul, mul_comm]

section SplitFactorCoeff

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  {ιv : Field.absoluteGaloisGroup k →* G} (hιc : Continuous ιv)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ιv)), Finite (Gamma (ρ.comp ιv) ⧸ U.toSubgroup)]
  [CompactSpace (OuterPullback (ρ.comp ιv))] [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
  {L : Subgroup (TopologicalAbelianization (GeomProP K F p))}
  (hL : IsImageStable (ρ.comp ιv) L) (b n : ℕ)
  [Finite (Gamma (ρ.comp ιv) ⧸ gammaLevel (ρ.comp ιv) (p ^ n))]
  [Finite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)]

/-- **The first property of `λ`, for one linear form** (draft §5, splitglobal.tex l.544–553):
let `X` be the specialization of `d` at `u`, of geometric degree zero, and `Y` a class of
geometric degree zero with the edge system of `π_{n,*}` of the restriction of the specialization
of `c` at `z` (augmentation zero). For a pairing measure `μ` of `(d, c)`, the trace of `X ⌣ Y`
is `(u, π_{n,*}(μ z))`. -/
theorem tr_cup_eq_of_levelEdgeMod_eq_spec (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hH : IsOpen (localLevel (ρ.comp ιv) p hL b n : Set (Gamma (ρ.comp ιv))))
    (tr : continuousCohomology (2 + 2) (intTwistRep (ρ.comp ιv) p (χ.comp ιv) 2) →ₗ[ℤ_[p]] ℤ_[p])
    (d : metroCohomology p (s.comap ιv hιc) (χ.comp ιv)) (c : metroCohomology p s χ)
    (μ : Lam ρ p) (hμ : IsPairingMeasure ιv hιc p s χ tr d c μ)
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) (hz : ∑ᶠ y, z y = 0)
    (U₀ : OpenNormalSubgroup (Gamma (ρ.comp ιv)))
    (hU₀ : U₀.toSubgroup ≤ localLevel (ρ.comp ιv) p hL b n)
    (u : Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n → ℤ_[p])
    (hX : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (specH p (s.comap ιv hιc) (χ.comp ιv) U₀ hU₀ u) 2 d) = 0)
    (Y : continuousCohomology 2 (twistPermRep p (s.comap ιv hιc) (χ.comp ιv)
      (localLevel (ρ.comp ιv) p hL b n)))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 Y = 0)
    (hYe : ∀ m, levelEdgeMod p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
        (hρ.comp hιc) (hχ.comp hιc) hH m Y =
      levelEdgeMod p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
        (hρ.comp hιc) (hχ.comp hιc) hH m
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιc) (localPush hιc s χ hL b n) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU z) 2 c))) :
    letI := Fintype.ofFinite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)
    tr ((intDotPairing p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)).cup 2 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p (s.comap ιv hιc) (χ.comp ιv) U₀ hU₀ u) 2 d) Y) =
      ∑ t, u t * (localPush hιc s χ hL b n).hom.toContinuousLinearMap (lamAct p U hU μ z) t := by
  have : Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n)) :=
    Finite.of_surjective (Subgroup.quotientMapOfLE hU) fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H g => exact ⟨g, rfl⟩
  have hYgeo := map_incl_map_comapHom_eq_zero hιc (localPush hιc s χ hL b n) 2 _
    (resGeom_spec_eq_zero_geomProP p s χ hF (le_trans (by norm_num) hg) hρ (p ^ n) U hU z hz c)
  rw [intDotPairing_cup_eq_of_levelEdgeMod_eq p (s.comap ιv hιc) (χ.comp ιv) _ (hρ.comp hιc)
    (hχ.comp hιc) hH hF hg _ Y _ hX hY hYgeo hYe]
  exact tr_cup_spec_localPush hιc s χ hL b n U hU u z tr d c μ hμ U₀ hU₀

end SplitFactorCoeff

section SplitFactor

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (π : GK K F →* G)
  {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

omit [NumberField K] [IsTopologicalGroup G] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra K k] in
open scoped Classical in
/-- **The specializations of `d` at the vectors of the linear forms on `R`** (draft §5,
splitglobal.tex l.526–533): for a linear form `φ` on `R`, the vector `u_φ = (φ(τ δ_t))_t` is
killed by `N_W` (self-adjointness of `N_W`, since `τ N_W = 0`), so the specialization of `d` at
`u_φ` has geometric degree zero (`resGeom_specH_eq_zero`) and is killed by `N_W`; it is linear
in `φ`. -/
theorem exists_splitSpec (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ)
    (ιv : Field.absoluteGaloisGroup k →* G)
    (hιc : Continuous ιv)
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ιv)), Finite (Gamma (ρ.comp ιv) ⧸ U.toSubgroup)]
    [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
    {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hL : IsImageStable (ρ.comp ιv) L) (hW : IsImageStable (ρ.comp ιv) W)
    {b n : ℕ}
    [Finite (Gamma (ρ.comp ιv) ⧸ gammaLevel (ρ.comp ιv) (p ^ n))]
    [Finite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)]
    [Finite (Gamma (ρ.comp ιv) ⧸
      gammaSubgroup (ρ.comp ιv) (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
    (hH : IsOpen (localLevel (ρ.comp ιv) p hL b n : Set (Gamma (ρ.comp ιv))))
    (R : Type) [AddCommGroup R] [Module ℤ_[p] R] [Module.Free ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (τ : (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n → ℤ_[p]) →ₗ[ℤ_[p]] R)
    (hτ : ∀ y, τ ((gammaPull p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap
      ((gammaPush p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap y)) = 0)
    (d : metroCohomology p (s.comap ιv hιc) (χ.comp ιv))
    (U₀ : OpenNormalSubgroup (Gamma (ρ.comp ιv)))
    (hU₀ : U₀.toSubgroup ≤ localLevel (ρ.comp ιv) p hL b n) :
    ∃ X : Module.Dual ℤ_[p] R →ₗ[ℤ_[p]]
        continuousCohomology 2
          (twistPermRep p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)),
      (∀ φ, X φ = ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (specH p (s.comap ιv hιc) (χ.comp ιv) U₀ hU₀ fun t ↦ φ (τ (Pi.single t 1))) 2 d) ∧
      (∀ φ, ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 (X φ) = 0) ∧
      ∀ φ, coeffMap (twistPermPush p (s.comap ιv hιc) (χ.comp ιv)
          (gammaSubgroup_mono (isImageStable_bnSubgroup (p := p) hL b n)
            (isImageStable_bnwSubgroup hL hW b n) (bnSubgroup_le_bnwSubgroup (p := p) L W b n)) ≫
        twistPermPull p (s.comap ιv hιc) (χ.comp ιv)
          (gammaSubgroup_mono (isImageStable_bnSubgroup (p := p) hL b n)
            (isImageStable_bnwSubgroup hL hW b n) (bnSubgroup_le_bnwSubgroup (p := p) L W b n)))
        2 (X φ) = 0 := by
  classical
  let := Fintype.ofFinite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)
  have hHA : localLevel (ρ.comp ιv) p hL b n ≤ gammaSubgroup (ρ.comp ιv) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n) :=
    gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n) (bnSubgroup_le_bnwSubgroup L W b n)
  -- `p^b L + p^n T` is open, since its stabiliser is
  have hMo : IsOpen (bnSubgroup p L b n : Set (TopologicalAbelianization (GeomProP K F p))) :=
    hH.preimage SemidirectTop.continuous_inl
  -- the vector of a linear form on `R`, through `τ`
  let uφ : Module.Dual ℤ_[p] R →ₗ[ℤ_[p]]
      (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n → ℤ_[p]) :=
    { toFun := fun φ t ↦ φ (τ (Pi.single t 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hNu : ∀ φ : Module.Dual ℤ_[p] R,
      (gammaPull p hHA).hom.toContinuousLinearMap
        ((gammaPush p hHA).hom.toContinuousLinearMap (uφ φ)) = 0 := fun φ ↦
    pushPull_dual_eq_zero p hHA (φ.comp τ) fun y ↦ by
      rw [LinearMap.comp_apply, hτ, map_zero]
  -- the specialization of `d` at the vector of `φ`, as a linear map in `φ`
  let X : Module.Dual ℤ_[p] R →ₗ[ℤ_[p]]
      continuousCohomology 2 (twistPermRep p (s.comap ιv hιc) (χ.comp ιv)
        (localLevel (ρ.comp ιv) p hL b n)) :=
    { toFun := fun φ ↦ ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (specH p (s.comap ιv hιc) (χ.comp ιv) U₀ hU₀ (uφ φ)) 2 d
      map_add' := fun φ φ' ↦ by
        rw [map_add]
        exact map_specH_add p _ _ U₀ hU₀ _ _ d
      map_smul' := fun a φ ↦ by
        rw [map_smul]
        exact map_specH_smul p _ _ U₀ hU₀ a _ d }
  have hXgeo : ∀ φ, ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2
      (X φ) = 0 := fun φ ↦
    resGeom_specH_eq_zero p (s.comap ιv hιc) (χ.comp ιv) hF (le_trans (by norm_num) hg)
      (hρ.comp hιc) (isImageStable_bnSubgroup (p := p) hL b n)
      (isImageStable_bnwSubgroup (p := p) hL hW b n) (bnSubgroup_le_bnwSubgroup (p := p) L W b n)
      hMo U₀ hU₀ (uφ φ) (hNu φ) d
  have hXN : ∀ φ, coeffMap (twistPermPush p (s.comap ιv hιc) (χ.comp ιv) hHA ≫
      twistPermPull p (s.comap ιv hιc) (χ.comp ιv) hHA) 2 (X φ) = 0 := fun φ ↦ by
    have hX : X φ = ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (specH p (s.comap ιv hιc) (χ.comp ιv) U₀ hU₀ (uφ φ)) 2 d := rfl
    have h0 : specH p (s.comap ιv hιc) (χ.comp ιv) U₀ hU₀ 0 = 0 := by
      apply TopRep.hom_ext
      apply ContIntertwiningMap.ext
      refine ContinuousLinearMap.ext fun l ↦ ?_
      exact map_zero (lamAct p U₀ hU₀ l)
    rw [hX, coeffMap_map_id]
    erw [specH_comp_pushPull p (s.comap ιv hιc) (χ.comp ιv) hHA U₀ hU₀ (uφ φ)]
    rw [hNu φ, h0]
    erw [ContinuousCohomology.map_zero_coeff]
    rfl
  exact ⟨X, fun _ ↦ rfl, hXgeo, hXN⟩

omit [NumberField K] [Algebra K k] in
open scoped Classical in
/-- **Lemma 5.4 from an open normal subgroup and integral lifts**: the assembly of the proof of
`splitfactor` (draft §5, splitglobal.tex l.525–556), given an open normal `U₀ ≤ Γ_v` inside the
local level, to specialize `d`, and a lift `Yl y` of geometric degree zero of every compatible
system `y` (`exists_levelEdgeMod_eq_local`). -/
theorem splitfactor_of_lift (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (ιv : Field.absoluteGaloisGroup k →* G)
    (hιc : Continuous ιv)
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ιv)), Finite (Gamma (ρ.comp ιv) ⧸ U.toSubgroup)]
    [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
    {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hL : IsImageStable (ρ.comp ιv) L) (hW : IsImageStable (ρ.comp ιv) W)
    {b n : ℕ}
    [Finite (Gamma (ρ.comp ιv) ⧸ gammaLevel (ρ.comp ιv) (p ^ n))]
    [Finite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)]
    [Finite (Gamma (ρ.comp ιv) ⧸
      gammaSubgroup (ρ.comp ιv) (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
    (hH : IsOpen (localLevel (ρ.comp ιv) p hL b n : Set (Gamma (ρ.comp ιv))))
    (R : Type) [AddCommGroup R] [Module ℤ_[p] R] [Module.Free ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (τ : (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n → ℤ_[p]) →ₗ[ℤ_[p]] R)
    (hτ : ∀ y, τ ((gammaPull p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap
      ((gammaPush p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap y)) = 0)
    (d : metroCohomology p (s.comap ιv hιc) (χ.comp ιv))
    (tr : continuousCohomology (2 + 2) (intTwistRep (ρ.comp ιv) p (χ.comp ιv) 2) →ₗ[ℤ_[p]] ℤ_[p])
    (U₀ : OpenNormalSubgroup (Gamma (ρ.comp ιv)))
    (hU₀ : U₀.toSubgroup ≤ localLevel (ρ.comp ιv) p hL b n)
    (Yl : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
      (hρ.comp hιc) (hχ.comp hιc) hH → continuousCohomology 2
        (twistPermRep p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)))
    (hYlgeo : ∀ y, ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 (Yl y) = 0)
    (hYledge : ∀ y m, levelEdgeMod p (s.comap ιv hιc) (χ.comp ιv)
      (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m (Yl y) =
        (y : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
          (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m) :
    ∃ lam : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
        (hρ.comp hιc) (hχ.comp hιc) hH →+ R,
      (∀ (c : metroCohomology p s χ) (μ : Lam ρ p), IsPairingMeasure ιv hιc p s χ tr d c μ →
        ∀ (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
          (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]), ∑ᶠ y, z y = 0 →
        ∀ y : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
            (hρ.comp hιc) (hχ.comp hιc) hH,
          (∀ m, (y : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
              (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m =
            levelEdgeMod p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
              (hρ.comp hιc) (hχ.comp hιc) hH m
              (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιc)
                (localPush hιc s χ hL b n) 2
                (ContinuousCohomology.map (ContinuousMonoidHom.id _)
                  (spec p s χ (p ^ n) U hU z) 2 c))) →
          lam y = τ ((localPush hιc s χ hL b n).hom.toContinuousLinearMap (lamAct p U hU μ z))) ∧
      ∀ y y' : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
          (hρ.comp hιc) (hχ.comp hιc) hH,
        (∀ m, (y' : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
            (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m =
          levelEdgePushPull p (s.comap ιv hιc) (χ.comp ιv) m
            (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
              (bnSubgroup_le_bnwSubgroup L W b n)) (hρ.comp hιc) (hχ.comp hιc) hH
            ((y : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
              (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m)) →
        lam y' = 0 := by

  classical
  have hHA : localLevel (ρ.comp ιv) p hL b n ≤ gammaSubgroup (ρ.comp ιv) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n) :=
    gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n) (bnSubgroup_le_bnwSubgroup L W b n)
  let := Fintype.ofFinite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)
  -- (elaborating this term inside `obtain` is slow)
  have hS₀ := exists_splitSpec (b := b) (n := n) p s χ hF hg hρ ιv hιc hL hW hH R τ hτ d U₀ hU₀
  obtain ⟨X, hS⟩ := hS₀
  have hX := hS.1
  have hXgeo := hS.2.1
  have hXN := hS.2.2
  -- the functional of a compatible system, as an element of the double dual of `R`
  have hΛ₀ := exists_edgePairing p (s.comap ιv hιc) (χ.comp ιv)
    (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH hF hg R tr X hXgeo Yl hYlgeo
    hYledge
  obtain ⟨Λ, hΛ⟩ := hΛ₀
  refine ⟨(Module.evalEquiv ℤ_[p] R).symm.toLinearMap.toAddMonoidHom.comp Λ, ?_, ?_⟩
  · intro c μ hμ U hU z hz y hy
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℤ_[p]]
    intro φ
    have hXφ : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (specH p (s.comap ιv hιc) (χ.comp ιv) U₀ hU₀ fun t ↦ φ (τ (Pi.single t 1))) 2 d) = 0 := by
      rw [← hX]
      exact hXgeo φ
    have h := tr_cup_eq_of_levelEdgeMod_eq_spec p s χ hιc hL b n hF hg hρ hχ hH tr d c μ hμ U hU z
      hz U₀ hU₀ (fun t ↦ φ (τ (Pi.single t 1))) hXφ (Yl y) (hYlgeo y) fun m ↦
        (hYledge y m).trans (hy m)
    rw [map_sub, sub_eq_zero]
    change φ ((Module.evalEquiv ℤ_[p] R).symm (Λ y)) = _
    rw [Module.apply_evalEquiv_symm_apply, hΛ, hX, h]
    exact sum_apply_single_mul (φ ∘ₗ τ) _
  · intro y y' hy'
    rw [← Module.forall_dual_apply_eq_zero_iff ℤ_[p]]
    intro φ
    change φ ((Module.evalEquiv ℤ_[p] R).symm (Λ y')) = 0
    have h := intDotPairing_cup_eq_zero_of_pushPull p (s.comap ιv hιc) (χ.comp ιv)
      (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH hF hg hHA (X φ) (Yl y)
      (Yl y') (hXgeo φ) (hXN φ) (hYlgeo y) (hYlgeo y') fun m ↦
        (hYledge y' m).trans ((hy' m).trans (congrArg _ (hYledge y m).symm))
    rw [Module.apply_evalEquiv_symm_apply, hΛ, h, map_zero]

/-- **Lemma 5.4** (draft §5, `lem:splitfactor`, splitglobal.tex l.516–557). Let `F/K` be the
function field of a curve of genus `≥ 2` over a number field, `ρ : G → Out(Δ)` an outer action on
`Δ = GeomProP K F p` through which the outer action of `π₁(X)` descends along `π : G_K → G`, with
`χ ∘ π` the cyclotomic character, and `s` a splitting of `Π`. Let `k` be a finite extension of
`ℚ_p` over `K` with an embedding `ι : K̄ → k̄`, and `ιv = π ∘ decompHom ι : G_k → G`; then
`Π_v = OuterPullback (ρ ∘ ιv)` with the restricted splitting `s_v`, and `Γ_v = Gamma (ρ ∘ ιv)`.
Let `W ≤ L ≤ T` be stable under `Γ_v`, `1 ≤ b ≤ n`, and `T_{b,n} = Γ_v/localLevel`. Let
`N_W` be the sum of the translations by `p^{b-1}W` on `ℤ_p[T_{b,n}]` (the pushforward to
`T/(p^{b-1}W + p^bL + p^nT)` followed by the pullback), and `τ : ℤ_p[T_{b,n}] → R` a linear map
to a finite free `ℤ_p`-module with `τ N_W = 0`. Let `d ∈ H²(Π_v, Λ_v(1))` and
`tr : H⁴(Π_v, ℤ_p(2)) → ℤ_p` linear. Then there is an additive map `λ` from the compatible systems
of edge classes `lim_m H¹(Π_v/Δ, H¹(Δ, ℤ/p^m[T_{b,n}](1)))` to `R` such that
* for every `c ∈ H²(Π, Λ(1))` with measure `μ` (`IsPairingMeasure tr d c μ`) and every
  `z ∈ ℤ_p[T_n]` of augmentation `0`, `λ` maps the edge system of the specialization of `c` at `z`,
  restricted to `Π_v` and pushed to `T_{b,n}` by `π_{n,*}`, to `τ(π_{n,*}(μ z))`;
* `λ ∘ N_W = 0`.

This is the draft's statement through `eq:metrogeo` for `Z_n`, which identifies the domain with
`H¹(k, T_pJ'_n)` (l.174–176). For `x ∈ M_n` and `z = R_ℋ x` the class is `π_{n,*} loc_v c_{n,x}`
and `μ z = ρ_n(μ') x` (`eq:diffprod`), so the first property is
`λ_n(π_{n,*} loc_v c_{n,x}) = τ_n π_{n,*} ρ_n(μ') x = p^{h₀} L_n(x)`. Since
`i_n a_n = p^f E = p^f − N_W` (eq:smallE), the second is `λ_n ∘ (i_n a_n)_* = p^f λ_n`. The
draft's `τ_n : ℤ_p[T_{b,n}] → R_n` (`SplitRank.tau` in coordinates whose first vector reduces into
`W`, layer.tex `eq:tausplit`) kills `N_W`, because the `p`-th roots of unity sum to zero; the proof
uses only this. `λ` is constructed from `d` alone, before `c` is chosen.

Proof sketch (l.525–556). Test by a linear form `φ` on `R`: `φ ∘ τ = ⟨y, ·⟩` for an integral
`y ∈ ℤ_p[T_{b,n}]` with `N_W y = 0`, by self-adjointness of `N_W`. Specialize `d` at `y`
(`specH`); its geometric degree is zero (`resGeom_specH_eq_zero`), so it has an integral edge
class (`localClassSystem`). Pair it with the given system by the local cup product, using the
geometric pairing `H¹(Δ, ℤ_p[T_{b,n}](1)) × H¹(Δ, ℤ_p[T_{b,n}](1)) → H²(Δ, ℤ_p(2))`, the edge
`H²(G_k, H²(Δ, ℤ_p(2))) ≅ H⁴(Π_v, ℤ_p(2))` and `tr`; this is linear in `φ`, which gives `λ` by
double duality over `ℤ_p`. Both degree-two classes have geometric degree zero, so their cup product
in degree four uses only the middle edges (filtration three vanishes). Pairing the coefficient
specializations uses `(α y, π_{n,*}(β z)) = (y, π_{n,*}(α⁻¹ β z))` for `α ∈ Γ_v`, `β ∈ Γ`; by the
definition of `μ` this gives the first property. The second holds because `N_W` is self-adjoint
and `N_W y = 0`. -/
theorem splitfactor (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (ιv : Field.absoluteGaloisGroup k →* G)
    (hιv : ιv = π.comp (Standard.decompHom ι).toMonoidHom) (hιc : Continuous ιv)
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    [∀ U : OpenNormalSubgroup (Gamma (ρ.comp ιv)), Finite (Gamma (ρ.comp ιv) ⧸ U.toSubgroup)]
    [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
    {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
    (hL : IsImageStable (ρ.comp ιv) L) (hW : IsImageStable (ρ.comp ιv) W) (hWL : W ≤ L)
    {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n)
    [Finite (Gamma (ρ.comp ιv) ⧸ gammaLevel (ρ.comp ιv) (p ^ n))]
    [Finite (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n)]
    [Finite (Gamma (ρ.comp ιv) ⧸
      gammaSubgroup (ρ.comp ιv) (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
    (hH : IsOpen (localLevel (ρ.comp ιv) p hL b n : Set (Gamma (ρ.comp ιv))))
    (R : Type) [AddCommGroup R] [Module ℤ_[p] R] [Module.Free ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (τ : (Gamma (ρ.comp ιv) ⧸ localLevel (ρ.comp ιv) p hL b n → ℤ_[p]) →ₗ[ℤ_[p]] R)
    (hτ : ∀ y, τ ((gammaPull p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap
      ((gammaPush p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap y)) = 0)
    (d : metroCohomology p (s.comap ιv hιc) (χ.comp ιv))
    (tr : continuousCohomology (2 + 2) (intTwistRep (ρ.comp ιv) p (χ.comp ιv) 2) →ₗ[ℤ_[p]] ℤ_[p]) :
    ∃ lam : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
        (hρ.comp hιc) (hχ.comp hιc) hH →+ R,
      (∀ (c : metroCohomology p s χ) (μ : Lam ρ p), IsPairingMeasure ιv hιc p s χ tr d c μ →
        ∀ (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
          (z : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]), ∑ᶠ y, z y = 0 →
        ∀ y : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
            (hρ.comp hιc) (hχ.comp hιc) hH,
          (∀ m, (y : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
              (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m =
            levelEdgeMod p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
              (hρ.comp hιc) (hχ.comp hιc) hH m
              (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιc)
                (localPush hιc s χ hL b n) 2
                (ContinuousCohomology.map (ContinuousMonoidHom.id _)
                  (spec p s χ (p ^ n) U hU z) 2 c))) →
          lam y = τ ((localPush hιc s χ hL b n).hom.toContinuousLinearMap (lamAct p U hU μ z))) ∧
      ∀ y y' : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
          (hρ.comp hιc) (hχ.comp hιc) hH,
        (∀ m, (y' : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
            (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m =
          levelEdgePushPull p (s.comap ιv hιc) (χ.comp ιv) m
            (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
              (bnSubgroup_le_bnwSubgroup L W b n)) (hρ.comp hιc) (hχ.comp hιc) hH
            ((y : ∀ m, LevelEdgeH p (s.comap ιv hιc) (χ.comp ιv)
              (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH m) m)) →
        lam y' = 0 := by
  classical
  -- an open normal subgroup of `Γ_v` inside the local level; without one, there is no open
  -- normal `U ≤ Γ` inside the level `p^n` either, and `λ = 0` works
  by_cases hex : ∃ U₀ : OpenNormalSubgroup (Gamma (ρ.comp ιv)),
      U₀.toSubgroup ≤ localLevel (ρ.comp ιv) p hL b n
  swap
  · refine ⟨0, fun c μ hμ U hU z hz y hy ↦ absurd ⟨gammaComapONS ρ ιv U, fun x hx ↦
      powSubgroup_le_bnSubgroup (p := p) L b n (hU hx)⟩ hex, fun _ _ _ ↦ rfl⟩
  obtain ⟨U₀, hU₀⟩ := hex
  -- integral lifts of the compatible systems (L1)
  choose Yl hYlgeo hYledge using fun y : levelEdgeSystem p (s.comap ιv hιc) (χ.comp ιv)
      (localLevel (ρ.comp ιv) p hL b n) (hρ.comp hιc) (hχ.comp hιc) hH ↦
    exists_levelEdgeMod_eq_local p (s.comap ιv hιc) (χ.comp ιv) (localLevel (ρ.comp ιv) p hL b n)
      (hρ.comp hιc) (hχ.comp hιc) hH hF hg y.1 y.2
  exact splitfactor_of_lift (b := b) (n := n) p s χ hF hg hρ hχ ιv hιc hL hW hH R τ hτ d tr U₀ hU₀
    Yl hYlgeo hYledge

end SplitFactor

end SectionConjecture

end
