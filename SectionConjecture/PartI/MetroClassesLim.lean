import SectionConjecture.PartI.MetroClassesEdge
import SectionConjecture.Standard.GlobalGaloisCohomology
import SectionConjecture.Foundations.HochschildSerreSurjective
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# The classes `c_n` with `ℤ_p` coefficients, and the surjectivity of the edge map

Draft §5 (splitglobal.tex l.124–126, l.156–171), for step G3 (#704). The draft computes with
`ℤ_p[T_n](1)` through its finite levels ("All the systems of finite coefficients in the
computations have finite cohomology at each level, hence zero derived inverse-limit term",
l.127–129). The classes `c_{n,m}` of `MetroClassesEdge.lean` live at the finite levels
`ℤ/p^m[T/q](1)`. Here they are assembled over `m`.

As in `MetroClassesEdge.lean`, everything except the classes of `𝒞` is stated for the
permutation module of `Γ/H`, for an open subgroup `H ≤ Γ` of finite index: the global classes
use `H = gammaLevel ρ q`, the local ones (l.174–183) the quotients `T_{b,n}`.

* `levelEdgeMod m z`: the edge class at level `(H, m)` of the reduction mod `p^m` of a class
  `z ∈ H²(Π, ℤ_p[Γ/H](1))`. It lies in `LevelEdgeH m = H¹(Π ⧸ incl(Δ), H¹(incl(Δ),
  ℤ/p^m[Γ/H](1)))`, and `metroClassMod` is `levelEdgeMod` of the specialization `spec x c`.
* `levelEdgeSystem`: the compatible systems `(y_m)_m` under the reductions `ℤ/p^{m'} → ℤ/p^m`.
  This is `lim_m H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/H](1)))`, the middle term of l.166 with
  `ℤ_p` coefficients.
* `levelEdgeMod_mem_levelEdgeSystem`: for a centre-free `Δ` and `z` of geometric degree zero,
  `(levelEdgeMod m z)_m` is a compatible system. `metroClassSystem` is the case
  `z = spec x c`: the class `c_n` with `ℤ_p` coefficients (`eq:metroclasses`).
* `levelEdge_surjective`: at each finite level the edge map is onto, for `G = G_{K,S}` with `p`
  odd and in `S` (l.164–168). Proved from #760's `edge_surjective` and `cd_p G_{K,S} ≤ 2`
  (`Standard.subsingleton_continuousCohomology_galS`), moved along `Π ⧸ incl(Δ) ≅ G_{K,S}` by
  `injective_map_of_rightInverse`.
* `exists_levelEdgeMod_eq` (`sorry`): the same with `ℤ_p` coefficients. Every compatible system
  is the edge system of a class of geometric degree zero. P3 (#708) uses this.

The quotient `Π ⧸ incl(Δ)` is `G` by `toQuotientGeomKernel` (`MetroClassesMod.lean`), and the
comparison of `H¹(incl(Δ), ℤ/p^m[T_n](1))` with `J_n[p^m]` is the open part of G2 (#703).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section System

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))

/-- The target of the classes at level `(H, m)`:
`H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/H](1)))`. -/
abbrev LevelEdgeH (m : ℕ) : Type :=
  continuousCohomology 1 (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
    (levelEdgeCoeffs p s χ H m hρ hχ hH).V)

/-- The map `H¹(Π ⧸ incl(Δ), V_{m'}) → H¹(Π ⧸ incl(Δ), V_m)` induced by `ℤ/p^{m'} → ℤ/p^m`. -/
def levelEdgeCast {m m' : ℕ} (h : m ≤ m') :
    LevelEdgeH p s χ H hρ hχ hH m' →+ LevelEdgeH p s χ H hρ hχ hH m where
  toFun y := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap (levelEdgeCoeffsCast p s χ H hρ hχ hH h).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsCast p s χ H hρ hχ hH h).u_smul g v) 1 y
  map_zero' := map_zero _
  map_add' := map_add _

/-- **The compatible systems** `(y_m)_m` of classes at the levels `(H, m)`: the inverse limit
`lim_m H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/H](1)))` (draft §5, splitglobal.tex l.124–129). -/
def levelEdgeSystem : AddSubgroup (∀ m, LevelEdgeH p s χ H hρ hχ hH m) where
  carrier := {y | ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), levelEdgeCast p s χ H hρ hχ hH h (y m') = y m}
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb _ _ h := by simp only [Pi.add_apply, map_add, ha h, hb h]
  neg_mem' ha _ _ h := by simp only [Pi.neg_apply, map_neg, ha h]

/-- **The edge class at level `(H, m)`** of the reduction mod `p^m` of `z ∈ H²(Π, ℤ_p[Γ/H](1))`
(draft §5, splitglobal.tex l.160–168, and l.174–183 for the local quotients `T_{b,n}`). It is
the edge class of l.166 when `z` has geometric degree zero and `Δ` is centre-free
(`reduceH_mem_restrictionKernel`). -/
def levelEdgeMod (m : ℕ) (z : continuousCohomology 2 (twistPermRep p s χ H)) :
    LevelEdgeH p s χ H hρ hχ hH m :=
  edge (levelEdgeCoeffs p s χ H m hρ hχ hH) (reduceH p s χ H m 2 z)

omit [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- For a centre-free `Δ`, the reduction of a class of geometric degree zero lies in
`H²(Π, M)₁` for `N = incl(Δ)`. -/
theorem reduceH_mem_restrictionKernel [T2Space (OuterPullback ρ)]
    (hc : Subgroup.center D = ⊥) (m : ℕ) (z : continuousCohomology 2 (twistPermRep p s χ H))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    reduceH p s χ H m 2 z ∈
      restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m) (geomKernel ρ) :=
  res_geomKernel_eq_zero ρ hc (levelModRep p s χ H m) 2 _
    (map_incl_reduceH_eq_zero p s χ H m 2 z hz)

/-- The edge classes of a class of geometric degree zero are compatible in `m`. -/
theorem levelEdgeCast_levelEdgeMod [T2Space (OuterPullback ρ)] (hc : Subgroup.center D = ⊥)
    {m m' : ℕ} (h : m ≤ m') (z : continuousCohomology 2 (twistPermRep p s χ H))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    levelEdgeCast p s χ H hρ hχ hH h (levelEdgeMod p s χ H hρ hχ hH m' z) =
      levelEdgeMod p s χ H hρ hχ hH m z := by
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
    have := compactSpace_geomKernel ρ
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  exact (edge_coeffMap hN (levelEdgeCoeffsCast p s χ H hρ hχ hH h)
    (reduceH_mem_restrictionKernel p s χ H hc m' z hz)).symm.trans
      (congrArg _ (levelModCast_reduceH p s χ H h 2 _))

/-- **The edge system of a class of geometric degree zero** is compatible, for a centre-free
`Δ`. -/
theorem levelEdgeMod_mem_levelEdgeSystem [T2Space (OuterPullback ρ)]
    (hc : Subgroup.center D = ⊥) (z : continuousCohomology 2 (twistPermRep p s χ H))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    (fun m ↦ levelEdgeMod p s χ H hρ hχ hH m z) ∈ levelEdgeSystem p s χ H hρ hχ hH :=
  fun _ _ h ↦ levelEdgeCast_levelEdgeMod p s χ H hρ hχ hH hc h z hz

end System

section MetroSystem

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (q : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))

omit [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- `metroClassMod` is `levelEdgeMod` of the specialization. -/
theorem metroClassMod_eq [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
    (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) (m : ℕ) (c : metroCohomology p s χ) :
    metroClassMod p s χ q hρ hχ hq U hU x m c =
      levelEdgeMod p s χ (gammaLevel ρ q) hρ hχ hq m
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ q U hU x) 2 c) :=
  rfl

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
  (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p])

/-- **The class `c_n` with `ℤ_p` coefficients** (`eq:metroclasses`, splitglobal.tex
l.160–168): the system `(c_{n,m})_m` of the classes `metroClassMod` over `m`. The draft's `c_n`
is the case `x = (δ_a − 1)·δ_0` and `q = p^n`. -/
def metroClassSystem (c : metroCohomology p s χ) :
    ∀ m, LevelEdgeH p s χ (gammaLevel ρ q) hρ hχ hq m :=
  fun m ↦ metroClassMod p s χ q hρ hχ hq U hU x m c

/-- **`c_n` is a compatible system**, for a centre-free `Δ` and `spec x c` of geometric degree
zero (`resGeom_spec_eq_zero_geomProP` for the curve). -/
theorem metroClassSystem_mem [T2Space (OuterPullback ρ)] (hc : Subgroup.center D = ⊥)
    (c : metroCohomology p s χ)
    (hgeo : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ q U hU x) 2 c) = 0) :
    metroClassSystem p s χ q hρ hχ hq U hU x c ∈ levelEdgeSystem p s χ (gammaLevel ρ q) hρ hχ hq :=
  levelEdgeMod_mem_levelEdgeSystem p s χ (gammaLevel ρ q) hρ hχ hq hc _ hgeo

end MetroSystem

section Transport

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Pullback along a continuous homomorphism `φ : H → G` with a continuous right inverse is
injective on the continuous cohomology of smooth discrete `G`-modules. -/
theorem injective_map_of_rightInverse (φ : H →ₜ* G) (ψ : G →ₜ* H) (hφψ : ∀ g, φ (ψ g) = g)
    (X : TopRep.{0} k G) (hX : IsSmoothDiscrete k X) (n : ℕ) :
    Function.Injective (ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : H →* G) X)) n) := by
  let g : TopRep.res (ψ : G →* H) (TopRep.res (φ : H →* G) X) ⟶ X :=
    TopRep.ofHom ⟨ContinuousLinearMap.id k X.V, fun q ↦ ContinuousLinearMap.ext fun v ↦
      show X.ρ (φ (ψ q)) v = X.ρ q v by rw [hφψ]⟩
  have h := ContinuousCohomology.map_comp φ ψ (𝟙 (TopRep.res (φ : H →* G) X)) g n
  rw [TauCeti.ContinuousCohomology.map_eq_id_of_inner (X := X) 1 (φ.comp ψ)
    (fun x ↦ by simp [hφψ]) _ ?hf hX n] at h
  rotate_left
  · intro v
    rw [map_one]
    rfl
  intro a b hab
  have := congrArg (ContinuousCohomology.map ψ g n) hab
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← h] at this
  simpa using this

end Transport

section Surjective

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]

/-- **The edge map is onto at each finite level** (draft §5, splitglobal.tex l.164–168: "On
the kernel of geometric degree the edge map is onto the middle term. There is no incoming
differential to bidegree `(1,1)`, and the only possible outgoing target in degree three of
`G_{K,S}` vanishes for odd `p` by cohomological dimension"). Let `K` be a number field, `S` a
finite set of primes containing the odd prime `p`, and `ρ : G_{K,S} → Out(Δ)` a continuous outer
action on `Δ = GeomProP K F p`. Then every class of `H¹(Π ⧸ incl(Δ), H¹(incl(Δ),
ℤ/p^m[Γ/H](1)))` is the edge class of a class of `H²(Π, M)₁`, for any open subgroup `H ≤ Γ` of
finite index (`H = gammaLevel ρ q` in l.164–168).

By #760's `edge_surjective`, it suffices that `H³(Π ⧸ incl(Δ), M^{incl(Δ)}) = 0`. The module
`M^{incl(Δ)}` is a subgroup of the finite `p`-group `M`, so its order is an odd power of `p`, and
`p ∈ S`. Moving along `Π ⧸ incl(Δ) ≅ G_{K,S}` (`toQuotientGeomKernel`,
`injective_map_of_rightInverse`), this is `Standard.subsingleton_continuousCohomology_galS`. -/
theorem levelEdge_surjective (_hF : IsCurveFunctionField K F) (hp : Odd p) (hpS : p ∈ S)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
    (m : ℕ) (w : LevelEdgeH p s χ H hρ hχ hH m) :
    ∃ z ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m) (geomKernel ρ),
      edge (levelEdgeCoeffs p s χ H m hρ hχ hH) z = w := by
  classical
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have := compactSpace_geomKernel ρ
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) :=
    (isCompact_iff_compactSpace.mpr ‹CompactSpace (geomKernel ρ)›).isClosed
  refine edge_surjective (levelEdgeCoeffs p s χ H m hρ hχ hH) hN ?_ w
  let M := FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ H m)
  let X := ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) M
  have : IsClosed ((PartI.ramKernel K Kb (S : Set ℕ) : Subgroup Gal(Kb/K)) : Set Gal(Kb/K)) :=
    Subgroup.isClosed_topologicalClosure _
  let φ := toQuotientGeomKernel ρ
  let ψ : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* PartI.GalS K Kb (S : Set ℕ) :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ g, φ (ψ g) = g := fun g ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply g
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).mpr (inferInstanceAs (ContinuousSMul _ M))
  have hinj := injective_map_of_rightInverse φ ψ hφψ X hX 3
  have hfinM : Finite M := by
    have : Finite (LevelMod p s χ H m) :=
      inferInstanceAs (Finite (Gamma ρ ⧸ H → ZMod (p ^ m)))
    infer_instance
  have hcard : ∃ i, Nat.card M = p ^ i := by
    have hdvd : Nat.card M ∣ p ^ (m * Nat.card (Gamma ρ ⧸ H)) := by
      have h1 := AddSubgroup.card_addSubgroup_dvd_card M
      have h2 : Nat.card (LevelMod p s χ H m) = p ^ (m * Nat.card (Gamma ρ ⧸ H)) := by
        rw [show Nat.card (LevelMod p s χ H m) =
            Nat.card (Gamma ρ ⧸ H → ZMod (p ^ m)) from rfl, Nat.card_fun,
          Nat.card_zmod, pow_mul]
      exact h2 ▸ h1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hdvd
    exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hcard
  have hfin : Standard.IsFiniteDiscreteRep (TopRep.res (φ : PartI.GalS K Kb (S : Set ℕ) →*
      (OuterPullback ρ ⧸ geomKernel ρ)) X) :=
    { finite := hfinM
      discrete := inferInstanceAs (DiscreteTopology M)
      continuous_action := by
        change Continuous fun x : PartI.GalS K Kb (S : Set ℕ) × M ↦ φ x.1 • x.2
        exact continuous_smul.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd) }
  have hsub := Standard.subsingleton_continuousCohomology_galS K Kb (S : Set ℕ) _ hfin
    (fun r hr hrd ↦ by
      have : Nat.card M = p ^ i := hi
      change r ∣ Nat.card M at hrd
      rw [this] at hrd
      rw [(Nat.prime_dvd_prime_iff_eq hr (Fact.out : p.Prime)).1 (hr.dvd_of_dvd_pow hrd)]
      exact hpS)
    (by
      change Odd (Nat.card M)
      rw [hi]
      exact hp.pow) (le_refl 3)
  exact hinj.subsingleton

/-- **The edge map is onto with `ℤ_p` coefficients** (draft §5, splitglobal.tex l.124–129 and
l.164–168). In the setting of `levelEdge_surjective`, every compatible system of classes in
`H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/H](1)))` is the edge system of a class
`z ∈ H²(Π, ℤ_p[Γ/H](1))` of geometric degree zero. P3 (#708, l.355–357) uses this: "the middle
term over `L_j`, which the global degree-zero kernel surjects onto by the edge calculation".

Proof sketch: the fibres `E_m` of the edge map over `y_m` in `H²(Π, ℤ/p^m[Γ/H](1))₁` are
nonempty (`levelEdge_surjective`). They form an inverse system by `edge_coeffMap`. They are
finite, since `H²(Π, ℤ/p^m[Γ/H](1))` is finite by Hochschild–Serre, with `Δ` finitely
generated and `Standard.finite_continuousCohomology_galS`. So `lim E_m` is nonempty. A point of
it lifts to `H²(Π, ℤ_p[Γ/H](1))`, since the `lim¹` term only obstructs injectivity (continuous
cochains, J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976),
Proposition 2.2). The lift `z` has geometric degree zero, because its reductions do and
`H¹(Δ, ℤ/p^m[Γ/H](1))` is finite, so `lim¹` vanishes there. -/
theorem exists_levelEdgeMod_eq (hF : IsCurveFunctionField K F) (hp : Odd p) (hpS : p ∈ S)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
    (y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m) (hy : y ∈ levelEdgeSystem p s χ H hρ hχ hH) :
    ∃ z : continuousCohomology 2 (twistPermRep p s χ H),
      ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0 ∧
        ∀ m, levelEdgeMod p s χ H hρ hχ hH m z = y m := by
  sorry

end Surjective

end SectionConjecture

end
