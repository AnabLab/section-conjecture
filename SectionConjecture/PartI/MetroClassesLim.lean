import SectionConjecture.PartI.MetroClassesEdge
import SectionConjecture.Standard.GlobalGaloisCohomology
import SectionConjecture.Standard.PoitouTateGlobal
import SectionConjecture.Standard.ContinuousCohomologyLimit
import SectionConjecture.Standard.GeometricPi1Generators
import TauCeti.NumberTheory.Padics.InverseLimit
import TauCeti.RepresentationTheory.Homological.ContCohomology.TopologicallyFinitelyGenerated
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
* `exists_levelEdgeMod_eq`: the same with `ℤ_p` coefficients. Every compatible system is the
  edge system of a class of geometric degree zero. P3 (#708) uses this. The fibres of the edge
  map are finite (`LevelEdgeLim.finite_fibre`), so a compatible system of classes at the finite
  levels exists; it lifts to `ℤ_p` coefficients by `Standard.exists_map_eq_of_isInverseLimit`,
  and the lift has geometric degree zero by `LevelEdgeLim.map_inclHom_eq_zero`.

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

end Surjective

/-! ### The passage to `ℤ_p` coefficients

Helpers for `exists_levelEdgeMod_eq`: the fibres of the edge map, the inverse limit
`ℤ_p[Γ/H](1) = lim_m ℤ/p^m[Γ/H](1)` and the transport of cohomology along
`Π ⧸ incl(Δ) ≅ G`. -/

namespace LevelEdgeLim

section Transport

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- A coefficient map along a group endomorphism equal to the identity, which is the identity on
the underlying module, is the identity on continuous cohomology. -/
theorem map_eq_id {θ : Q →ₜ* Q} (hθ : θ = ContinuousMonoidHom.id Q) (X : TopRep.{0} k Q)
    (f : TopRep.res (θ : Q →* Q) X ⟶ X) (hf : ∀ x, f.hom x = x) (n : ℕ) :
    ContinuousCohomology.map θ f n = 𝟙 _ := by
  subst hθ
  have : f = 𝟙 X := TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext hf))
  rw [this, ContinuousCohomology.map_id]

/-- **Cohomology along a split surjection.** If `φ : G → Q` has a continuous section `ψ`, then
`φ` induces injective maps `Hⁿ(Q, X) → Hⁿ(G, X)`. -/
theorem map_injective_of_section (φ : G →ₜ* Q) (ψ : Q →ₜ* G) (h : ∀ q, φ (ψ q) = q)
    (X : TopRep.{0} k Q) (n : ℕ) :
    Function.Injective (ContinuousCohomology.map φ (𝟙 (TopRep.res (φ : G →* Q) X)) n) := by
  let g : TopRep.res (ψ : Q →* G) (TopRep.res (φ : G →* Q) X) ⟶ X :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id k X.V
        isIntertwining' := fun q ↦ by
          ext x
          change X.ρ (φ (ψ q)) x = X.ρ q x
          rw [h q] }
  have hc : ContinuousCohomology.map φ (𝟙 _) n ≫ ContinuousCohomology.map ψ g n = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp]
    exact map_eq_id (ContinuousMonoidHom.ext h) X _ (fun _ ↦ rfl) n
  intro a b hab
  have := congrArg (ContinuousCohomology.map ψ g n) hab
  rwa [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hc] at this

end Transport

section Levels

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)]

omit [IsTopologicalGroup G] in
/-- `ℤ/p^m[Γ/H](1)` is finite. -/
theorem finite_levelMod (m : ℕ) : Finite (LevelMod p s χ H m) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact inferInstanceAs (Finite (Gamma ρ ⧸ H → ZMod (p ^ m)))

omit [IsTopologicalGroup G] in
/-- The primes dividing the order of `ℤ/p^m[Γ/H](1)`, or of a subgroup of it, are `p`. -/
theorem eq_of_prime_dvd_card (m : ℕ) (A : AddSubgroup (LevelMod p s χ H m)) {q : ℕ}
    (hq : q.Prime) (hqA : q ∣ Nat.card A) : q = p := by
  have h1 := hqA.trans (AddSubgroup.card_addSubgroup_dvd_card A)
  have h2 : Nat.card (LevelMod p s χ H m) = (p ^ m) ^ Nat.card (Gamma ρ ⧸ H) := by
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    change Nat.card (Gamma ρ ⧸ H → ZMod (p ^ m)) = _
    rw [Nat.card_fun, Nat.card_zmod]
  rw [h2, ← pow_mul] at h1
  exact (Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp (hq.dvd_of_dvd_pow h1)

omit [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ H)] in
/-- The transitions `levelModCast` are identities for `m = m`. -/
theorem levelModCast_refl (m : ℕ) : levelModCast p s χ H (le_refl m) = 𝟙 _ :=
  TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun φ ↦ funext fun y ↦ by
    change ZMod.castHom (pow_dvd_pow p (le_refl m)) (ZMod (p ^ m))
      (LevelMod.toFun p s χ H m φ y) = _
    rw [ZMod.castHom_apply, ZMod.cast_id]
    rfl))

omit [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ H)] in
/-- The transitions `levelModCast` compose. -/
theorem levelModCast_comp {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') :
    levelModCast p s χ H h' ≫ levelModCast p s χ H h = levelModCast p s χ H (h.trans h') :=
  TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun φ ↦ funext fun y ↦ by
    change ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (ZMod.castHom (pow_dvd_pow p h')
      (ZMod (p ^ m')) (LevelMod.toFun p s χ H m'' φ y)) =
        ZMod.castHom (pow_dvd_pow p (h.trans h')) (ZMod (p ^ m))
          (LevelMod.toFun p s χ H m'' φ y)
    exact DFunLike.congr_fun (ZMod.castHom_comp (pow_dvd_pow p h) (pow_dvd_pow p h')) _))

omit [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ H)] in
/-- The transitions `levelModCast` are onto. -/
theorem levelModCast_surjective {m m' : ℕ} (h : m ≤ m') :
    Function.Surjective (levelModCast p s χ H h).hom := by
  have hs := (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))))
  intro φ
  obtain ⟨ψ, hψ⟩ := hs.comp_left (LevelMod.toFun p s χ H m φ)
  exact ⟨LevelMod.mk p s χ H m' ψ, hψ⟩

omit [IsTopologicalGroup G] in
/-- Reduction `ℤ_p[Γ/H](1) → ∏_m ℤ/p^m[Γ/H](1)` is a topological embedding. -/
theorem isEmbedding_levelReduce :
    Topology.IsEmbedding fun (x : TopRep.restrictScalarsInt.obj (twistPermRep p s χ H))
      (m : ℕ) ↦ (levelReduce p s χ H m).hom x := by
  change Topology.IsEmbedding fun (φ : Gamma ρ ⧸ H → ℤ_[p]) (m : ℕ) ↦
    LevelMod.mk p s χ H m fun y ↦ PadicInt.toZModPow m (φ y)
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact continuous_pi fun m ↦ continuous_levelReduce p s χ H m
  · intro φ φ' hφ
    funext y
    exact PadicInt.ext_of_toZModPow.mp fun n ↦ congrFun (congrFun hφ n) y

omit [IsTopologicalGroup G] in
/-- Every compatible family of reductions comes from `ℤ_p[Γ/H](1)`. -/
theorem exists_levelReduce_eq (y : ∀ m, levelModRep p s χ H m)
    (hy : ∀ m, (levelModCast p s χ H (Nat.le_succ m)).hom (y (m + 1)) = y m) :
    ∃ x : TopRep.restrictScalarsInt.obj (twistPermRep p s χ H),
      ∀ m, (levelReduce p s χ H m).hom x = y m := by
  have hy' : ∀ m n (h : m ≤ n), (levelModCast p s χ H h).hom (y n) = y m := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => rw [levelModCast_refl]; rfl
    | succ n hmn ih =>
      rw [← levelModCast_comp p s χ H hmn (Nat.le_succ n), ← ih, ← hy n]
      rfl
  let x : Gamma ρ ⧸ H → ℤ_[p] := fun a ↦ PadicInt.fromInverseLimit p
    ⟨fun n ↦ LevelMod.toFun p s χ H n (y n) a, fun m n h ↦ by
      have := congrFun (hy' m n h) a
      exact this⟩
  refine ⟨x, fun m ↦ funext fun a ↦ ?_⟩
  exact DFunLike.congr_fun (PadicInt.toZModPow_fromInverseLimit p m) _

end Levels

section Fibres

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))

omit [CompactSpace D] [CompactSpace (OuterPullback ρ)] in
variable (ρ) in
/-- `Π` is Hausdorff: a totally disconnected topological group is. -/
theorem t2Space_outerPullback : T2Space (OuterPullback ρ) :=
  IsTopologicalGroup.t2Space_iff_one_closed.mpr (by
    rw [← connectedComponent_eq_singleton]
    exact isClosed_connectedComponent)

omit [CompactSpace (OuterPullback ρ)] in
variable (ρ) in
/-- `incl(Δ)` is closed in `Π`. -/
theorem isClosed_geomKernel :
    IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
  have hc := compactSpace_geomKernel ρ
  have := t2Space_outerPullback ρ
  exact (isCompact_iff_compactSpace.mpr hc).isClosed

/-- **The fibre `E_m`** of the edge map over `y_m`: the classes of `H²(Π, ℤ/p^m[Γ/H](1))₁`
with edge class `y_m`. -/
abbrev fibre (y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m) (m : ℕ) : Type :=
  {w : continuousCohomology 2 (levelModRep p s χ H m) //
    w ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m) (geomKernel ρ) ∧
      edge (levelEdgeCoeffs p s χ H m hρ hχ hH) w = y m}

omit [CompactSpace D] [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [Finite (Gamma ρ ⧸ H)] in
/-- Reduction `ℤ/p^{m'} → ℤ/p^m` preserves `H²(Π, M)₁`. -/
theorem mem_restrictionKernel_levelModCast {m m' : ℕ} (h : m ≤ m')
    {w : continuousCohomology 2 (levelModRep p s χ H m')}
    (hw : w ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m') (geomKernel ρ)) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelModCast p s χ H h) 2 w ∈
      restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m) (geomKernel ρ) := by
  change TauCeti.ContinuousCohomology.res (geomKernel ρ) _ 2
    (TauCeti.ContinuousCohomology.coeffMap (levelModCast p s χ H h) 2 w) = 0
  rw [← CategoryTheory.comp_apply, TauCeti.ContinuousCohomology.coeffMap_comp_res,
    CategoryTheory.comp_apply]
  change TauCeti.ContinuousCohomology.coeffMap _ 2
    (TauCeti.ContinuousCohomology.res (geomKernel ρ) _ 2 w) = 0
  rw [show TauCeti.ContinuousCohomology.res (geomKernel ρ) _ 2 w = 0 from hw, map_zero]

/-- The edge map commutes with reduction `ℤ/p^{m'} → ℤ/p^m`. -/
theorem edge_levelModCast {m m' : ℕ} (h : m ≤ m')
    {w : continuousCohomology 2 (levelModRep p s χ H m')}
    (hw : w ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m') (geomKernel ρ)) :
    edge (levelEdgeCoeffs p s χ H m hρ hχ hH)
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelModCast p s χ H h) 2 w) =
      levelEdgeCast p s χ H hρ hχ hH h (edge (levelEdgeCoeffs p s χ H m' hρ hχ hH) w) :=
  edge_coeffMap (isClosed_geomKernel ρ) (levelEdgeCoeffsCast p s χ H hρ hχ hH h) hw

/-- The transition maps of the fibres. -/
def fibreMap {y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m} (hy : y ∈ levelEdgeSystem p s χ H hρ hχ hH)
    {m m' : ℕ} (h : m ≤ m') : fibre p s χ H hρ hχ hH y m' → fibre p s χ H hρ hχ hH y m :=
  fun w ↦ ⟨ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelModCast p s χ H h) 2 w.1,
    by
      have h1 := w.2.1
      exact mem_restrictionKernel_levelModCast p s χ H h h1, by
      refine (edge_levelModCast p s χ H hρ hχ hH h w.2.1).trans ?_
      rw [w.2.2]
      exact hy h⟩

/-- The fibres as an inverse system over `ℕ`. -/
def fibreFunctor {y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m}
    (hy : y ∈ levelEdgeSystem p s χ H hρ hχ hH) : ℕᵒᵖ ⥤ Type where
  obj m := fibre p s χ H hρ hχ hH y m.unop
  map f := TypeCat.ofHom (fibreMap p s χ H hρ hχ hH hy (leOfHom f.unop))
  map_id m := by
    ext w
    change ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (levelModCast p s χ H (le_refl m.unop)) 2 w.1 = w.1
    rw [levelModCast_refl, ContinuousCohomology.map_id]
    rfl
  map_comp f g := by
    ext w
    change ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelModCast p s χ H _) 2 w.1 =
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelModCast p s χ H _) 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelModCast p s χ H _) 2 w.1)
    rw [← levelModCast_comp p s χ H (leOfHom g.unop) (leOfHom f.unop)]
    exact congrFun (congrArg (fun F ↦ (ConcreteCategory.hom F : _ → _))
      (ContinuousCohomology.map_id_comp (levelModCast p s χ H (leOfHom f.unop))
        (levelModCast p s χ H (leOfHom g.unop)) 2)) w.1

/-- `edge` of `0` is `0`. -/
theorem edge_zero (m : ℕ) : edge (levelEdgeCoeffs p s χ H m hρ hχ hH) 0 = 0 :=
  (edge_eq_zero_iff (isClosed_geomKernel ρ) (AddSubgroup.zero_mem _)).mpr ⟨0, map_zero _⟩

/-- **The fibres are finite** once `H²(Π ⧸ incl(Δ), M ^ incl(Δ))` is: two classes with the same
edge class differ by an inflated class (`edge_eq_zero_iff`). -/
theorem finite_fibre (y : ∀ m, LevelEdgeH p s χ H hρ hχ hH m) (m : ℕ)
    (hfin : Finite (continuousCohomology 2 (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
      (FixedPoints.addSubgroup (geomKernel ρ) (levelEdgeCoeffs p s χ H m hρ hχ hH).M)))) :
    Finite (fibre p s χ H hρ hχ hH y m) := by
  rcases isEmpty_or_nonempty (fibre p s χ H hρ hχ hH y m) with h | ⟨⟨w₀⟩⟩
  · infer_instance
  have hN := isClosed_geomKernel ρ
  set C := levelEdgeCoeffs p s χ H m hρ hχ hH
  have key (w : fibre p s χ H hρ hχ hH y m) :
      w.1 - w₀.1 ∈ Set.range (inflation (OuterPullback ρ) C.M (geomKernel ρ) 2) := by
    have hmem : w.1 - w₀.1 ∈ restrictionKernel (OuterPullback ρ) C.M (geomKernel ρ) :=
      AddSubgroup.sub_mem _ w.2.1 w₀.2.1
    refine (edge_eq_zero_iff hN hmem).mp ?_
    have h1 := edge_add hN hmem w₀.2.1
    erw [sub_add_cancel] at h1
    have h2 : edge C w.1 = edge C w₀.1 := w.2.2.trans w₀.2.2.symm
    rw [h2] at h1
    exact (right_eq_add.mp h1)
  refine Finite.of_injective
    (fun w ↦ (⟨w.1 - w₀.1, key w⟩ : Set.range (inflation (OuterPullback ρ) C.M (geomKernel ρ) 2)))
    fun a b hab ↦ Subtype.ext (sub_left_injective (congrArg Subtype.val hab))

end Fibres

section Geometric

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))

attribute [local instance] TopRep.distribMulAction

omit [CompactSpace D] [TotallyDisconnectedSpace D] in
include hρ hχ hH in
/-- `ℤ/p^m[Γ/H](1)` is a finite discrete `Π`-module. -/
theorem isFiniteDiscreteRep_levelModRep (m : ℕ) :
    Standard.IsFiniteDiscreteRep (levelModRep p s χ H m) := by
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  have := finite_levelMod p s χ H m
  exact ⟨inferInstanceAs (Finite (LevelMod p s χ H m)),
    inferInstanceAs (DiscreteTopology (LevelMod p s χ H m)),
    (continuous_smul : Continuous fun x : OuterPullback ρ × LevelMod p s χ H m ↦ x.1 • x.2)⟩

omit [CompactSpace D] [TotallyDisconnectedSpace D] in
include hρ hχ hH in
/-- Its restriction to `Δ` is a finite discrete `Δ`-module. -/
theorem isFiniteDiscreteRep_res_levelModRep (m : ℕ) :
    Standard.IsFiniteDiscreteRep
      (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelModRep p s χ H m)) := by
  have h := isFiniteDiscreteRep_levelModRep p s χ H hρ hχ hH m
  have := LevelMod.continuousSMul p s χ H m hρ hχ hH
  refine ⟨h.finite, h.discrete, ?_⟩
  have hc : Continuous fun x : D × LevelMod p s χ H m ↦ (OuterPullback.incl ρ x.1, x.2) :=
    ((OuterPullback.continuous_incl ρ).comp continuous_fst).prodMk continuous_snd
  have h2 := h.continuous_action.comp hc
  exact h2

omit [CompactSpace D] [TotallyDisconnectedSpace D] in
include hρ hχ hH in
/-- `H¹(Δ, ℤ/p^m[Γ/H](1))` is finite for a topologically finitely generated `Δ`. -/
theorem finite_continuousCohomology_one_res (hD : IsTopologicallyFinitelyGenerated D) (m : ℕ) :
    Finite (continuousCohomology 1
      (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelModRep p s χ H m))) := by
  set Y := TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelModRep p s χ H m)
  have hY := isFiniteDiscreteRep_res_levelModRep p s χ H hρ hχ hH m
  have : Finite Y.V := hY.finite
  have : DiscreteTopology Y.V := hY.discrete
  have : ContinuousSMul D Y.V := ⟨hY.continuous_action⟩
  have : Finite (ContCohomology.H1 D Y.V) :=
    TauCeti.IsTopologicallyFinitelyGenerated.finite_H1 hD
  exact Finite.of_surjective _ Y.explicitH1AddEquivContinuousCohomologyOfDiscrete.surjective

omit [CompactSpace D] [TotallyDisconnectedSpace D] [Finite (Gamma ρ ⧸ H)] in
/-- The restriction to `Δ` of a class of `H²(Π, M)₁` vanishes. -/
theorem map_inclHom_eq_zero_of_mem {m : ℕ} {w : continuousCohomology 2 (levelModRep p s χ H m)}
    (hw : w ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m) (geomKernel ρ)) :
    ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 w = 0 := by
  let ψ : D →ₜ* geomKernel ρ :=
    { toMonoidHom := (OuterPullback.incl ρ).rangeRestrict
      continuous_toFun := (OuterPullback.continuous_incl ρ).subtype_mk _ }
  exact map_id_eq_zero_of_eq_comp (ContinuousMonoidHom.subgroupSubtype (geomKernel ρ)) ψ
    (OuterPullback.inclHom ρ) (ContinuousMonoidHom.ext fun _ ↦ rfl) (levelModRep p s χ H m) 2 w
    hw

omit [TotallyDisconnectedSpace D] in
include hρ hχ hH in
/-- **Geometric degree zero passes to the limit**: if all the reductions of a class of
`H²(Π, ℤ_p[Γ/H](1))` lie in `H²(Π, ℤ/p^m[Γ/H](1))₁`, then the class restricts to zero on `Δ`.
The groups `H¹(Δ, ℤ/p^m[Γ/H](1))` are finite (`finite_continuousCohomology_one_res`), so the
`lim¹` term vanishes (`Standard.eq_zero_of_map_eq_zero_of_isInverseLimit`). -/
theorem map_inclHom_eq_zero (hD : IsTopologicallyFinitelyGenerated D)
    (z : continuousCohomology 2 (TopRep.restrictScalarsInt.obj (twistPermRep p s χ H)))
    (hz : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelReduce p s χ H m) 2 z ∈
      restrictionKernel (OuterPullback ρ) (LevelMod p s χ H m) (geomKernel ρ)) :
    ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
      (ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) 2 z) = 0 := by
  have h := congrArg (fun f ↦ f z)
    (ContCohomology.map_comp_restrictScalarsIntIso_hom_of_hom (OuterPullback.inclHom ρ)
      (𝟙 (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H))) 2)
  simp only [CategoryTheory.comp_apply] at h
  have key : ContCohomology.restrictScalarsIntEquiv
      (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H)) 2
      (ContinuousCohomology.map (OuterPullback.inclHom ρ)
        (TopRep.resRestrictScalarsIntMap (OuterPullback.inclHom ρ : D →* OuterPullback ρ)
          (𝟙 (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ)
            (twistPermRep p s χ H)))) 2 z) =
        ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
          (ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) 2 z) := by
    rw [ContCohomology.restrictScalarsIntEquiv_apply, h]
    rfl
  rw [← key]
  suffices hv : ContinuousCohomology.map (OuterPullback.inclHom ρ)
      (TopRep.resRestrictScalarsIntMap (OuterPullback.inclHom ρ : D →* OuterPullback ρ)
        (𝟙 (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ)
          (twistPermRep p s χ H)))) 2 z = 0 by
    rw [hv, map_zero]
  let π : ∀ m, TopRep.restrictScalarsInt.obj
      (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H)) ⟶
      TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (levelModRep p s χ H m) :=
    fun m ↦ restrictScalarsIntResInv (OuterPullback.inclHom ρ : D →* OuterPullback ρ)
      (twistPermRep p s χ H) ≫
        (TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
          (levelReduce p s χ H m)
  refine Standard.eq_zero_of_map_eq_zero_of_isInverseLimit _ _
    (isFiniteDiscreteRep_res_levelModRep p s χ H hρ hχ hH) π
    (fun m ↦ (TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
      (levelModCast p s χ H (Nat.le_succ m)))
    (fun m ↦ levelModCast_surjective p s χ H (Nat.le_succ m))
    (fun m ↦ by
      change (restrictScalarsIntResInv _ _ ≫ (TopRep.resFunctor _).map _) ≫
        (TopRep.resFunctor _).map _ = restrictScalarsIntResInv _ _ ≫ (TopRep.resFunctor _).map _
      rw [Category.assoc, ← Functor.map_comp, levelReduce_comp_levelModCast])
    (isEmbedding_levelReduce p s χ H) (exists_levelReduce_eq p s χ H) 1
    (finite_continuousCohomology_one_res p s χ H hρ hχ hH hD) _ fun m ↦ ?_
  have h1 := ContinuousCohomology.map_comp (OuterPullback.inclHom ρ) (ContinuousMonoidHom.id D)
    (TopRep.resRestrictScalarsIntMap (OuterPullback.inclHom ρ : D →* OuterPullback ρ)
      (𝟙 (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ) (twistPermRep p s χ H))))
    (π m) 2
  have h2 := ContinuousCohomology.map_comp
    (X := TopRep.restrictScalarsInt.obj (twistPermRep p s χ H)) (ContinuousMonoidHom.id _)
    (OuterPullback.inclHom ρ) (levelReduce p s χ H m) (𝟙 _) 2
  have h3 : ContinuousCohomology.map ((OuterPullback.inclHom ρ).comp (ContinuousMonoidHom.id D))
      ((TopRep.resFunctor (ContinuousMonoidHom.id D : D →* D)).map
        (TopRep.resRestrictScalarsIntMap (OuterPullback.inclHom ρ : D →* OuterPullback ρ)
          (𝟙 (TopRep.res (OuterPullback.inclHom ρ : D →* OuterPullback ρ)
            (twistPermRep p s χ H)))) ≫ π m) 2 =
      ContinuousCohomology.map ((ContinuousMonoidHom.id _).comp (OuterPullback.inclHom ρ))
        ((TopRep.resFunctor (OuterPullback.inclHom ρ : D →* OuterPullback ρ)).map
          (levelReduce p s χ H m) ≫ 𝟙 _) 2 :=
    TauCeti.ContinuousCohomology.map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl)
      (heq_of_eq (TopRep.hom_ext (ContIntertwiningMap.ext
        (ContinuousLinearMap.ext fun _ ↦ rfl)))) 2
  have h4 := congrArg (fun F ↦ F z) (h1.symm.trans (h3.trans h2))
  simp only [CategoryTheory.comp_apply] at h4
  rw [h4]
  exact map_inclHom_eq_zero_of_mem p s χ H (hz m)

end Geometric

end LevelEdgeLim

section Surjective

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]

omit [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- **`Hⁿ(Π ⧸ incl(Δ), M ^ incl(Δ))` is finite** for `M = ℤ/p^m[Γ/H](1)` and `p` odd in `S`: it
embeds into `Hⁿ(G_{K,S}, M ^ incl(Δ))` along `Π ⧸ incl(Δ) ≅ G_{K,S}`, which is finite by
`Standard.finite_continuousCohomology_galS`. -/
theorem LevelEdgeLim.finite_fixedPoints (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ)
    (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ))) (m n : ℕ) :
    Finite (continuousCohomology n (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
      (FixedPoints.addSubgroup (geomKernel ρ) (levelEdgeCoeffs p s χ H m hρ hχ hH).M))) := by
  have : IsClosed (PartI.ramKernel K Kb (S : Set ℕ) : Set Gal(Kb/K)) :=
    Subgroup.isClosed_topologicalClosure _
  have : T2Space Gal(Kb/K) := krullTopology_t2
  let φ := toQuotientGeomKernel ρ
  let ψ : OuterPullback ρ ⧸ geomKernel ρ →ₜ* PartI.GalS K Kb (S : Set ℕ) :=
    ⟨(quotientGeomKernelEquiv ρ).toMonoidHom, continuous_quotientGeomKernelEquiv ρ⟩
  have hφψ : ∀ q, φ (ψ q) = q := fun q ↦ (quotientGeomKernelEquiv ρ).symm_apply_apply q
  set A := FixedPoints.addSubgroup (geomKernel ρ) (levelEdgeCoeffs p s χ H m hρ hχ hH).M
  have : Finite (levelEdgeCoeffs p s χ H m hρ hχ hH).M := LevelEdgeLim.finite_levelMod p s χ H m
  have : Finite A := inferInstance
  have hfin : Finite (continuousCohomology n
      (TopRep.res φ.toMonoidHom (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ) A))) := by
    have hodd : Odd (Nat.card A) := by
      refine Nat.not_even_iff_odd.1 fun h ↦ ?_
      have h2 := LevelEdgeLim.eq_of_prime_dvd_card p s χ H m A Nat.prime_two
        (even_iff_two_dvd.1 h)
      exact Nat.not_odd_iff_even.2 even_two (h2 ▸ hp)
    refine Standard.finite_continuousCohomology_galS K Kb S _ ⟨this, inferInstanceAs
      (DiscreteTopology A), ?_⟩ (fun q hq hqA ↦ ?_) hodd n
    · exact (continuous_smul : Continuous fun x : (OuterPullback ρ ⧸ geomKernel ρ) × A ↦
        x.1 • x.2).comp ((φ.continuous_toFun.comp continuous_fst).prodMk continuous_snd)
    · rw [LevelEdgeLim.eq_of_prime_dvd_card p s χ H m A hq hqA]
      exact hpS
  exact @Finite.of_injective _ _ hfin _ (LevelEdgeLim.map_injective_of_section φ ψ hφψ _ n)

omit [NumberField K] [CharZero F] [Fact p.Prime] in
/-- `Δ` is topologically finitely generated
(`Standard.exists_finite_topologicalClosure_closure_eq_ker`), for any base field `K` of
characteristic zero. -/
theorem LevelEdgeLim.isTopologicallyFinitelyGenerated [CharZero K]
    (hF : IsCurveFunctionField K F) : IsTopologicallyFinitelyGenerated (GeomProP K F p) := by
  obtain ⟨T, hT, hTΔ⟩ := Standard.exists_finite_topologicalClosure_closure_eq_ker hF
  refine isTopologicallyFinitelyGenerated_geomProP K F p ?_
  have hsub : T ⊆ ((pi1Res K F).ker : Set (Pi1 K F)) := fun x hx ↦
    hTΔ ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  refine (hT.preimage Subtype.val_injective.injOn).isTopologicallyFinitelyGenerated ?_
  rw [eq_top_iff]
  intro x _
  change x ∈ ((Subgroup.closure (Subtype.val ⁻¹' T : Set (pi1Res K F).ker)).topologicalClosure :
    Set (pi1Res K F).ker)
  rw [Subgroup.topologicalClosure_coe,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have himg : Subtype.val ''
      (Subgroup.closure (Subtype.val ⁻¹' T : Set (pi1Res K F).ker) : Set (pi1Res K F).ker) =
      (Subgroup.closure T : Set (Pi1 K F)) := by
    rw [← Subgroup.coe_subtype, ← Subgroup.coe_map, MonoidHom.map_closure, Subgroup.coe_subtype,
      Set.image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
  rw [Set.mem_preimage]
  convert (show (x : Pi1 K F) ∈ closure (Subgroup.closure T : Set (Pi1 K F)) from ?_) using 2
  rw [← Subgroup.topologicalClosure_coe, hTΔ]
  exact x.2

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
  have hN := LevelEdgeLim.isClosed_geomKernel ρ
  -- the fibres `E_m` of the edge map over `y_m` are finite and nonempty
  have : ∀ j, Finite ((LevelEdgeLim.fibreFunctor p s χ H hρ hχ hH hy).obj j) := fun j ↦
    LevelEdgeLim.finite_fibre p s χ H hρ hχ hH y j.unop
      (LevelEdgeLim.finite_fixedPoints Kb S p s χ H hp hpS hρ hχ hH j.unop 2)
  have : ∀ j, Nonempty ((LevelEdgeLim.fibreFunctor p s χ H hρ hχ hH hy).obj j) := fun j ↦ by
    obtain ⟨w, hw, hwy⟩ := levelEdge_surjective Kb S p s χ H hF hp hpS hρ hχ hH j.unop (y j.unop)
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
  · refine LevelEdgeLim.map_inclHom_eq_zero p s χ H hρ hχ hH
      (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) z fun m ↦ ?_
    rw [hz m]
    exact (u (Opposite.op m)).2.1
  · rw [levelEdgeMod, reduceH, AddEquiv.symm_apply_apply, hz m]
    exact (u (Opposite.op m)).2.2

end Surjective

end SectionConjecture

end
