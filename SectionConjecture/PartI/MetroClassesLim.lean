import SectionConjecture.PartI.MetroClassesEdge
import SectionConjecture.Standard.GlobalGaloisCohomology

/-!
# The classes `c_n` with `ℤ_p` coefficients, and the surjectivity of the edge map

Draft §5 (splitglobal.tex l.124–126, l.156–171), for step G3 (#704). The draft computes with
`ℤ_p[T_n](1)` through its finite levels ("All the systems of finite coefficients in the
computations have finite cohomology at each level, hence zero derived inverse-limit term",
l.127–129). The classes `c_{n,m}` of `MetroClassesEdge.lean` live at the finite levels
`ℤ/p^m[T/q](1)`. Here they are assembled over `m`.

* `levelEdgeMod m z`: the edge class at level `(q, m)` of the reduction mod `p^m` of a class
  `z ∈ H²(Π, ℤ_p[T/q](1))`. It lies in `LevelEdgeH m = H¹(Π ⧸ incl(Δ), H¹(incl(Δ),
  ℤ/p^m[T/q](1)))`, and `metroClassMod` is `levelEdgeMod` of the specialization `spec x c`.
* `levelEdgeSystem`: the compatible systems `(y_m)_m` under the reductions `ℤ/p^{m'} → ℤ/p^m`.
  This is `lim_m H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[T/q](1)))`, the middle term of l.166 with
  `ℤ_p` coefficients.
* `levelEdgeMod_mem_levelEdgeSystem`: for a centre-free `Δ` and `z` of geometric degree zero,
  `(levelEdgeMod m z)_m` is a compatible system. `metroClassSystem` is the case
  `z = spec x c`: the class `c_n` with `ℤ_p` coefficients (`eq:metroclasses`).
* `levelEdge_surjective` (`sorry`): at each finite level the edge map is onto, for
  `G = G_{K,S}` with `p` odd and in `S` (l.164–168).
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
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (q : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))

/-- The target of the classes at level `(q, m)`:
`H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[T/q](1)))`. -/
abbrev LevelEdgeH (m : ℕ) : Type :=
  continuousCohomology 1 (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
    (levelEdgeCoeffs p s χ q m hρ hχ hq).V)

/-- The map `H¹(Π ⧸ incl(Δ), V_{m'}) → H¹(Π ⧸ incl(Δ), V_m)` induced by `ℤ/p^{m'} → ℤ/p^m`. -/
def levelEdgeCast {m m' : ℕ} (h : m ≤ m') :
    LevelEdgeH p s χ q hρ hχ hq m' →+ LevelEdgeH p s χ q hρ hχ hq m where
  toFun y := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap (levelEdgeCoeffsCast p s χ q hρ hχ hq h).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsCast p s χ q hρ hχ hq h).u_smul g v) 1 y
  map_zero' := map_zero _
  map_add' := map_add _

/-- **The compatible systems** `(y_m)_m` of classes at the levels `(q, m)`: the inverse limit
`lim_m H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[T/q](1)))` (draft §5, splitglobal.tex l.124–129). -/
def levelEdgeSystem : AddSubgroup (∀ m, LevelEdgeH p s χ q hρ hχ hq m) where
  carrier := {y | ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), levelEdgeCast p s χ q hρ hχ hq h (y m') = y m}
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb _ _ h := by simp only [Pi.add_apply, map_add, ha h, hb h]
  neg_mem' ha _ _ h := by simp only [Pi.neg_apply, map_neg, ha h]

/-- **The edge class at level `(q, m)`** of the reduction mod `p^m` of `z ∈ H²(Π, ℤ_p[T/q](1))`
(draft §5, splitglobal.tex l.160–168). It is the edge class of l.166 when `z` has geometric
degree zero and `Δ` is centre-free (`reduceH_mem_restrictionKernel`). -/
def levelEdgeMod (m : ℕ) (z : continuousCohomology 2 (levelRep p s χ q)) :
    LevelEdgeH p s χ q hρ hχ hq m :=
  edge (levelEdgeCoeffs p s χ q m hρ hχ hq) (reduceH p s χ q m 2 z)

omit [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- `metroClassMod` is `levelEdgeMod` of the specialization. -/
theorem metroClassMod_eq [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
    (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) (m : ℕ) (c : metroCohomology p s χ) :
    metroClassMod p s χ q hρ hχ hq U hU x m c =
      levelEdgeMod p s χ q hρ hχ hq m
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ q U hU x) 2 c) :=
  rfl

omit [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- For a centre-free `Δ`, the reduction of a class of geometric degree zero lies in
`H²(Π, M)₁` for `N = incl(Δ)`. -/
theorem reduceH_mem_restrictionKernel [T2Space (OuterPullback ρ)]
    (hc : Subgroup.center D = ⊥) (m : ℕ) (z : continuousCohomology 2 (levelRep p s χ q))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    reduceH p s χ q m 2 z ∈
      restrictionKernel (OuterPullback ρ) (LevelMod p s χ q m) (geomKernel ρ) :=
  res_geomKernel_eq_zero ρ hc (levelModRep p s χ q m) 2 _
    (map_incl_reduceH_eq_zero p s χ q m 2 z hz)

/-- The edge classes of a class of geometric degree zero are compatible in `m`. -/
theorem levelEdgeCast_levelEdgeMod [T2Space (OuterPullback ρ)] (hc : Subgroup.center D = ⊥)
    {m m' : ℕ} (h : m ≤ m') (z : continuousCohomology 2 (levelRep p s χ q))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    levelEdgeCast p s χ q hρ hχ hq h (levelEdgeMod p s χ q hρ hχ hq m' z) =
      levelEdgeMod p s χ q hρ hχ hq m z := by
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
    have := compactSpace_geomKernel ρ
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  exact (edge_coeffMap hN (levelEdgeCoeffsCast p s χ q hρ hχ hq h)
    (reduceH_mem_restrictionKernel p s χ q hc m' z hz)).symm.trans
      (congrArg _ (levelModCast_reduceH p s χ q h 2 _))

/-- **The edge system of a class of geometric degree zero** is compatible, for a centre-free
`Δ`. -/
theorem levelEdgeMod_mem_levelEdgeSystem [T2Space (OuterPullback ρ)]
    (hc : Subgroup.center D = ⊥) (z : continuousCohomology 2 (levelRep p s χ q))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    (fun m ↦ levelEdgeMod p s χ q hρ hχ hq m z) ∈ levelEdgeSystem p s χ q hρ hχ hq :=
  fun _ _ h ↦ levelEdgeCast_levelEdgeMod p s χ q hρ hχ hq hc h z hz

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
  (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p])

/-- **The class `c_n` with `ℤ_p` coefficients** (`eq:metroclasses`, splitglobal.tex
l.160–168): the system `(c_{n,m})_m` of the classes `metroClassMod` over `m`. The draft's `c_n`
is the case `x = (δ_a − 1)·δ_0` and `q = p^n`. -/
def metroClassSystem (c : metroCohomology p s χ) : ∀ m, LevelEdgeH p s χ q hρ hχ hq m :=
  fun m ↦ metroClassMod p s χ q hρ hχ hq U hU x m c

/-- **`c_n` is a compatible system**, for a centre-free `Δ` and `spec x c` of geometric degree
zero (`resGeom_spec_eq_zero_geomProP` for the curve). -/
theorem metroClassSystem_mem [T2Space (OuterPullback ρ)] (hc : Subgroup.center D = ⊥)
    (c : metroCohomology p s χ)
    (hgeo : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ q U hU x) 2 c) = 0) :
    metroClassSystem p s χ q hρ hχ hq U hU x c ∈ levelEdgeSystem p s χ q hρ hχ hq :=
  levelEdgeMod_mem_levelEdgeSystem p s χ q hρ hχ hq hc _ hgeo

end System

section Surjective

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (Kb : Type) [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb] [CharZero Kb]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ) (q : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ q)]

/-- **The edge map is onto at each finite level** (draft §5, splitglobal.tex l.164–168: "On
the kernel of geometric degree the edge map is onto the middle term. There is no incoming
differential to bidegree `(1,1)`, and the only possible outgoing target in degree three of
`G_{K,S}` vanishes for odd `p` by cohomological dimension"). Let `K` be a number field, `F/K`
the function field of a curve, `S` a finite set of primes containing the odd prime `p`, and
`ρ : G_{K,S} → Out(Δ)` a continuous outer action on `Δ = GeomProP K F p`. Then every class of
`H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[T/q](1)))` is the edge class of a class of `H²(Π, M)₁`.

Proof sketch: by #760's `edge_surjective`, it suffices that
`H³(Π ⧸ incl(Δ), M^{incl(Δ)}) = 0`. Now `incl(Δ)` acts on `Γ/gammaLevel ρ q` through `T`, by
translation, so transitively. Hence `M^{incl(Δ)} = ℤ/p^m(χ)`, of odd order `p^m` with `p ∈ S`.
Moving along `Π ⧸ incl(Δ) ≅ G_{K,S}` (`toQuotientGeomKernel`), this is
`Standard.subsingleton_continuousCohomology_galS`. -/
theorem levelEdge_surjective (hF : IsCurveFunctionField K F) (hp : Odd p) (hpS : p ∈ S)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
    (m : ℕ) (w : LevelEdgeH p s χ q hρ hχ hq m) :
    ∃ z ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ q m) (geomKernel ρ),
      edge (levelEdgeCoeffs p s χ q m hρ hχ hq) z = w := by
  sorry

/-- **The edge map is onto with `ℤ_p` coefficients** (draft §5, splitglobal.tex l.124–129 and
l.164–168). In the setting of `levelEdge_surjective`, every compatible system of classes in
`H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[T/q](1)))` is the edge system of a class
`z ∈ H²(Π, ℤ_p[T/q](1))` of geometric degree zero. P3 (#708, l.355–357) uses this: "the middle
term over `L_j`, which the global degree-zero kernel surjects onto by the edge calculation".

Proof sketch: the fibres `E_m` of the edge map over `y_m` in `H²(Π, ℤ/p^m[T/q](1))₁` are
nonempty (`levelEdge_surjective`). They form an inverse system by `edge_coeffMap`. They are
finite, since `H²(Π, ℤ/p^m[T/q](1))` is finite by Hochschild–Serre, with `Δ` finitely
generated and `Standard.finite_continuousCohomology_galS`. So `lim E_m` is nonempty. A point of
it lifts to `H²(Π, ℤ_p[T/q](1))`, since the `lim¹` term only obstructs injectivity (continuous
cochains, J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976),
Proposition 2.2). The lift `z` has geometric degree zero, because its reductions do and
`H¹(Δ, ℤ/p^m[T/q](1))` is finite, so `lim¹` vanishes there. -/
theorem exists_levelEdgeMod_eq (hF : IsCurveFunctionField K F) (hp : Odd p) (hpS : p ∈ S)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
    (y : ∀ m, LevelEdgeH p s χ q hρ hχ hq m) (hy : y ∈ levelEdgeSystem p s χ q hρ hχ hq) :
    ∃ z : continuousCohomology 2 (levelRep p s χ q),
      ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0 ∧
        ∀ m, levelEdgeMod p s χ q hρ hχ hq m z = y m := by
  sorry

end Surjective

end SectionConjecture

end
