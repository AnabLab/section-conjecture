import SectionConjecture.PartI.MetroClassesMod
import SectionConjecture.Foundations.HochschildSerreCanonical

/-!
# The classes `c_{n,m}`

The Hochschild–Serre edge classes of draft §5 (splitglobal.tex l.160–168, "we can thus take
their canonical Hochschild–Serre edge classes"), at the finite levels `ℤ/p^m[T/q](1)` of
`MetroClassesMod.lean` (l.124–126), for step G3 (#704).

The coefficients and their transition maps are set up for any open subgroup `H ≤ Γ` of finite
index, so that they serve also for the local classes of l.174–183, with `Γ/H = T_{b,n}`. The
classes of `𝒞` use `H = gammaLevel ρ q`.

* `levelEdgeCoeffs`: the coefficients of the edge map at level `(H, m)`:
  `M = ℤ/p^m[Γ/H](1)` over `Π`, `N = incl(Δ)` and `V = H¹(N, M)`; `levelEdgeCoeffsCast` and
  `levelEdgeCoeffsPush` the morphisms of coefficients for `m ≤ m'` and for `H ≤ H'`.
* `metroClassMod`: the edge class of the reduction of the specialization `spec x c` of
  `c ∈ 𝒞 = H²(Π, Λ(1))`. It lies in `H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[T/q](1)))`.
* `reduceH_spec_mem_restrictionKernel`: for a centre-free `Δ`, the input lies in `H²(Π, M)₁`
  whenever `spec x c` has geometric degree zero (`resGeom_spec_eq_zero_geomProP` for
  `Δ = GeomProP K F p`).
* `metroClassMod_levelModCast`: the classes are compatible under the reductions
  `ℤ/p^{m'} → ℤ/p^m`.
* `metroClassMod_levelModPush`: the classes are compatible under the pushforwards
  `ℤ/p^m[T/q'](1) → ℤ/p^m[T/q](1)` for `q ∣ q'` (l.169–171).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section Coeffs

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}

omit [IsTopologicalGroup G] in
variable (ρ) in
theorem compactSpace_geomKernel : CompactSpace (geomKernel ρ) := by
  have h : IsCompact ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
    rw [MonoidHom.coe_range]
    exact isCompact_range (OuterPullback.continuous_incl ρ)
  exact isCompact_iff_compactSpace.mp h

variable (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (H : Subgroup (Gamma ρ)) (m : ℕ) [Finite (Gamma ρ ⧸ H)]

/-- **The Hochschild–Serre coefficients at level `(H, m)`**: `M = ℤ/p^m[Γ/H](1)` over `Π`,
`N = incl(Δ)` and `V = H¹(N, M)`. For `H = gammaLevel ρ q` this is `M = ℤ/p^m[T/q](1)`. -/
def levelEdgeCoeffs (hρ : Continuous ρ) (hχ : Continuous χ)
    (hH : IsOpen (H : Set (Gamma ρ))) :
    EdgeCoefficients (OuterPullback ρ) (geomKernel ρ) :=
  haveI := LevelMod.continuousSMul p s χ H m hρ hχ hH
  haveI := compactSpace_geomKernel ρ
  EdgeCoefficients.canonical (geomKernel ρ) (LevelMod p s χ H m)

end Coeffs

section Classes

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (q : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
  (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p])

/-- **The class `c_{n,m}`** (draft §5, splitglobal.tex l.160–168) for `q = p^n`: the
Hochschild–Serre edge class of the reduction mod `p^m` of the specialization `spec x c` of
`c ∈ 𝒞`, in `H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[T/q](1)))`. It is the edge class of l.166 when
`spec x c` has geometric degree zero (`reduceH_spec_mem_restrictionKernel`). -/
def metroClassMod (m : ℕ) (c : metroCohomology p s χ) :
    continuousCohomology 1 (ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
      (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).V) :=
  edge (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq)
    (reduceH p s χ (gammaLevel ρ q) m 2 (ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (spec p s χ q U hU x) 2 c))

omit [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- **The input of the edge map lies in `H²(Π, M)₁`** when `spec x c` has geometric degree zero
and `Δ` is centre-free. -/
theorem reduceH_spec_mem_restrictionKernel [T2Space (OuterPullback ρ)]
    (hc : Subgroup.center D = ⊥) (m : ℕ) (c : metroCohomology p s χ)
    (hgeo : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ q U hU x) 2 c) = 0) :
    reduceH p s χ (gammaLevel ρ q) m 2 (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (spec p s χ q U hU x) 2 c) ∈
      restrictionKernel (OuterPullback ρ) (LevelMod p s χ (gammaLevel ρ q) m) (geomKernel ρ) :=
  res_geomKernel_eq_zero ρ hc (levelModRep p s χ (gammaLevel ρ q) m) 2 _
    (map_incl_reduceH_eq_zero p s χ (gammaLevel ρ q) m 2 _ hgeo)

end Classes

section Compat

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (H : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ H)] (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
  {m m' : ℕ} (h : m ≤ m')

/-- `levelModCast` as a map of discrete `Π`-modules. -/
def levelModCastHom :
    LevelMod p s χ H m' →+[OuterPullback ρ] LevelMod p s χ H m where
  toFun φ := (levelModCast p s χ H h).hom φ
  map_zero' := map_zero (levelModCast p s χ H h).hom.toContinuousLinearMap
  map_add' := map_add (levelModCast p s χ H h).hom.toContinuousLinearMap
  map_smul' g φ := DFunLike.congr_fun ((levelModCast p s χ H h).hom.isIntertwining' g) φ

/-- The morphism of edge coefficients `(H, m') → (H, m)` induced by `levelModCast`. -/
def levelEdgeCoeffsCast :
    (levelEdgeCoeffs p s χ H m' hρ hχ hH).Hom (levelEdgeCoeffs p s χ H m hρ hχ hH) :=
  haveI := LevelMod.continuousSMul p s χ H m hρ hχ hH
  haveI := LevelMod.continuousSMul p s χ H m' hρ hχ hH
  haveI := compactSpace_geomKernel ρ
  EdgeCoefficients.canonicalHom (geomKernel ρ) (levelModCastHom p s χ H h)

end Compat

section CompatClasses

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (q : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
  (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p])

/-- **The classes `c_{n,m}` are compatible in `m`**: under `ℤ/p^{m'} → ℤ/p^m`, the class at
`m'` maps to the class at `m`, for a centre-free `Δ` and `spec x c` of geometric degree zero. -/
theorem metroClassMod_levelModCast (hc : Subgroup.center D = ⊥) {m m' : ℕ} (h : m ≤ m')
    (c : metroCohomology p s χ)
    (hgeo : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ q U hU x) 2 c) = 0) :
    TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap
          (levelEdgeCoeffsCast p s χ (gammaLevel ρ q) hρ hχ hq h).u.toIntLinearMap
          fun g v ↦ (levelEdgeCoeffsCast p s χ (gammaLevel ρ q) hρ hχ hq h).u_smul g v) 1
        (metroClassMod p s χ q hρ hχ hq U hU x m' c) =
      metroClassMod p s χ q hρ hχ hq U hU x m c := by
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
    have := compactSpace_geomKernel ρ
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have hx := reduceH_spec_mem_restrictionKernel p s χ q U hU x hc m' c hgeo
  exact (edge_coeffMap hN (levelEdgeCoeffsCast p s χ (gammaLevel ρ q) hρ hχ hq h) hx).symm.trans
    (congrArg _ (levelModCast_reduceH p s χ (gammaLevel ρ q) h 2 _))

end CompatClasses

section Push

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)
  {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)] [Finite (Gamma ρ ⧸ H')]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hH : IsOpen (H : Set (Gamma ρ)))
  (hH' : IsOpen (H' : Set (Gamma ρ)))

/-- `levelModPush` as a map of discrete `Π`-modules. -/
def levelModPushHom :
    LevelMod p s χ H m →+[OuterPullback ρ] LevelMod p s χ H' m where
  toFun φ := (levelModPush p s χ m h).hom φ
  map_zero' := map_zero (levelModPush p s χ m h).hom.toContinuousLinearMap
  map_add' := map_add (levelModPush p s χ m h).hom.toContinuousLinearMap
  map_smul' g φ := DFunLike.congr_fun ((levelModPush p s χ m h).hom.isIntertwining' g) φ

/-- The morphism of edge coefficients `(H, m) → (H', m)` induced by `levelModPush`. -/
def levelEdgeCoeffsPush :
    (levelEdgeCoeffs p s χ H m hρ hχ hH).Hom (levelEdgeCoeffs p s χ H' m hρ hχ hH') :=
  haveI := LevelMod.continuousSMul p s χ H m hρ hχ hH
  haveI := LevelMod.continuousSMul p s χ H' m hρ hχ hH'
  haveI := compactSpace_geomKernel ρ
  EdgeCoefficients.canonicalHom (geomKernel ρ) (levelModPushHom p s χ m h)

end Push

section PushClasses

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ) {q q' : ℕ}
  (h : q ∣ q') [Finite (Gamma ρ ⧸ gammaLevel ρ q')] [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
  (hq' : IsOpen (gammaLevel ρ q' : Set (Gamma ρ)))
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q')
  (x : Gamma ρ ⧸ gammaLevel ρ q' → ℤ_[p])

/-- **The classes `c_{n,m}` are compatible in `n`** (draft §5, splitglobal.tex l.169–171): the
pushforward `ℤ/p^m[T/q'](1) → ℤ/p^m[T/q](1)` maps the class of `x` at level `q'` to the class of
its pushforward `x ↦ Σ_fibres x` at level `q`, for a centre-free `Δ` and `spec x c` of geometric
degree zero. -/
theorem metroClassMod_levelModPush (hc : Subgroup.center D = ⊥) (c : metroCohomology p s χ)
    (hgeo : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ q' U hU x) 2 c) = 0) :
    TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap
          (levelEdgeCoeffsPush p s χ m (gammaLevel_le_of_dvd h) hρ hχ hq' hq).u.toIntLinearMap
          fun g v ↦
            (levelEdgeCoeffsPush p s χ m (gammaLevel_le_of_dvd h) hρ hχ hq' hq).u_smul g v) 1
        (metroClassMod p s χ q' hρ hχ hq' U hU x m c) =
      metroClassMod p s χ q hρ hχ hq U (hU.trans (gammaLevel_le_of_dvd h))
        ((gammaPush p (gammaLevel_le_of_dvd h)).hom.toContinuousLinearMap x) m c := by
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
    have := compactSpace_geomKernel ρ
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have hx := reduceH_spec_mem_restrictionKernel p s χ q' U hU x hc m c hgeo
  have hspec : ContinuousCohomology.map (ContinuousMonoidHom.id _) (levelPush p s χ h) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ q' U hU x) 2 c) =
      ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (spec p s χ q U (hU.trans (gammaLevel_le_of_dvd h))
          ((gammaPush p (gammaLevel_le_of_dvd h)).hom.toContinuousLinearMap x)) 2 c := by
    rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_id_comp]
    erw [spec_comp_levelPush]
  exact (edge_coeffMap hN (levelEdgeCoeffsPush p s χ m (gammaLevel_le_of_dvd h) hρ hχ hq' hq)
    hx).symm.trans (congrArg _
      ((levelModPush_reduceH p s χ m (gammaLevel_le_of_dvd h) 2 _).trans (congrArg _ hspec)))

end PushClasses

end SectionConjecture

end
