import SectionConjecture.PartI.MetroClassesLim

/-!
# Local edge classes of the restricted permutation modules

Draft §5, splitglobal.tex l.331–375 (the local group `Π_v` of P3 and Poitou–Tate on its middle
graded piece). The coefficients there are the restriction to `Π_v` of the global permutation
module `ℤ_p[Γ/P](1)`, not a permutation module of the local `Γ_v`. This file sets up their
finite levels and Hochschild–Serre edge classes, for a homomorphism `ιv : H → G`, such as the
decomposition map `G_k → G_{K,S}`, and the local group `Π_v = OuterPullback (ρ.comp ιv)`.

* `LocalLevelMod`: `ℤ/p^m[Γ/P](1)` as a discrete module of `Π_v`, through
  `OuterPullback.comap : Π_v → Π`. Its discrete representation is the restriction of
  `levelModRep` by definition (`res_levelModRep_eq`).
* `localReduceH`: reduction `Hⁿ(Π_v, ℤ_p[Γ/P](1)) → Hⁿ(Π_v, ℤ/p^m[Γ/P](1))`.
* `localLevelEdgeMod`: the edge class at level `m` in
  `H¹(Π_v ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))` of the reduction of a class of
  `H²(Π_v, ℤ_p[Γ/P](1))`, the local counterpart of `levelEdgeMod` (l.354–355, "the edge
  calculation").
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section LocalLevel

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ))
  (m : ℕ)

/-- **`ℤ/p^m[Γ/P](1)` as a module of the local group** `Π_v = OuterPullback (ρ.comp ιv)`
(draft §5, splitglobal.tex l.331–346): `LevelMod`, with `Π_v` acting through
`OuterPullback.comap : Π_v → Π` (`LocalLevelMod.instDistribMulAction`). -/
@[nolint unusedArguments]
def LocalLevelMod (_ιv : H →* G) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
    (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ)) (m : ℕ) : Type :=
  LevelMod p s χ P m

namespace LocalLevelMod

instance : AddCommGroup (LocalLevelMod ιv p s χ P m) :=
  inferInstanceAs (AddCommGroup (LevelMod p s χ P m))

instance : TopologicalSpace (LocalLevelMod ιv p s χ P m) := ⊥

instance : DiscreteTopology (LocalLevelMod ιv p s χ P m) := ⟨rfl⟩

instance instDistribMulAction :
    DistribMulAction (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m) :=
  DistribMulAction.compHom (LevelMod p s χ P m) (OuterPullback.comap ρ ιv)

end LocalLevelMod

omit [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- The discrete representation of `Π_v` on `LocalLevelMod` is the restriction of
`levelModRep` along `Π_v → Π`. -/
theorem res_levelModRep_eq :
    TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m) =
      ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m) :=
  rfl

/-- **`ℤ/p^m[Γ/P](1)` is a smooth `Π_v`-module**, for continuous `ρ`, `χ` and `ιv` and an open
subgroup `P` of finite index (`LevelMod.continuousSMul`). -/
theorem LocalLevelMod.continuousSMul (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)] (hιv : Continuous ιv) :
    ContinuousSMul (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m) := by
  have h := LevelMod.continuousSMul p s χ P m hρ hχ hP
  rw [continuousSMul_iff_stabilizer_isOpen] at h ⊢
  intro φ
  exact (h (φ : LevelMod p s χ P m)).preimage (OuterPullback.continuous_comap ρ ιv hιv)

/-- The coefficients of the local edge map at level `m`: `M = ℤ/p^m[Γ/P](1)` over `Π_v`,
`N = incl(Δ)` and `V = H¹(N, M)`, the local counterpart of `levelEdgeCoeffs`. -/
def localLevelEdgeCoeffs [CompactSpace D] (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)] (hιv : Continuous ιv) :
    EdgeCoefficients (OuterPullback (ρ.comp ιv)) (geomKernel (ρ.comp ιv)) :=
  haveI := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  haveI := compactSpace_geomKernel (ρ.comp ιv)
  EdgeCoefficients.canonical (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)

/-- **Reduction** `ℤ_p[Γ/P](1) → ℤ/p^m[Γ/P](1)` over `Π_v`: the restriction of `levelReduce`. -/
def localLevelReduce [Finite (Gamma ρ ⧸ P)] :
    TopRep.restrictScalarsInt.obj (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) ⟶
      TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m) :=
  (TopRep.resFunctor (OuterPullback.comap ρ ιv)).map (levelReduce p s χ P m)

/-- **Reduction on the cohomology of `Π_v`**
`Hⁿ(Π_v, ℤ_p[Γ/P](1)) → Hⁿ(Π_v, ℤ/p^m[Γ/P](1))`, the local counterpart of `reduceH`. -/
def localReduceH [Finite (Gamma ρ ⧸ P)] (n : ℕ)
    (c : continuousCohomology n (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))) :
    continuousCohomology n (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id _) (localLevelReduce ιv p s χ P m) n
    ((ContCohomology.restrictScalarsIntEquiv _ n).symm c)

/-- **The local edge class at level `m`** (draft §5, splitglobal.tex l.338–346 and l.354–355):
the Hochschild–Serre edge class in `H¹(Π_v ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))` of the
reduction mod `p^m` of `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))`. It is the edge class of the middle graded
piece when `Y` has geometric degree zero, and it vanishes exactly when the reduction of `Y` is
inflated from `Π_v ⧸ incl(Δ)` (`Foundations.HochschildSerre.edge_eq_zero_iff`). -/
def localLevelEdgeMod [CompactSpace D] [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))] (hρ : Continuous ρ)
    (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)]
    (hιv : Continuous ιv)
    (Y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))) :
    continuousCohomology 1
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V) :=
  edge (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) (localReduceH ιv p s χ P m 2 Y)

end LocalLevel

end SectionConjecture
