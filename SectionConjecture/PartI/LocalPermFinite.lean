import SectionConjecture.PartI.LocalPairing
import SectionConjecture.Standard.PadicCohomologyFinite

/-!
# The integral cohomology of `Π_v` with coefficients in `ℤ_p[Γ/P](1)` is finitely generated

Draft §5, splitglobal.tex l.338–346: for the local group `Π_v` of `LocalPairing.lean` and an open
subgroup `P ≤ Γ` of finite index, `Hⁱ(Π_v, ℤ_p[Γ/P](1))` is a finitely generated `ℤ_p`-module
(`finite_continuousCohomology_localTwistPermRep`). This is
`Standard.PadicCochains.finite_continuousCohomology_of_isPadicTop` for the module `ℤ_p^{Γ/P}`:
its orbit maps are continuous (`continuous_localTwistPermRep_apply`), and the cohomology of `Π_v`
with finite coefficients is finite (`finite_continuousCohomology_local`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

section LocalPerm

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (π : GK K F →* G) (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **The orbit maps of `ℤ_p[Γ/P](1)` as a representation of `Π_v` are continuous**, for a
topologically finitely generated `Δ`, continuous `ρ`, `χ` and `π` and an open subgroup `P ≤ Γ`:
`g` acts on `φ : Γ/P → ℤ_p` by `x ↦ χ(g) φ(g⁻¹ x)`, `χ` is continuous and `Γ/P` is discrete. -/
theorem continuous_localTwistPermRep_apply
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ)
    (hχ : Continuous χ) (hπc : Continuous π) (P : Subgroup (Gamma ρ))
    (hP : IsOpen (P : Set (Gamma ρ)))
    (v : (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (twistPermRep p s χ P)).V) :
    Continuous fun g ↦
      (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (twistPermRep p s χ P)).ρ g v := by
  have := isTopologicalGroup_gamma ρ hD
  have : DiscreteTopology (Gamma ρ ⧸ P) := QuotientGroup.discreteTopology hP
  have hL : Continuous (localToGlobal (ρ := ρ) p π k ι) :=
    OuterPullback.continuous_comap _ _ (hπc.comp (Standard.decompHom ι).continuous)
  have hγ := AbelianSplitting.continuous_toGammaHom ρ s hρ
  have hv : Continuous (v : Gamma ρ ⧸ P → ℤ_[p]) := continuous_of_discreteTopology
  change Continuous fun g ↦ fun x : Gamma ρ ⧸ P ↦
    ((χ (OuterPullback.proj ρ (localToGlobal (ρ := ρ) p π k ι g)) : ℤ_[p]ˣ) : ℤ_[p]) *
      (v : Gamma ρ ⧸ P → ℤ_[p])
        ((AbelianSplitting.toGammaHom ρ s (localToGlobal (ρ := ρ) p π k ι g))⁻¹ • x)
  exact continuous_pi fun x ↦
    (Units.continuous_val.comp (hχ.comp ((OuterPullback.continuous_proj ρ).comp hL))).mul
      (hv.comp ((continuous_inv.comp (hγ.comp hL)).smul continuous_const))

/-- **`Hⁱ(Π_v, ℤ_p[Γ/P](1))` is a finitely generated `ℤ_p`-module** (draft §5, splitglobal.tex
l.338–346), for `k` a finite extension of `ℚ_p`, continuous `ρ`, `χ` and `π` and an open subgroup
`P ≤ Γ` of finite index. `Π_v` is profinite, its cohomology with finite coefficients is finite
(`finite_continuousCohomology_local`: Hochschild–Serre for `incl(Δ) ⊆ Π_v`), and
`ℤ_p[Γ/P](1) = ℤ_p^{Γ/P}` has the `p`-adic topology, so
`Standard.PadicCochains.finite_continuousCohomology_of_isPadicTop` applies (J. Tate, *Relations
between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), Proposition 2.2). -/
theorem finite_continuousCohomology_localTwistPermRep [CharZero K]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField K F)
    (hρ : Continuous ρ) (hχ : Continuous χ) (hπc : Continuous π) (P : Subgroup (Gamma ρ))
    (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)] (i : ℕ) :
    Module.Finite ℤ_[p] (continuousCohomology i
      (TopRep.res (localToGlobal (ρ := ρ) p π k ι) (twistPermRep p s χ P))) := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have hloc : Continuous (localOuter p π k ι (ρ := ρ)) :=
    hρ.comp (hπc.comp (Standard.decompHom ι).continuous)
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD hloc
  have := OuterPullback.t2Space (localOuter p π k ι (ρ := ρ)) hD
  have := OuterPullback.totallyDisconnectedSpace (localOuter p π k ι (ρ := ρ)) hD
  exact PadicCochains.finite_continuousCohomology_of_isPadicTop _
    (PadicCochains.isPadicTop_pi (Gamma ρ ⧸ P))
    (continuous_localTwistPermRep_apply p s χ π k ι hD hρ hχ hπc P hP)
    (PadicCochains.finite_quotient_pi (Gamma ρ ⧸ P)) i
    fun M hM _ ↦ finite_continuousCohomology_local p hF M hM i

end LocalPerm

end SectionConjecture
