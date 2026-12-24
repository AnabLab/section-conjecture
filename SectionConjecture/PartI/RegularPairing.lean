import SectionConjecture.PartI.GlobalImage
import SectionConjecture.PartI.LocalGamma
import SectionConjecture.PartI.MetroClassesLocal
import SectionConjecture.PartI.RegularPairingCore

/-!
# The nonzero regular pairing (P4)

Step P4 of the proof of Theorem 5.1 (#709), draft §5, splitglobal.tex l.378–410: "local
perfection gives a global class `c ∈ 𝒞` and a local class in `H²(Π_v, Λ(1))` with nonzero
specialized pairing at some large `j`. We can require the local class to come from
`H²(Π_v, Λ_v(1))`, allowing a right translation on `c`. […] We have therefore found
`d ∈ H²(Π_v, Λ_v(1))`, `c ∈ H²(Π, Λ(1))` with nonzero regular pairing at the chosen level."

For `ρ_v = ρ ∘ ι` with `ι = localGalHom : G_k → G_{K,S}`, the local group is
`Γ_v = Gamma ρ_v`, with `gammaComap ρ ι : Γ_v → Γ`, and `Λ_v(1) = lambdaRep p s_v χ_v` for the
splitting `s_v = s.comap ι` obtained from `s` by pullback. This file uses the layer shared with
L5 (#718) in `LocalGamma.lean` (`gammaComap`, `AbelianSplitting.comap`, `intTwistRep`,
`dotLevel`).

* `localSplitting S p k ι s = s.comap (localGalHom S k ι) _`: the splitting `s_v` of `Π_v`.
* `localToGlobalHom_eq_comapHom`: P3's `localToGlobalHom` is `OuterPullback.comapHom`.
* `regPair U d c ∈ H⁴(Π_v, ℤ_p(2))`: the regular pairing at level `U`, the cup product for
  `dotLevel … U 1`, `(φ, ψ) ↦ Σ_α φ(α) ψ(α)`, of the regular specializations of `d` and of the
  restriction of `c` to `Π_v`. `dotLevel … U 1` is the coefficient at the identity of the rule
  `(δ_α, δ_β) ↦ δ_{α⁻¹β}` of l.414–418.
* `exists_regPair_ne_zero`: `eq:pair`, as a trace `H⁴(Π_v, ℤ_p(2)) → ℤ_p` that is nonzero on a
  regular pairing. The argument is in `RegularPairingCore.lean`: the regular pairing becomes the
  rational regular pairing over `ℚ_p` (`cohomologySpecialization_cup_specH`), which is nonzero
  (`exists_ratRegPair_ne_zero`), and `H⁴(Π_v, ℤ_p(2))` is finitely generated.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti

open scoped Semidirect

section Pairing

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- The map `G_k → G_{K,S}` along which the local outer action is pulled back. -/
abbrev localGalHom : Field.absoluteGaloisGroup k →* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
  (galSHom S).comp (Standard.decompHom ι).toMonoidHom

omit [NumberField K] [CharZero F] in
/-- `localGalHom` is continuous. -/
theorem continuous_localGalHom : Continuous (localGalHom S k ι) :=
  (Standard.galSMk (S : Set ℕ)).continuous.comp (Standard.decompHom ι).continuous

omit [NumberField K] [CharZero F] [Fact (Nat.Prime p)] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] in
/-- P3's `localToGlobalHom` is the map `OuterPullback.comapHom` of the shared layer. -/
theorem localToGlobalHom_eq_comapHom :
    localToGlobalHom S p k ι (ρ := ρ) =
      OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :=
  rfl

variable (s : AbelianSplitting ρ) (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)

/-- **The splitting `s_v` of `Π_v`**: the pullback of `s` along `localGalHom`. -/
abbrev localSplitting : AbelianSplitting (ρ.comp (localGalHom S k ι)) :=
  s.comap (localGalHom S k ι) (continuous_localGalHom S k ι)

variable [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
    Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)]

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

open scoped Classical in
/-- The regular specialization of `d ∈ H²(Π_v, Λ_v(1))` at level `U`, in
`H²(Π_v, ℤ_p[Γ_v/U_v](1))`: specialization at the basis vector `Pi.single 1 1` of the origin,
i.e. `δ_γ ↦ δ_{γU_v}`. -/
def regSpecLocal (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))) :
    continuousCohomology 2 (twistPermRep p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
      (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (specH p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
      (gammaComapONS ρ (localGalHom S k ι) U) le_rfl (Pi.single 1 1)) 2 d

open scoped Classical in
/-- The restriction to `Π_v` of the regular specialization of `c ∈ H²(Π, Λ(1))` at level `U`
(at `Pi.single 1 1`, i.e. `δ_γ ↦ δ_{γU}`), in `H²(Π_v, ℤ_p[Γ/U](1))`. -/
def regSpecGlobal (U : OpenNormalSubgroup (Gamma ρ)) (c : metroCohomology p s χ) :
    continuousCohomology 2 (TopRep.res
      (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
        OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
      (twistPermRep p s χ U.toSubgroup)) :=
  ContinuousCohomology.map
    (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι)) (𝟙 _) 2
    (ContinuousCohomology.map (ContinuousMonoidHom.id _)
      (specH p s χ (H := U.toSubgroup) U le_rfl (Pi.single 1 1)) 2 c)

/-- **The regular pairing at level `U`** (draft §5, splitglobal.tex l.380–410): the cup product,
for the dot pairing `dotLevel … U 1`, `(φ, ψ) ↦ Σ_α φ(α) ψ(α)`, of the regular specialization of
`d ∈ H²(Π_v, Λ_v(1))` to `ℤ_p[Γ_v/U_v](1)` and the restriction to `Π_v` of the regular
specialization of `c ∈ H²(Π, Λ(1))` to `ℤ_p[Γ/U](1)`, in `H⁴(Π_v, ℤ_p(2))`. -/
def regPair (U : OpenNormalSubgroup (Gamma ρ))
    (d : metroCohomology p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι)))
    (c : metroCohomology p s χ) :
    continuousCohomology (2 + 2)
      (intTwistRep (ρ.comp (localGalHom S k ι)) p (χ.comp (localGalHom S k ι)) 2) :=
  (dotLevel (localGalHom S k ι) (continuous_localGalHom S k ι) p s χ U 1).cup 2 2
    (regSpecLocal S p k ι s χ U d) (regSpecGlobal S p k ι s χ U c)

/-- **`eq:pair`: a nonzero regular pairing** (draft §5, splitglobal.tex l.378–410). In the
setting of P3 (`globalImage_finrank_ge`), for a curve of genus `g ≥ 2`, there are an open normal
`U ≤ Γ`, `c ∈ 𝒞 = H²(Π, Λ(1))`, `d ∈ H²(Π_v, Λ_v(1))` and a trace
`tr : H⁴(Π_v, ℤ_p(2)) → ℤ_p` that does not vanish on their regular pairing at level `U`. As
`H⁴(Π_v, ℤ_p(2)) ≅ ℤ_p` ("the trace exists also over `ℤ_p`", l.330–333: by Hochschild–Serre
for `Δ → Π_v → G_k` it is `H²(G_k, H²(Δ, ℤ_p(2))) = H²(G_k, ℤ_p(1))`), this says that the
regular pairing is nonzero.

Proof sketch (l.378–406). Take `U = P_j` for a uniform open normal `P = p^u T ⋊ H` (l.297–311).
By P3 the global image in `H²(Π_v, ℚ_p[Γ/P_j](1))` has dimension at least
`(g − 1)[K_v : ℚ_p] d_j` with `d_j = [Γ : P_j]` (`eq:index`), and the pairing there is perfect
(P2). By Lemma `lem:approx` with `V = ℤ_p(1)` (#589), globally and locally, the images of
`H²(Π, Λ(1))` and `H²(Π_v, Λ(1))` have codimension `o(d_j)`, so for `j` large some `c` and some
`d' ∈ H²(Π_v, Λ(1))` pair nontrivially. Writing `Γ` as the union of the clopen inverse images
`Γ_v t U` of the `Γ_v`-orbits on `Γ/U`, with a continuous choice of representatives, the
specialization of `d'` is a sum of specializations of classes in `H²(Π_v, Λ_v(1))` followed by
right translations (l.386–404); one term pairs nontrivially, and its right translation moves to
`c` by invariance of the dot product. -/
theorem exists_regPair_ne_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤) :
    ∃ (U : OpenNormalSubgroup (Gamma ρ)) (c : metroCohomology p s χ)
      (d : metroCohomology p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι)))
      (tr : continuousCohomology (2 + 2)
        (intTwistRep (ρ.comp (localGalHom S k ι)) p (χ.comp (localGalHom S k ι)) 2) →ₗ[ℤ_[p]]
          ℤ_[p]),
      tr (regPair S p k ι s χ U d c) ≠ 0 := by
  obtain ⟨U, c, d, h⟩ := exists_ratRegPair_ne_zero S p k ι s χ hF hg hp hpS hρ hχ hπ hcyc hk
  have hv := continuous_localGalHom (K := K) (F := F) S k ι
  have hD := isTopologicallyFinitelyGenerated_geomProP_of_curve (K := K) (F := F) p hF
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have hρv : Continuous (ρ.comp (localGalHom (K := K) (F := F) S k ι)) := hρ.comp hv
  have := OuterPullback.compactSpace (ρ.comp (localGalHom (K := K) (F := F) S k ι)) hD hρv
  have := OuterPullback.t2Space (ρ.comp (localGalHom (K := K) (F := F) S k ι)) hD
  have := OuterPullback.totallyDisconnectedSpace (ρ.comp (localGalHom (K := K) (F := F) S k ι)) hD
  have hψ : Continuous (((χ.comp (localGalHom (K := K) (F := F) S k ι)) ^ 2).comp
      (OuterPullback.proj (ρ.comp (localGalHom (K := K) (F := F) S k ι)))) :=
    (((hχ.comp hv).pow 2).comp (OuterPullback.continuous_proj _)).congr fun _ ↦ rfl
  have hfin := Standard.finite_continuousCohomology_twistRep p
    (Standard.hasFinitePCohomology_outerPullback_local
      (ρ := ρ.comp (localGalHom (K := K) (F := F) S k ι)) p k hF hg hρv) _ hψ (2 + 2)
  obtain ⟨tr, htr⟩ := exists_linearMap_ne_zero_of_semilinear p
    (PartI.cohomologySpecialization (ratTwistCLM (ρ := ρ) (localGalHom (K := K) (F := F) S k ι) p χ)
      (ratTwistCLM_equivariant (localGalHom (K := K) (F := F) S k ι) p χ) (2 + 2))
    (regPair S p k ι s χ U d c)
    ((cohomologySpecialization_cup_specH (localGalHom (K := K) (F := F) S k ι) hv p s χ U d
      c).trans_ne h)
  exact ⟨U, c, d, tr, htr⟩

end Pairing

end SectionConjecture

end
