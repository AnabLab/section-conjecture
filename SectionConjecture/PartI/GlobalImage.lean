import SectionConjecture.PartI.LocalPairing

/-!
# The global image in the local group (P3)

Step P3 of the proof of Theorem 5.1 (#708), draft §5, splitglobal.tex l.348–376: "The global
image in this local group has dimension at least `dim(J_n)[L_j:K][K_v:ℚ_p]`,
`dim(J_n) = 1 + (g−1)p^{2gn}`."

The local group is `H²(Π_v, ℚ_p[Γ/P](1))` of P2 (`LocalPairing.lean`, #707), for
`P = T^{p^n} ⋊ H` with `H` an open subgroup of the image `G = im(G_K → Aut T)`. Here
`Γ/P = T_n × G/H`, and `L = L_j` is the field cut out by the preimage of `H` in `G_K`, so
`[L : K] = [G : H]` (l.304–318).

* `gammaLevelImage ρ q H = T^q ⋊ H`: the subgroup `P` of l.308–311 for `q = p^n`.
* `localToGlobalHom`: the map `Π_v → Π` as a continuous homomorphism, for `G = G_{K,S}`.
* `globalImage_finrank_ge` (`sorry`): the bound `eq:pt` for the image of the restriction
  `H²(Π, ℚ_p[Γ/P](1)) → H²(Π_v, ℚ_p[Γ/P](1))`, at a place `v ∣ p` given by an embedding
  `ι : K̄ → k̄` into a completion `k = K_v`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti

open scoped Semidirect

section Level

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] (ρ : G →* ContinuousOut D)

/-- **`T^q ⋊ H ≤ Γ`** for a subgroup `H` of the image `G = im(G → Aut T)`: the elements of
`Γ = T ⋊ G` with translation part in `T^q` and linear part in `H` (draft §5, splitglobal.tex
l.308–318, the subgroup `P_j = p^{u+j} T ⋊ H^{p^j}` for `q = p^{u+j}`). Then
`Γ/(T^q ⋊ H) = T/q × G/H`, with the affine action on the first factor. -/
def gammaLevelImage (q : ℕ) (H : Subgroup (tateImage ρ)) : Subgroup (Gamma ρ) :=
  gammaLevel ρ q ⊓ H.comap SemidirectProduct.rightHom

end Level

section GlobalImage

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- The quotient map `G_K → G_{K,S}` as a homomorphism, the `π` of P2 for `G = G_{K,S}`. -/
abbrev galSHom : GK K F →* PartI.GalS K (Kbar K F) (S : Set ℕ) :=
  (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom

/-- **The map `Π_v → Π`** (`localToGlobal` of P2) for `G = G_{K,S}`, as a continuous
homomorphism. -/
def localToGlobalHom :
    OuterPullback (localOuter p (galSHom S) k ι (ρ := ρ)) →ₜ* OuterPullback ρ where
  toMonoidHom := localToGlobal (ρ := ρ) p (galSHom S) k ι
  continuous_toFun := OuterPullback.continuous_comap _ _
    ((Standard.galSMk (S : Set ℕ)).continuous.comp (Standard.decompHom ι).continuous)

variable {S p k ι} in
/-- **Localization** `Hᵐ(Π, M) → Hᵐ(Π_v, M)`: restriction along `Π_v → Π`. -/
abbrev locH (M : TopRep ℚ_[p] (OuterPullback ρ)) (m : ℕ) :
    continuousCohomology m M ⟶
      continuousCohomology m (TopRep.res (localToGlobalHom S p k ι (ρ := ρ)).toMonoidHom M) :=
  ContinuousCohomology.map (localToGlobalHom S p k ι) (𝟙 _) m

/-- **The lower bound `eq:pt` for the global image** (draft §5, splitglobal.tex l.348–376). Let
`K` be a number field, `F/K` the function field of a curve of genus `g ≥ 1`, `S` a finite set of
primes containing the odd prime `p`, and `ρ : G_{K,S} → Out(Δ)` a continuous outer action on
`Δ = GeomProP K F p` through which the outer action of `π₁(X)` descends, with `χ` the
cyclotomic character. Let `k = K_v` be the completion at a place `v ∣ p`, given by `K → k`
with `k = ℚ_p · K`, and `ι : K̄ → k̄` an embedding. Let `H ≤ G = im(G_{K,S} → Aut T)` be open and
`P = T^{p^n} ⋊ H`, so that `[L : K] = [G : H]` for the field `L` cut out by `H`. Then the image of
the restriction `H²(Π, ℚ_p[Γ/P](1)) → H²(Π_v, ℚ_p[Γ/P](1))` has dimension at least
`dim(J_n) [L : K] [K_v : ℚ_p]`, with `dim(J_n) = 1 + (g−1)p^{2gn}` (Hurwitz).

Proof sketch (l.355–376). By Shapiro, `H²(Π, ℚ_p[Γ/P](1))` is computed over `L` with the twisted
permutation coefficients of `C_n`, and the local group is the sum over the places `w ∣ v` of `L`.
The global classes of geometric degree zero surject onto the middle term
`H¹(G_{L,S}, V_p J_n)` (`exists_levelEdgeMod_eq`, G3), and restriction is compatible with the
edge maps. By Poitou–Tate duality and the Weil self-duality of `V_p J_n`, the image of
`H¹(G_{L,S}, V_p J_n)` in `⊕_{w ∈ S} H¹(L_w, V_p J_n)` is its own annihilator, so its projection
to the places over `v` contains its own annihilator. There
`dim H¹(L_w, V_p J_n) = 2 dim(J_n) [L_w : ℚ_p]` by the local Euler characteristic formula
(#609), since `H⁰` and `H²` vanish. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number
Fields*, 2nd ed., Springer, 2008, Theorem 8.6.10 and Theorem 7.3.1; J. S. Milne, *Arithmetic
Duality Theorems*, 2nd ed., 2006, Chapter I, Theorem 4.10. -/
theorem globalImage_finrank_ge (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (n : ℕ) (H : Subgroup (tateImage ρ)) (hH : IsOpen (H : Set (tateImage ρ)))
    (hP : IsOpen (gammaLevelImage ρ (p ^ n) H : Set (Gamma ρ)))
    [Finite (Gamma ρ ⧸ gammaLevelImage ρ (p ^ n) H)] :
    (1 + (genus K F - 1) * p ^ (2 * genus K F * n)) * H.index * Module.finrank ℚ_[p] k ≤
      Module.finrank ℚ_[p] (LinearMap.range
        (locH (S := S) (k := k) (ι := ι) (ratPermRep p s χ (gammaLevelImage ρ (p ^ n) H))
          2).hom.toLinearMap) := by
  sorry

end GlobalImage

end SectionConjecture

end
