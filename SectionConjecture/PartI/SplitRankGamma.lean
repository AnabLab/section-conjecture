import SectionConjecture.PartI.SplitFactor
import SectionConjecture.PartI.SplitRankStatement
import SectionConjecture.PartI.DefectCounting

/-!
# Proposition 4.4 for `Γ`, `μ'` and `(L, W)` (step L3 of Theorem 5.1)

Draft §5, splitglobal.tex l.493–510: "Take `k = K_v`. Use `L, U, W` given at this place by
Section 4. Apply Proposition 4.4 to `μ'` of (eq:diffprod) and put `h₀ = ord_p μ'`. This gives `b₀`.
Fix any `b ≥ b₀` [...]. At every `n > b` we have the integral map
`L_n = p^{-h₀} τ_n π_{n,*} ρ_n(μ') : M_n → R_n` of rank at least `c₀ p^{cb+fn}` modulo `p` on
`M_n^new`, for some `c₀ > 0` independent of `b, n`."

Proposition 4.4 is proved in coordinates (`PartI.SplitRank.splitRank`): a group of affine matrices
over `ℤ_p` indexed by `Index r f`, a measure on it, and the maps `push`, `rho` and `tau` on the
coordinate levels. This file states it for the objects of the proof of Theorem 5.1: the group
`Γ = Gamma ρ`, a measure `μ ∈ Λ = Lam ρ p`, the levels `Γ/gammaLevel ρ (p^n) = T_n` and
`Γ_v/localLevel = T_{b,n}` for subgroups `W ≤ L ≤ T = Δ^ab` stable under `Γ_v`, the coefficient
map `localPush` (`π_{n,*}`, #893) and the action `lamAct` of `Λ`. The coordinates do not appear in
the statement: the map `τ` and the target `R_n` of layer.tex `eq:tausplit` are asserted to exist,
with the property that `splitfactor` (Lemma 5.4) asks of them, namely that `τ` kills `N_W`.

**The input.** Instead of a basis, the statement takes an identification `θ : T ≃ V` with a finite
free `ℤ_p`-module, carrying `L` and `W` to submodules `L'` and `W'`, with `V/L'` free of rank
`f ≥ 1`, `L'` of rank `r + 1`, and `W' ⊄ pL'`. The group `Γ` is compact, as in the proof of
Theorem 5.1 (P5). These are the fields `θ`, `mem_L`, `mem_W` of the local
comparison (`LocalLevelComparison`, #996/#1005), for `V = T_pJ(Ω)`, `L'` its connected part
(rank `2g − f`, cokernel free of rank `f`, the `p`-rank) and `W'` the `W` of Theorem 4.3
(`|W'/(W' ∩ pL')| = p^f`). The basis adapted to `(L, W)` (layer.tex: "choose a basis of `L` whose
first vector reduces into `W ∖ {0}`") is chosen in the proof.

**The output.** There are `b₀ ≥ 1` and `c₀ > 0` such that for `b₀ ≤ b < n` there are a linear map
`τ : ℤ_p[T_{b,n}] → R_n` with `τ ∘ N_W = 0` and `L_n : M_n → R_n` with `p^{h₀} L_n = τ π_{n,*} μ`,
`h₀ = ord_p μ`, whose rank modulo `p` on the new layer `M_n^new` is at least `c₀ p^{(r+1)b + fn}`.
Here `R_n = R p r f b n` is the target of Proposition 4.4, finite and free over `ℤ_p`. `b₀`, `c₀`
and `h₀` do not depend on `b` and `n`, as the proof of Theorem 5.1 needs (l.493–497, l.559–560).

* `Module.Free`, `Module.Finite` for `ℤ_p[ζ_{p^b}]`, hence for `R_n`.
* `gammaNewLayer`: `M_n^new ⊆ M_n = ℤ_p[T_n]`, the kernel of the pushforward to `T_{n-1}`.
* `splitRank_gamma` (`sorry`): Proposition 4.4 for `Γ`, `μ` and `(L, W)`.

Proof sketch of `splitRank_gamma`.
1. Choose a basis of `V` whose first `r + 1` vectors span `L'`, the first of them in `W'`: take
   `w ∈ W' ∖ pL'`, extend its image to a basis of `L'/pL'`, lift (Nakayama), and extend by a basis
   of the free module `V/L'`. This gives `V ≅ ℤ_p^{Index r f}`.
2. `θ` is a homeomorphism: it carries `p^n T` onto `p^n V`, `p^n T` is open (`hq`), and an open
   subgroup of the compact group `T` has finite index, hence contains some `p^n T`. Additive maps
   between finite free `ℤ_p`-modules are `ℤ_p`-linear, so `tateImage ρ` acts by matrices.
3. In these coordinates `Γ = T ⋊ tateImage ρ` is a group of affine matrices (`IsAffineGroup`),
   closed since `Γ` is compact, and `Γ ≅ Γ_coord` is a homeomorphism (a continuous bijection from
   a compact space). Hence `Λ` is identified with the integral measures on `Γ_coord`
   (`completedGroupAlgebra.map`), preserving `≠ 0` and `ord_p`.
4. Under this identification `Γ/gammaLevel ρ (p^n)` is the coordinate level `T_n`, `Γ_v/localLevel`
   is `SplitLevel p r f b n`, `lamAct` is `rho`, the pushforward to `T_{n-1}` is `down` (so
   `gammaNewLayer` is `newLayer`), and `localPush` is `push`.
5. Take `τ = tau` and `L_n = splitMap` in these coordinates. Then `p^{h₀} L_n = τ π_{n,*} μ` by
   `smul_primitivePart`, and `splitRank` gives the rank bound with `c₀ = 1/C`.
6. `τ ∘ N_W = 0`: the class of `y ∈ T_{b,n}` under the translations by `p^{b−1}W` is a union of
   lines `{y + j p^{b−1} e₁ : j < p}`, and `τ` sends the sum over such a line to
   `ζ^{y₁} Σ_j ζ^{j p^{b−1}} = 0`, since `ζ^{p^{b−1}}` is a primitive `p`-th root of unity
   (layer.tex: "the `p`-th roots of unity sum to zero").
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Module PartI

open scoped Semidirect Pointwise

namespace PartI.SplitRank

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_p[ζ_{p^b}]` is free over `ℤ_p`, with the power basis of the monic cyclotomic polynomial. -/
instance (b : ℕ) : Module.Free ℤ_[p] (Coeff p b) :=
  Module.Free.of_basis (AdjoinRoot.powerBasis' (Polynomial.cyclotomic.monic (p ^ b) ℤ_[p])).basis

/-- `ℤ_p[ζ_{p^b}]` is finite over `ℤ_p`. With the previous instance, the target
`R_n = R p r f b n` of Proposition 4.4 is finite and free over `ℤ_p`, as `splitfactor` and the
counting of Theorem 5.1 (F0) require. -/
instance (b : ℕ) : Module.Finite ℤ_[p] (Coeff p b) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis' (Polynomial.cyclotomic.monic (p ^ b) ℤ_[p])).basis

end PartI.SplitRank

section NewLayer

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (ρ : G →* ContinuousOut D) (p : ℕ) [Fact p.Prime]

/-- **The new layer `M_n^new`** of `M_n = ℤ_p[T_n]` (draft §5, splitglobal.tex l.455,
`Section sec:metrorank`): the kernel of the pushforward `ℤ_p[T/p^n] → ℤ_p[T/p^{n-1}]`. For
`n = 0` it is `0`. -/
def gammaNewLayer (n : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] :
    Submodule ℤ_[p] (Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) :=
  LinearMap.ker (gammaPush p (gammaLevel_le_of_dvd (ρ := ρ)
    (pow_dvd_pow p (Nat.sub_le n 1)))).hom.toContinuousLinearMap.toLinearMap

end NewLayer

section SplitRank

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {ι : H →* G} (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

/-- **Proposition 4.4 for `Γ`, `μ` and `(L, W)`** (draft §5, splitglobal.tex l.493–510; draft §4,
`prop:splitrank` and layer.tex `eq:tausplit`). Let `Γ = Gamma ρ` be compact with `T/p^n` open,
`Γ_v` the group of `ρ ∘ ι`, and `W ≤ L ≤ T` stable under `Γ_v`. Let `θ : T ≃ V` be an
identification with a finite free `ℤ_p`-module carrying `L` and `W` to `L'` and `W'`, where `L'`
has rank `r + 1`, `V/L'` is free of rank `f ≥ 1`, and `W' ⊄ pL'`. Let `μ ∈ Λ` be nonzero and
`h₀ = ord_p μ`. Then there are `b₀ ≥ 1` and `c₀ > 0` such that for all `b₀ ≤ b < n` there are
linear maps
`τ : ℤ_p[T_{b,n}] → R_n` and `L_n : ℤ_p[T_n] → R_n` to the target `R_n = R p r f b n` of
Proposition 4.4 with
* `τ ∘ N_W = 0`, where `N_W` is the pushforward to `T/(p^{b-1}W + p^bL + p^nT)` followed by the
  pullback (the hypothesis `hτ` of `splitfactor`);
* `p^{h₀} L_n = τ ∘ π_{n,*} ∘ μ`, the draft's `L_n = p^{-h₀} τ_n π_{n,*} ρ_n(μ)`;
* the rank of `L_n` modulo `p` on `M_n^new` is at least `c₀ p^{(r+1)b + fn}`.

In the proof of Theorem 5.1, `μ = μ'`, `r + 1 = 2g − f` and `f` is the `p`-rank. See the module
docstring for the proof. -/
theorem splitRank_gamma [CompactSpace (Gamma ρ)]
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
    [∀ n : ℕ, Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))]
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))
    {L W : Subgroup (TopologicalAbelianization D)} (hL : IsImageStable (ρ.comp ι) L)
    (hW : IsImageStable (ρ.comp ι) W) (hWL : W ≤ L)
    [∀ b n : ℕ, Finite (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n)]
    [∀ b n : ℕ, Finite (Gamma (ρ.comp ι) ⧸
      gammaSubgroup (ρ.comp ι) (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
    {V : Type} [AddCommGroup V] [Module ℤ_[p] V] [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    (θ : Additive (TopologicalAbelianization D) ≃+ V) {L' W' : Submodule ℤ_[p] V}
    (hθL : ∀ t, t ∈ L ↔ θ (Additive.ofMul t) ∈ L')
    (hθW : ∀ t, t ∈ W ↔ θ (Additive.ofMul t) ∈ W')
    [Module.IsTorsionFree ℤ_[p] (V ⧸ L')] {r f : ℕ} (hr : finrank ℤ_[p] L' = r + 1)
    (hf : finrank ℤ_[p] (V ⧸ L') = f) (hf1 : 1 ≤ f) (hW' : ¬ W' ≤ (p : ℤ_[p]) • L')
    (μ : Lam ρ p) (hμ : μ ≠ 0) :
    ∃ (b₀ : ℕ) (c₀ : ℝ), 1 ≤ b₀ ∧ 0 < c₀ ∧ ∀ b n : ℕ, b₀ ≤ b → b < n →
      ∃ (τ : (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n → ℤ_[p]) →ₗ[ℤ_[p]]
          SplitRank.R p r f b n)
        (Ln : (Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) →ₗ[ℤ_[p]] SplitRank.R p r f b n),
        (∀ y, τ ((gammaPull p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
            (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap
          ((gammaPush p (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
            (bnSubgroup_le_bnwSubgroup L W b n))).hom.toContinuousLinearMap y)) = 0) ∧
        (∀ (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
          (x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]),
          (p : ℤ_[p]) ^ IntegralMeasure.padicOrder μ hμ • Ln x =
            τ ((localPush hι s χ hL b n).hom.toContinuousLinearMap (lamAct p U hU μ x))) ∧
        c₀ * (p : ℝ) ^ ((r + 1) * b + f * n) ≤
          (finrank (ZMod p)
            (reductionSpan ((modPReduction p (SplitRank.R p r f b n)).comp Ln)
              (gammaNewLayer ρ p n)) : ℝ) := by
  sorry

end SplitRank

end SectionConjecture

end
