import SectionConjecture.PartI.SplitFactor
import SectionConjecture.PartI.SplitRankStatement
import SectionConjecture.PartI.DefectCounting
import SectionConjecture.PartI.GammaCoordinates
import SectionConjecture.PartI.SplitRankTau
import SectionConjecture.Foundations.AdaptedBasis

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
* `splitRank_gamma`: Proposition 4.4 for `Γ`, `μ` and `(L, W)`, proved from `splitRank`.

**The proof** (steps A–F of #1024).
* A. A basis of `V` whose first `r + 1` vectors span `L'`, the first of them `w ∈ W' ∖ pL'`
  (`Foundations.exists_basis_adapted`). With `θ` it gives coordinates `c : T ≃ ℤ_p^{Index r f}`
  in which `L` is the span of the first `r + 1` vectors.
* B–D (`PartI/GammaCoordinates.lean`). `Γ ≅ Γ_coord` is a homeomorphism onto a group of affine
  matrices with closed linear part; `Λ → ℤ_p[[Γ_coord]]` keeps primitive measures primitive; the
  levels `T_n`, `T_{b,n}` are the coordinate ones, and under these identifications `lamAct` is
  `rho`, the pushforward to `T_{n-1}` is `down` (so `gammaNewLayer` is `newLayer`), and
  `localPush` is `push` (`localPush_apply`, `funFinsupp_comp_gammaQuotMap`).
* E. `τ ∘ N_W = 0`: the fibres of `T_{b,n} → T/(p^{b−1}W + p^bL + p^nT)` are stable under the
  translations by `j p^{b−1} w`, `j < p`, and `τ` kills such a set (`sum_tau_eq_zero`): `p` times
  the sum is the sum of the line sums `ζ^{y₁} Σ_j ζ^{j p^{b−1}} = 0` (`SplitRank.tau_sum_line`;
  layer.tex: "the `p`-th roots of unity sum to zero"), and `R_n` is torsion free.
* F. Take `τ = tau` and `L_n = splitMap` of `ν`, the image of the primitive part of `μ`. Then
  `p^{h₀} L_n = τ π_{n,*} μ` by `smul_primitivePart`, and `splitRank` gives the rank bound with
  `c₀ = 1/C` (`reductionSpan_eq_newRank`).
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

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The coefficient map `π_{n,*}` on functions: pull back along `T_n(Γ_v) → T_n(Γ)` and push
forward to `T_{b,n}`. -/
theorem localPush_apply {L : Subgroup (TopologicalAbelianization D)}
    (hL : IsImageStable (ρ.comp ι) L) (b n : ℕ)
    [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) (p ^ n))]
    (ψ : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) :
    (localPush hι s χ hL b n).hom.toContinuousLinearMap ψ =
      (gammaPush p (gammaLevel_le_localLevel hL b n)).hom.toContinuousLinearMap
        (ψ ∘ gammaQuotMap ι (p ^ n)) :=
  rfl

variable {p} in
omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- Functions on `T_n` for `Γ` and for `Γ_v` have the same coordinates. -/
theorem funFinsupp_comp_gammaQuotMap {ι' : Type} [Fintype ι']
    (c : Additive (TopologicalAbelianization D) ≃+ (ι' → ℤ_[p])) (n : ℕ)
    (ψ : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) :
    GammaCoordinates.funFinsupp (GammaCoordinates.levelEquiv (ρ := ρ.comp ι) c n)
        (ψ ∘ gammaQuotMap ι (p ^ n)) =
      GammaCoordinates.funFinsupp (GammaCoordinates.levelEquiv (ρ := ρ) c n) ψ := by
  ext x
  simp only [GammaCoordinates.funFinsupp_apply, Function.comp_apply]
  congr 1
  apply (GammaCoordinates.levelEquiv (ρ := ρ) c n).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨z, rfl⟩ := (GammaCoordinates.levelEquiv (ρ := ρ.comp ι) c n).surjective x
  rw [Equiv.symm_apply_apply]
  induction z using QuotientGroup.induction_on with
  | H γ => rfl

variable {p} in
/-- The rank of `L_n` modulo `p` on the new layer, as the dimension of the span of the reductions
(the form used by the counting of Theorem 5.1, F0). -/
theorem reductionSpan_eq_newRank {k f b n : ℕ}
    (L : SplitRank.M p (SplitRank.Index k f) n →ₗ[ℤ_[p]] SplitRank.R p k f b n) :
    finrank (ZMod p) (reductionSpan ((modPReduction p (SplitRank.R p k f b n)).comp L)
      (SplitRank.newLayer p (SplitRank.Index k f) n)) = SplitRank.newRank L := by
  rw [reductionSpan, Set.image_eq_range]
  rfl

variable {p} in
/-- **Step E on the group side.** If a set `C ⊆ T_{b,n}` is stable under the translations by
`j p^{b-1} e₁`, then `τ` kills the sum of its point masses: `p` times the sum is the sum over `C`
of the sums over the lines `{y + j p^{b-1} e₁ : j < p}`, which vanish (`tau_sum_line`), and
`R_n` is torsion free. -/
theorem sum_tau_eq_zero {r f b n : ℕ} (hb : 1 ≤ b) {Q : Type*}
    (β : Q ≃ SplitRank.SplitLevel p r f b n) (C : Finset Q) (δ : ℕ → Q ≃ Q)
    (hδC : ∀ j z, z ∈ C ↔ δ j z ∈ C)
    (hδβ : ∀ j z, β (δ j z) = ((β z).1 + ((j * p ^ (b - 1) : ℕ) : ZMod (p ^ b)), (β z).2)) :
    ∑ z ∈ C, SplitRank.tau p r f b n (Finsupp.single (β z) 1) = 0 := by
  set S := ∑ z ∈ C, SplitRank.tau p r f b n (Finsupp.single (β z) 1)
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : (p : ℤ_[p]) • S =
      ∑ j ∈ Finset.range p, ∑ z ∈ C, SplitRank.tau p r f b n (Finsupp.single (β (δ j z)) 1) := by
    have hj : ∀ j ∈ Finset.range p,
        ∑ z ∈ C, SplitRank.tau p r f b n (Finsupp.single (β (δ j z)) 1) = S :=
      fun j _ ↦ Finset.sum_equiv
        (f := fun z ↦ SplitRank.tau p r f b n (Finsupp.single (β (δ j z)) 1))
        (g := fun z ↦ SplitRank.tau p r f b n (Finsupp.single (β z) 1)) (δ j) (hδC j)
        fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hj, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have h2 : (p : ℤ_[p]) • S = 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    simp only [hδβ]
    exact SplitRank.tau_sum_line p hb (β z)
  exact (smul_eq_zero.mp h2).resolve_left hp

-- The statement keeps `[IsTopologicalGroup G]` and `[IsTopologicalGroup H]`, as reviewed in #1043,
-- although the proof does not use them.
set_option linter.unusedSectionVars false in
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
  classical
  -- Step A: a basis of `V` adapted to `(L', W')`, and the coordinates `c = e ∘ θ` of `T`.
  have hWL' : W' ≤ L' := by
    intro v hv
    have h := (hθW (Additive.toMul (θ.symm v))).mpr (by simpa using hv)
    simpa using (hθL _).mp (hWL h)
  obtain ⟨w, hwW, hwp⟩ := SetLike.not_le_iff_exists.mp hW'
  obtain ⟨e, he, heL⟩ := Foundations.exists_basis_adapted L' hr hf (hWL' hwW) hwp
  let c : Additive (TopologicalAbelianization D) ≃+ (SplitRank.Index r f → ℤ_[p]) :=
    θ.trans e.equivFun.toAddEquiv
  have hLc : ∀ t, t ∈ L ↔ ∀ j, c (Additive.ofMul t) (.inr j) = 0 := fun t ↦
    (hθL t).trans (heL _)
  have hT : ∀ n : ℕ, IsOpen (powSubgroup (TopologicalAbelianization D) (p ^ n) :
      Set (TopologicalAbelianization D)) :=
    fun n ↦ (hq n).preimage SemidirectTop.continuous_inl
  -- Step C: the affine model of `Γ` and the transported primitive measure `ν`.
  have hΓ := GammaCoordinates.isAffineGroup_coord (ρ := ρ) c
  have hG := GammaCoordinates.isClosed_coordMatrix_range (ρ := ρ) c hT
  have hinv := GammaCoordinates.measureMapInv_measureMap (ρ := ρ) c hT
  set ν := GammaCoordinates.measureMap c hT (IntegralMeasure.primitivePart μ hμ) with hν_def
  have hν : ν ≠ 0 := GammaCoordinates.map_primitivePart_ne_zero
    (GammaCoordinates.measureMap c hT).toLinearMap (GammaCoordinates.measureMapInv c hT).toLinearMap
    hinv μ hμ
  have hνp : ν.primitivePart hν = ν := GammaCoordinates.primitivePart_map_primitivePart
    (GammaCoordinates.measureMap c hT).toLinearMap (GammaCoordinates.measureMapInv c hT).toLinearMap
    hinv μ hμ hν
  -- Proposition 4.4 in coordinates.
  obtain ⟨C, b₀, hC, hb₀, hbound⟩ := SplitRank.splitRank hf1 hG hΓ ν hν
  refine ⟨b₀, 1 / (C : ℝ), hb₀, by positivity, fun b n hb hbn ↦ ?_⟩
  -- Step D: the levels in coordinates.
  let βn := GammaCoordinates.levelEquiv (ρ := ρ) c n
  let βv := GammaCoordinates.splitEquiv (ρ := ρ.comp ι) hLc hL hbn.le
  refine ⟨SplitRank.tau p r f b n ∘ₗ (GammaCoordinates.funFinsupp βv).toLinearMap,
    SplitRank.splitMap hΓ ν hν hbn.le ∘ₗ (GammaCoordinates.funFinsupp βn).toLinearMap, ?_, ?_, ?_⟩
  · -- `τ ∘ N_W = 0` (step E): the fibres of `T_{b,n} → T/(p^{b-1}W + p^bL + p^nT)` are stable
    -- under the translations by `j p^{b-1} t_w`, where `c(t_w) = e₁`.
    have hb1 : 1 ≤ b := hb₀.trans hb
    have hle := gammaSubgroup_mono (isImageStable_bnSubgroup (p := p) hL b n)
      (isImageStable_bnwSubgroup (p := p) hL hW b n)
      (bnSubgroup_le_bnwSubgroup (p := p) L W b n)
    let tw := Additive.toMul (θ.symm w)
    have htwW : tw ∈ W := (hθW tw).mpr (by simpa [tw] using hwW)
    have hctw : c (Additive.ofMul tw) = Pi.single (Sum.inl (Sum.inl ())) 1 := by
      change e.equivFun (θ (Additive.ofMul (Additive.toMul (θ.symm w)))) = _
      rw [ofMul_toMul, θ.apply_symm_apply, ← he, Basis.equivFun_apply, Basis.repr_self,
        Finsupp.single_eq_pi_single]
    have hsc (m : ℕ) : GammaCoordinates.splitCoord c b n (tw ^ m) = ((m : ZMod (p ^ b)), 0) := by
      rw [GammaCoordinates.splitCoord, ofMul_pow, map_nsmul, map_nsmul, hctw]
      refine Prod.ext ?_ (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)) <;>
        simp [GammaCoordinates.splitRed]
    let δ : ℕ → (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n) ≃
        (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n) := fun j ↦
      MulAction.toPerm (SemidirectProduct.inl (tw ^ (j * p ^ (b - 1))) : Gamma (ρ.comp ι))
    have hmemw (j : ℕ) : tw ^ (j * p ^ (b - 1)) ∈ bnwSubgroup p L W b n := by
      rw [pow_mul]
      exact Subgroup.subset_closure (Or.inl ⟨tw ^ j, pow_mem htwW j, rfl⟩)
    have hqm (j : ℕ) (z : Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n) :
        Subgroup.quotientMapOfLE hle (δ j z) = Subgroup.quotientMapOfLE hle z := by
      simp only [δ, MulAction.toPerm_apply]
      rw [quotientMapOfLE_smul, GammaCoordinates.inl_smul_eq_self _ (hmemw j)]
    have hδβ (j : ℕ) (z : Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n) :
        βv (δ j z) = ((βv z).1 + ((j * p ^ (b - 1) : ℕ) : ZMod (p ^ b)), (βv z).2) := by
      simp only [δ, MulAction.toPerm_apply]
      rw [GammaCoordinates.splitEquiv_inl_smul, hsc]
      exact Prod.ext (add_comm _ _) (zero_add _)
    have : Fintype (Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n) := Fintype.ofFinite _
    have : Fintype (Gamma (ρ.comp ι) ⧸ gammaSubgroup (ρ.comp ι) (bnwSubgroup p L W b n)
      (isImageStable_bnwSubgroup hL hW b n)) := Fintype.ofFinite _
    have hτφ (φ : Gamma (ρ.comp ι) ⧸ localLevel (ρ.comp ι) p hL b n → ℤ_[p]) :
        SplitRank.tau p r f b n (GammaCoordinates.funFinsupp βv φ) =
          ∑ z, φ z • SplitRank.tau p r f b n (Finsupp.single (βv z) 1) := by
      conv_lhs => rw [← Finset.univ_sum_single φ]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [GammaCoordinates.funFinsupp_single, ← Finsupp.smul_single_one, map_smul]
    intro y
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [hτφ, ← Finset.sum_fiberwise Finset.univ (Subgroup.quotientMapOfLE hle)]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hfib : ∀ z ∈ Finset.univ.filter (fun z ↦ Subgroup.quotientMapOfLE hle z = q),
        (gammaPull p hle).hom.toContinuousLinearMap
            ((gammaPush p hle).hom.toContinuousLinearMap y) z •
          SplitRank.tau p r f b n (Finsupp.single (βv z) 1) =
        (gammaPush p hle).hom.toContinuousLinearMap y q •
          SplitRank.tau p r f b n (Finsupp.single (βv z) 1) :=
      fun z hz ↦ by rw [gammaPull_apply, (Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hfib, ← Finset.smul_sum,
      sum_tau_eq_zero hb1 βv _ δ (fun j z ↦ by simp [hqm]) hδβ, smul_zero]
  · -- `p^{h₀} L_n = τ π_{n,*} μ`.
    intro U hU x
    have hμν : GammaCoordinates.measureMap c hT μ =
        (p : ℤ_[p]) ^ IntegralMeasure.padicOrder μ hμ • ν := by
      rw [hν_def, ← map_smul, IntegralMeasure.smul_primitivePart]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [localPush_apply hι p s χ hL b n,
      GammaCoordinates.funFinsupp_gammaPush _ (GammaCoordinates.levelEquiv (ρ := ρ.comp ι) c n) βv
        (SplitRank.project p r f hbn.le)
        (GammaCoordinates.splitEquiv_quotientMapOfLE hLc hL hbn.le),
      funFinsupp_comp_gammaQuotMap c n, GammaCoordinates.funFinsupp_lamAct c hT n U hU μ x, hμν]
    change _ = SplitRank.tau p r f b n (SplitRank.push p r f hbn.le _)
    rw [SplitRank.splitMap, hνp, map_smul, LinearMap.smul_apply, map_smul, map_smul]
    rfl
  · -- The rank bound: `funFinsupp` carries `M_n^new` onto the coordinate new layer.
    have hmem : ∀ u, u ∈ gammaNewLayer ρ p n ↔
        GammaCoordinates.funFinsupp βn u ∈ SplitRank.newLayer p (SplitRank.Index r f) n := by
      intro u
      rw [gammaNewLayer, LinearMap.mem_ker, SplitRank.newLayer, LinearMap.mem_ker,
        ← GammaCoordinates.funFinsupp_down c n u, LinearEquiv.map_eq_zero_iff]
      rfl
    have himage : (GammaCoordinates.funFinsupp βn : _ → _) '' (gammaNewLayer ρ p n) =
        (SplitRank.newLayer p (SplitRank.Index r f) n : Set (SplitRank.M p _ n)) := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact (hmem u).mp hu
      · intro hv
        exact ⟨(GammaCoordinates.funFinsupp βn).symm v, (hmem _).mpr (by simpa using hv),
          LinearEquiv.apply_symm_apply _ _⟩
    have hnew := reductionSpan_eq_newRank (SplitRank.splitMap hΓ ν hν hbn.le)
    rw [reductionSpan] at hnew
    rw [reductionSpan, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_coe,
      ← Function.comp_assoc, Set.image_comp, himage, ← LinearMap.coe_comp, hnew]
    have hC' : (0 : ℝ) < C := by exact_mod_cast hC
    rw [one_div, inv_mul_le_iff₀ hC']
    exact_mod_cast hbound b n hb hbn

end SplitRank

end SectionConjecture

end
