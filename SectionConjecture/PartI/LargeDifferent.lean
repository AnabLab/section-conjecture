import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.AbelianVarieties.Logarithm
import OAI.NumberTheory.ShaAV.Statement.Points

/-!
# Large differents and the logarithm (#715, Lemma 2.2 `lem:large`)

Draft §2, `intnorms.tex` l.88–102: "If `B/k` has potentially good reduction of `p`-rank zero,
there are `D ≥ 2` and `C` depending only on `B, k` and the basis such that for any finite
extension `L/k` and any `P ∈ B(L)`, `v_p(Tr_{L/k} log_B P) ≥ ∂(L/k)/D − C`. After increasing
`C`, for every integer `m ≥ 0` we also have `∂(L/k) ≥ D(m + C) ⟹ Tr_{L/k} P ∈ p^m B(k)^∧_p`
where the trace on the right is taken in the group and then mapped to the completion."

The setting is that of §2 (l.3): `p` is odd and `k/ℚ_p` is finite and unramified. As in
`Foundations/CpExtensions.lean`, `k ⊆ ℂ_p` and `L` is a finite extension of `k` inside `ℂ_p`.

* **The logarithm.** `log_B` is `HasLog` for an origin chart `O` of `B`, with values on the chart
  functions. The draft's fixed basis is a finite set `s` of chart functions, and
  `v_p(x) ≥ c` is `‖x‖ ≤ p^{-c}`. The logarithm is additive and commutes with the continuous
  embeddings `σ : L → ℂ_p` (`HasLog.add_point`, `HasLog.map`), so
  `Tr_{L/k} log_B P = ∑_σ σ(log_B P) = log_B (Tr_{L/k} P)`. The statement bounds the logarithm of
  the trace.
* **The trace in the group.** `Tr_{L/k} P` is `CpExt.pointTrace`, a point over `ℂ_p`. The group
  `B(k)` is compact with an open subgroup isomorphic to `ℤ_p^g`, so
  `B(k)^∧_p / p^m = B(k) / p^m B(k)`. Hence the image of `Tr_{L/k} P ∈ B(k)` lies in
  `p^m B(k)^∧_p` exactly when `Tr_{L/k} P = p^m Q` for some `Q ∈ B(k)`.
-/

noncomputable section

namespace SectionConjecture.PartI

open CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

omit [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] in
/-- The sum of conjugates in draft §2, `intnorms.tex` l.35–37, is defined over `k`
for every finite extension, as used in Lemma 2.2 (`lem:large`, l.95–101). -/
theorem pointTrace_rational (B : SAV.AbVar k) (L : IntermediateField k ℂ_[p])
    [FiniteDimensional k L] (P : B.Point L) :
    ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) Q := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let T := ∑ σ : L →ₐ[k] AlgebraicClosure k, B.map σ P
  have hfixed (g : SAV.GK k) : B.act g T = T := by
    unfold T
    rw [SAV.AbVar.act, map_sum]
    exact Fintype.sum_equiv (AlgEquiv.arrowCongr .refl g) _ _ fun σ ↦
      (B.map_comp g.toAlgHom σ P).symm
  obtain ⟨Q, hQ⟩ := B.descent T hfixed
  -- Every embedding of L into ℂ_p factors uniquely through j.
  let j : AlgebraicClosure k →ₐ[k] ℂ_[p] := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure k) ℂ_[p] := j.toRingHom.toAlgebra
  let : IsScalarTower k (AlgebraicClosure k) ℂ_[p] := .of_algHom j
  let e : (L →ₐ[k] AlgebraicClosure k) ≃ (L →ₐ[k] ℂ_[p]) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits ℂ_[p] (AlgebraicClosure k)
      fun _ ↦ IsAlgClosed.splits _
  have hT : B.map j T = pointTrace p B L P := by
    unfold T pointTrace
    rw [map_sum, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply]
    exact Fintype.sum_equiv e _ _ fun σ ↦ (B.map_comp j σ P).symm
  have hj : j.comp (SAV.toClosure k k) = Algebra.ofId k ℂ_[p] := Subsingleton.elim _ _
  refine ⟨Q, ?_⟩
  rw [← hT, ← hQ, ← B.map_comp, hj]

/-- **Lemma 2.2** (`lem:large`, draft §2 l.88–102). For `B/k` with potentially good reduction of
`p`-rank zero there are `D ≥ 2` and `C` such that for every finite extension `L/k` in `ℂ_p` and
every `P ∈ B(L)`:
* `v_p(log_B (Tr_{L/k} P)) ≥ ∂(L/k)/D − C` in the coordinates `s`;
* if `∂(L/k) ≥ D(m + C)`, then `Tr_{L/k} P ∈ p^m B(k)`.

Proof in the draft (l.103–230): over a finite extension with good reduction, multiplication by
the prime-to-`p` order of the special fibre reduces to formal points. `p`-rank zero gives
`[p^{r(D−1)}]` factoring through `F^{rD}` on the special fibre. This bounds the coefficients of
the formal logarithm and of `[p^{r(D−1)}]`, and `v_p(Tr x) ≥ v_p(x) + ∂ − 1/e` (eq:diffmet)
then gives both bounds. -/
theorem large_different (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (B : SAV.AbVar k) (hB : PotentiallyGoodPRankZero p B) (O : AV.OriginChart B)
    (s : Finset O.R) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ C : ℝ,
      (∀ (L : IntermediateField k ℂ_[p]), FiniteDimensional k L →
        ∀ (P : B.Point L) (w : O.R → ℂ_[p]), O.HasLog (pointTrace p B L P) w →
          ∀ a ∈ s, ‖w a‖ ≤ (p : ℝ) ^ (C - different p k L / D)) ∧
      (∀ m : ℕ, ∀ (L : IntermediateField k ℂ_[p]), FiniteDimensional k L →
        D * (m + C) ≤ different p k L → ∀ P : B.Point L,
          ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) ((p ^ m) • Q)) := by
  sorry

end SectionConjecture.PartI
