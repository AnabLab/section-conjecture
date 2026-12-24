import SectionConjecture.AbelianVarieties.PointTrace
import OAI.NumberTheory.ShaAV.Statement.Points

/-!
# Traces of points are rational and multiply in towers

Draft §2, `intnorms.tex` l.35–36 ("Use `Tr` also for addition of conjugates in an abelian
variety"), as used in draft §4, `splitlocal.tex` l.337–345 (`SplitLocal.splitnorm_orbitTrace`).
Here `k` is any field embedded in `ℂ_p`, so it has characteristic zero.

* `CpExt.exists_pointTrace_eq_map`: `Tr_{L/k} P` comes from `B(k)`. This is
  `PartI.pointTrace_rational` without its assumption that `k` is an extension of `ℚ_p`, with the
  same proof: the sum of the conjugates over an algebraic closure is Galois invariant, so it
  descends (`SAV.AbVar.descent`).
* `CpExt.exists_pointTrace_map_eq_nsmul`: for a `k`-embedding `ι : F → K` of finite extensions of
  `k` in `ℂ_p`, `Tr_{K/k} ι(P) = [K : ι(F)] • Tr_{F/k} P`.
* `sum_algHom_comp_eq_finrank_nsmul`: the count behind the tower formula. For `k ⊆ F ⊆ K` and `Ω`
  algebraically closed, each `k`-embedding `F → Ω` extends to `[K : F]` embeddings `K → Ω`.

Mathlib has the tower formula for the trace of elements (`sum_embeddings_eq_finrank_mul`), but
not for other sums over embeddings. Searched Mathlib, TauCeti and OAI for `algHomEquivSigma` and
sums over restricted embeddings.
-/

noncomputable section

namespace SectionConjecture

/-- **Sums over embeddings in a tower.** For finite extensions `k ⊆ F ⊆ K` with `K/F` separable
and `Ω` algebraically closed, summing a function of `ρ|_F` over the `k`-embeddings `ρ : K → Ω`
gives `[K : F]` times its sum over the `k`-embeddings of `F`. -/
theorem sum_algHom_comp_eq_finrank_nsmul {k F K Ω A : Type*} [Field k] [Field F] [Field K]
    [Field Ω] [IsAlgClosed Ω] [Algebra k F] [Algebra k K] [Algebra k Ω] [Algebra F K]
    [IsScalarTower k F K] [FiniteDimensional k F] [FiniteDimensional k K]
    [Algebra.IsSeparable F K] [AddCommMonoid A] (φ : (F →ₐ[k] Ω) → A) :
    ∑ ρ : K →ₐ[k] Ω, φ (ρ.comp (IsScalarTower.toAlgHom k F K)) =
      Module.finrank F K • ∑ θ : F →ₐ[k] Ω, φ θ := by
  have : FiniteDimensional F K := FiniteDimensional.right k F K
  rw [Fintype.sum_equiv algHomEquivSigma (fun ρ ↦ φ (ρ.comp (IsScalarTower.toAlgHom k F K)))
      (fun s ↦ φ s.1) fun ρ ↦ rfl, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.smul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  let : Algebra F Ω := θ.toRingHom.toAlgebra
  simp_rw [Finset.sum_const, Finset.card_univ, AlgHom.card F K Ω]

namespace CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **Traces of points are rational** (draft §2, `intnorms.tex` l.35–36). For a finite extension
`L/k` in `ℂ_p` and `P ∈ B(L)`, the trace `Tr_{L/k} P ∈ B(ℂ_p)` is the image of a point of
`B(k)`. -/
theorem exists_pointTrace_eq_map (B : SAV.AbVar k) (L : IntermediateField k ℂ_[p])
    [FiniteDimensional k L] (P : B.Point L) :
    ∃ Q : B.Point k, pointTrace p B L P = B.map (Algebra.ofId k ℂ_[p]) Q := by
  have : CharZero k := RingHom.charZero (algebraMap k ℂ_[p])
  -- The sum of the conjugates over an algebraic closure is Galois invariant, so it descends.
  let T := ∑ σ : L →ₐ[k] AlgebraicClosure k, B.map σ P
  have hfixed (g : SAV.GK k) : B.act g T = T := by
    unfold T
    rw [SAV.AbVar.act, map_sum]
    exact Fintype.sum_equiv (AlgEquiv.arrowCongr .refl g) _ _ fun σ ↦
      (B.map_comp g.toAlgHom σ P).symm
  obtain ⟨Q, hQ⟩ := B.descent T hfixed
  -- Every embedding of `L` into `ℂ_p` factors uniquely through `j`.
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

/-- **Traces in a tower** (draft §4, `splitlocal.tex` l.344–345). For a `k`-embedding `ι : F → K`
of finite extensions of `k` in `ℂ_p` and `P ∈ B(F)`, `Tr_{K/k} ι(P) = N • Tr_{F/k} P` for some
`N > 0`, namely `N = [K : ι(F)]`. -/
theorem exists_pointTrace_map_eq_nsmul (B : SAV.AbVar k) {F K : IntermediateField k ℂ_[p]}
    [FiniteDimensional k F] [FiniteDimensional k K] (ι : F →ₐ[k] K) (P : B.Point F) :
    ∃ N : ℕ, 0 < N ∧ pointTrace p B K (B.map ι P) = N • pointTrace p B F P := by
  have : CharZero k := RingHom.charZero (algebraMap k ℂ_[p])
  let : Algebra F K := ι.toRingHom.toAlgebra
  have : IsScalarTower k F K := .of_algHom ι
  have : FiniteDimensional F K := FiniteDimensional.right k F K
  refine ⟨Module.finrank F K, Module.finrank_pos, ?_⟩
  simp only [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply, ← B.map_comp]
  exact sum_algHom_comp_eq_finrank_nsmul (fun θ ↦ B.map θ P)

end CpExt

end SectionConjecture
