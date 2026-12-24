import SectionConjecture.PartI.MetroTower
import SectionConjecture.PartI.MarkedGraphs

/-!
# Marked places lift through the tower (draft §5, splitglobal.tex l.15–20)

Theorem 5.1 (`metrotower`) asks, at every finite place `w` outside `S₀`, for a point
`z ∈ X(K_w)` that lifts to `C_n(K_w)` for every `n` (`hloc`). In the draft this is the local
hypothesis: "`s_p` is the pro-`p` abelian section of a local point". In Part I the local points
are the marks (`MarkedPlace`, from `HasMarkedPlaces.nonempty_markedPlace`), which exist at every
finite place, so `S₀ = ∅`. Here we state that a mark at `w` gives such a `z`, also for a mark of a
section that agrees with `f` modulo the closure of `⁅Δ, Δ⁆`. The proof of #595
(`exists_omissionLevels_of_nondegenerate`) uses it for the section descended to `E`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **A mark lifts through the tower** (splitglobal.tex l.15–20). Let `Z` be a marked place at the
finite place `w` of a section `f'` that agrees with `f` modulo the closure of `⁅Δ, Δ⁆`. Then some
point `z ∈ X(K_w)` lifts to `C_n(K_w)` for every `n`. Allowing `f'` is what the descent of the marks
in Lemma 8.2 (`lem:graph`, cutjoint.tex l.153–163) provides, since only the geometrically abelian
section descends; for `f' = f` it is `hloc` for `HasMarkedPlaces`.

Proof sketch.
* Let `r : W → K̄_w` be the value map of `Z`. For `a ∈ W ∩ F` and `g ∈ G_{K_w}`, equivariance
  gives some `τ` in the decomposition group of `W` with `r(τ a) = g(r a)`. Since `τ` fixes `F`,
  `r(a)` is fixed by `G_{K_w}`, so it lies in `K_w`.
* Thus `r` restricted to `W ∩ F` is a `K_w`-valued place of `F` over `K` (possibly with trivial
  valuation). Since `X` is proper, it gives `z ∈ X(K_w)` by the valuative criterion.
* The same holds on `W ∩ F_n`, where `F_n = coverField f p n`. There, `τ` maps to a value of `f'`
  in `π₁(X)`, which is a value of `f` times an element of the closure of `⁅Δ, Δ⁆ ⊆ Δ_n`. So it lies
  in `coverSubgroup f p n`, and `τ` fixes `F_n`. This gives `z_n ∈ C_n(K_w)`.
* `π_n ∘ z_n = z`, because both come from the same place of `F` (uniqueness in the valuative
  criterion, with `π_n` the model map over `F ⊆ F_n`).

The completion `(SAV.Place.finite w).Completion` of `Z` is identified with
`w.adicCompletion K`. -/
theorem CoverTower.exists_lift_of_markedPlace [NumberField K] {f : GK K F → Pi1 K F} {p : ℕ}
    [Fact p.Prime] (𝒞 : CoverTower f p) {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f' : GK K F → Pi1 K F}
    (hf' : ∀ g, f' g * (f g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (w : HeightOneSpectrum (𝓞 K)) (Z : MarkedPlace φ f' (SAV.Place.finite w)) :
    ∃ z : SAV.spec K (w.adicCompletion K) ⟶ 𝒞.X.toOver, ∀ n,
      ∃ z' : SAV.spec K (w.adicCompletion K) ⟶ (𝒞.C n).toOver, z' ≫ 𝒞.π n = z := by
  sorry

end SectionConjecture

end
