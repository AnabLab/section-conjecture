import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Galois action on the connected–étale sequence (#557, item A7)

Draft §4, `splitlocal.tex` l.15–23 and l.35–38: the sequence `0 → L → T → U → 0` is stable under
the local Galois group, and the quotient `U` is unramified. For an extension `Ω/k` with a
valuation subring `W` over `O`, the local Galois group is the decomposition group of `W`:
the automorphisms `τ` of `Ω/k` with `τ(W) = W`. Its inertia group consists of those that act
trivially on the residue field of `W`.
-/

noncomputable section

open TauCeti

namespace SectionConjecture

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  (hW : W.comap (algebraMap k Ω) = O) (p : ℕ) [Fact p.Prime]

/-- **`L` is stable under the decomposition group** of `W`. Reduction of points commutes with an
automorphism `τ` of `Ω/k` that preserves `W` and with the automorphism it induces on the
residue field of `W`, so it maps the kernel `L` of `T → U` to itself. -/
theorem _root_.SAV.AbVar.GoodModel.map_mem_connectedTate (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) {t : TateModule p (A.Point Ω)}
    (ht : t ∈ 𝒜.connectedTate hW p) :
    TateModule.mapLinearMap (A.map (τ : Ω →ₐ[k] Ω)) t ∈ 𝒜.connectedTate hW p := by
  sorry

/-- **`U` is unramified.** An automorphism `τ` of `Ω/k` that preserves `W` and acts trivially on
its residue field (`τ` is in the inertia group of `W`) acts trivially on the image of `T → U`. -/
theorem _root_.SAV.AbVar.GoodModel.tateReduction_map_of_inertia (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) (hI : ∀ x ∈ W, W.valuation (τ x - x) < 1)
    (t : TateModule p (A.Point Ω)) :
    𝒜.tateReduction hW p (TateModule.mapLinearMap (A.map (τ : Ω →ₐ[k] Ω)) t) =
      𝒜.tateReduction hW p t := by
  sorry

end SectionConjecture
