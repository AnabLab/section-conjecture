import SectionConjecture.LogBound.MovingGates.PlaceTransfer
import SectionConjecture.LogBound.Coding.EquationJets

/-!
# Division tested solely at the designated completion

Proof-ArcField §§1–3. Evaluate the equation once using the
geometric point in the chosen completion. Transfer the vanishing
boundary sums, whose terms lie in the fixed number field.
-/

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open OAI.NumberTheory.Transcendence Groups Arith PeriodBounds
open MovingGates.Radial MvPolynomial NumberField

variable {F K : Type} [Field F] [NumberField F] [Field K] {V : FI}
  {ι : F →+* K} {τ : F →+* qbar} {θ : F} {p : Nat.Primes}
  {R : ℕ} {x : V.α → PowerSeries F} {P : MvPolynomial V.α K}
  {v : Emb qbar} {y : V.α → completedAt v.base}

/-- The vanishing hypothesis in the scalar table only requires
the ordinary equation in the chosen completion. -/
theorem Vanishes.of_selected (hv : v.base = some p)
    (hp : ∀ o : Emb qbar, o.base ≠ none → o.abv (τ θ) < 1 →
      o.base = some p ∧ ∀ z : 𝓞 F, v.abv (τ z) < 1 → o.abv (τ z) < 1)
    (hj : ∀ i, Jet.Constant (τ θ) v.cHom (2 * R - 1) (PowerSeries.map τ (x i)) (y i))
    (he : ∀ g : MvPolynomial V.α F, map ι g = P → eval₂ (v.cHom.comp τ) y g = 0) :
    Vanishes (V := V) ι τ θ R x P := by
  intro g hg o ho ht
  obtain ⟨hp', hc⟩ := hp o ho ht
  apply Digit.transfer_jet τ hv hp' hc
  have h := Jet.Constant.equation hj (map τ g)
  rw [eval₂_map τ y v.cHom, he g hg] at h
  rw [GroundRows.map_arc]
  exact Jet.vanishes_of_constant h

end
end SectionConjecture.LogBound.Coding.SmallColumns
