import SectionConjecture.LogBound.Coding.ArcTransmission
import SectionConjecture.LogBound.Coding.GroundArc
import SectionConjecture.LogBound.MovingGates.BoundaryJet

/-!
# The vanishing condition for the second correction

Trperiod 808–848 and 900–912. The prescribed jet belongs to each
arc coordinate. It suffices to test the equations at the point
itself, over the completion at each contracting embedding.
-/

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open OAI.NumberTheory.Transcendence Groups Arith PeriodBounds
open MovingGates.Radial Filter MvPolynomial
open scoped Topology

variable {F K : Type} [Field F] [Field K] {V : FI}
  {ι : F →+* K} {τ : F →+* qbar} {θ : F} {p : Nat.Primes}
  {R : ℕ} {x : V.α → PowerSeries F} {P : MvPolynomial V.α K}

/-- The same jet condition on the coordinates works for the whole list.
Only the point equation depends on the chosen representative. -/
theorem Vanishes.of_point {a : qbar} (ha : a ≠ 0)
    (hp : ∀ v : Emb qbar, v.base ≠ none → v.abv (τ θ) < 1 → v.base = some p)
    {w : V.α → ℕ} (hx : ∀ i, Clears p (w i) (PowerSeries.C a * PowerSeries.map τ (x i)))
    (hy : ∀ v : Emb qbar, v.base ≠ none → v.abv (τ θ) < 1 →
      ∃ y : V.α → completedAt v.base,
        (∀ i, ∀ j < 2 * R - 1,
          Tendsto (fun n => v.cHom (Jet.partialSum (τ θ) (PowerSeries.map τ (x i)) j n))
            atTop (𝓝 (if j = 0 then y i else 0))) ∧
        ∀ g : MvPolynomial V.α F, map ι g = P → eval₂ (v.cHom.comp τ) y g = 0) :
    Vanishes (V := V) ι τ θ R x P := by
  intro g hg v hv ht
  obtain ⟨y, hj, he⟩ := hy v hv ht
  have h (i) := Jet.constant_of_limit (hp v hv ht) ht ha (hx i) (hj i)
  have h0 := Jet.Constant.equation h (map τ g)
  rw [eval₂_map τ y v.cHom, he g hg] at h0
  rw [GroundRows.map_arc]
  exact Jet.vanishes_of_constant h0

end
end SectionConjecture.LogBound.Coding.SmallColumns
