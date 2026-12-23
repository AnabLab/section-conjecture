import SectionConjecture.LogBound.MarkedSamples.Sample
import SectionConjecture.LogBound.MarkedSamples.Complex
import SectionConjecture.LogBound.MarkedSamples.Primitive

/-!
# Receiver sets for the single closed sample

Proposition 12.1(2), (12.3)–(12.4). First choose compatible local
comparison points, one for each retained parameter. One common shift
then works for every alternative, every offset and every admissible
exponent in the density bound.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F ι : Type} [Field F] {p : ℕ} [Fact p.Prime] [Algebra F ℂ_[p]]
  {A : AbVar F} {L E : IntermediateField F ℂ_[p]}
  {x : ι → ℂ_[p]} {G : Graph E x L} {h : ℕ}
  {c : Tower} [NeZero c.n] {D : Generic A L h c.n} {B : D.Charts} {Y : Auxiliary G B}
  {disk : Set (ι → ℂ_[p])} {ok : (G.ring →ₐ[E] ℂ_[p]) → Prop}
  {H ρ : ℝ} {a : G.model B}

namespace Chosen

open Extensions

variable (S : Chosen Y disk ok H ρ a) [Algebra F S.s.L] [IsScalarTower F E S.s.L]
  (P : Points G B) (r₀ : S.R.reps → A.Point ℂ_[p])

/-- One global shift and its simultaneous local readings. The record
cost and unmarked degree are separated to allow any later subpower loss. -/
structure Readings (d : ℕ) (k β : ℝ) where
  shift : Records h c.n
  event : Records h c.D → (Fin h → ℤ) → Set (S.s.L →+* ℂ_[p])
  cost : ∀ w ν ε, d ≤ k ^ (ε : ℝ) → ρ / k ^ (β + ε) ≤
    (Nat.card (event w ν) : ℝ) / Nat.card (S.s.L →+* ℂ_[p])
  realizes : ∀ w ν τ, τ ∈ event w ν →
    ∃ (i : S.R.reps) (φ : S.s.L →ₐ[F] ℂ_[p]) (b : Basis h c.n (A.Point ℂ_[p])),
      φ.toRingHom = τ ∧ τ.comp (algebraMap E S.s.L) = E.val.toRingHom ∧
      (∀ y : G.ring, τ (S.s.point (Subalgebra.inclusion (G.le_model B) y)) =
        S.X.ground i y) ∧
      (∀ y, A.map φ (A.map (specialization S.s) (P.b y)) = b.map y) ∧
      A.map φ (P.alternative S.s shift w) = r₀ i + (c.shortBasis b).map (reduce c.N ν) ∧
      A.map φ (P.divisionList S.s shift w) = c.N • r₀ i

/-- The labelled lifts used here are those of the very same local
branch on which the comparison points have been chosen. -/
theorem readings [CharZero F] [NumberField E] {d : ℕ} {k β : ℝ}
    (hρ : 0 < ρ) (hk : 0 < k) (hd : 0 < sheetDegree E (G.coord B))
    (he : Module.finrank ℚ E * sheetDegree E (G.coord B) = d * Nat.card D.H)
    (tr : ∀ v : Records h c.n, ∃ g : D.H, ∀ y : Records h c.n, g • y = y + c.M • v)
    (hb : (Nat.card (Records h c.n) : ℝ) ≤ k ^ β)
    (hr : ∀ i, c.n • r₀ i = c.n • A.map (S.X.atBase i) P.r) :
    Nonempty (S.Readings P r₀ d k β) := by
  obtain ⟨seed, hseed⟩ := S.X.receiving P r₀ hr
  obtain ⟨z, hz⟩ := S.X.lifts.cost seed hρ hk hd he S.mass tr hb
  exact ⟨z, S.X.lifts.receiver seed z, hz, hseed z⟩

end Chosen

end
end SectionConjecture.LogBound.AffinePackets.Graph
