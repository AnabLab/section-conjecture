import SectionConjecture.LogBound.SignalTerms.Cutoff
import SectionConjecture.LogBound.WireDecay.Bound

/-!
# A common leaf estimate for the two places

Lemma 22.1 (`lem:compile5`). Walk from the initial product to
the origin, then to the transported origin and finally to the
transported product. Use a single law for the two directions.
This estimate is on the full register, before any last gate.
-/

namespace SectionConjecture.LogBound.GatedTrees

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis
open SignalTerms Volume
open WireDecay (Bound)

variable {α : Type} {R C K H ζ : ℝ} {N : ℕ}

/-- Decay law in signal units for a gate of scaled bound `K`
acting on a product with exponential constant `C`. -/
def law (hC : 0 < C) (K : ℝ) : Decay :=
  let w := Decay.exponential hC
  (w.join (Decay.strip K)).join w

variable {X : Type*} [Lattice X] [Book X]

private theorem links [Light X] {x y i j : X} (hR : 0 < R) (hC : 0 < C)
    (hx : Bound (R * C) x i) (hi : Strip i j (R * K)) (hy : Bound (R * C) j y) :
    (law hC K).Controls R x y :=
  Decay.gate hR (hx.controls hR hC) hi.2 (hy.controls hR hC)

variable [MetricSpace X] [Priced X] [CAT.Space X]

/-- The output error is uniform over all gate families and scales
with the same numerical estimates. -/
theorem gated {hC : 0 < C} (b : Budget (law hC K) N ζ)
    (T : SignalTerms.Tree α) (o : α) (f : α → X) (O : X) (I : α → X)
    (hR : 0 < R) (hT : T.cost ≤ N)
    (hin : ∀ i, Bound (R * C) (f i) (I i))
    (hout : ∀ i, Bound (R * C) (I i) (f i))
    (hO : I o = O) (hI : ∀ i, Strip (I i) O (R * K)) :
    dist ((T.term o b.H b.δ R).read f) (T.value f) ≤ R * ζ := by
  refine b.full T o f hR hT fun i => ?_
  have hs : Strip (I i) (I o) (R * K) := hO.symm ▸ hI i
  exact ⟨links hR hC (hin i) hs (hout o), links hR hC (hin o) hs.symm (hout i)⟩

end
end SectionConjecture.LogBound.GatedTrees
