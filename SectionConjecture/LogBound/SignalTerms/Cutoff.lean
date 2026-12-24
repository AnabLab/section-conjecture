import SectionConjecture.LogBound.SignalTerms.Tree
import SectionConjecture.LogBound.Volume.Tails

/-!
# Fixing a mesh and a cutoff before the scales

Lemma 22.1 (`lem:compile5`), final paragraph. Use the directed
tails in both orders to control the cost of clipping. The bound on
the number of operations can be common to both operands and
every marking, independent of the choice of receiver.
-/

namespace SectionConjecture.LogBound.SignalTerms

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Pairing ShiftedLattice CAT
open Filter Topology

variable {α : Type} {R H δ : ℝ}

open Volume

/-- Signal parameters chosen for all trees of cost at most `N`.
The directed tail bound must hold at the chosen cutoff. -/
structure Budget (a : Decay) (N : ℕ) (ζ : ℝ) where
  δ : ℝ
  H : ℝ
  step : 0 < δ
  cutoff : 0 < H
  start : a.start ≤ H
  tails : a.bound H ^ 2 ≤ δ ^ 2 / 2
  total : δ * N ≤ ζ

variable {a : Decay} {N : ℕ} {ζ : ℝ}

/-- Choose the step first. A single positive cutoff then pays for
both tails at each clipping, regardless of the raw scale. -/
theorem prepare (a : Decay) (N : ℕ) (hζ : 0 < ζ) :
    Nonempty (Budget a N ζ) := by
  let δ := ζ / (N + 1 : ℝ)
  have hδ : 0 < δ := by
    unfold δ
    positivity
  obtain ⟨H, hH, h⟩ := Decay.cutoff (fun _ : Unit => a)
    (show 0 < δ ^ 2 / 4 by positivity)
  refine ⟨⟨δ, H, hδ, hH, (h ()).1, (h ()).2.trans_eq (by ring), ?_⟩⟩
  calc
    δ * N ≤ δ * (N + 1 : ℝ) := mul_le_mul_of_nonneg_left (by simp) hδ.le
    _ = ζ := div_mul_cancel₀ _ (by positivity)

namespace Budget

variable (b : Budget a N ζ)
variable {X : Type*} [Lattice X] [Book X]

private theorem half {x y : X} (hR : 0 < R) (h : a.Controls R x y) :
    tail x y (R * b.H) ^ 2 ≤ (R * b.δ) ^ 2 / 2 := by
  have ht := pow_le_pow_left₀ (div_nonneg (tail_nonneg ..) hR.le) (h b.H b.start) 2
  rw [div_pow, div_le_iff₀ (by positivity : 0 < R ^ 2)] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_right b.tails (sq_nonneg R)).trans_eq (by ring))

variable [MetricSpace X] [Priced X]

/-- The two directed call-book tails pay for one clipping. -/
theorem clipped {x y : X} (hR : 0 < R) (h : a.Controls R x y) (k : a.Controls R y x) :
    dist x (clip x y (R * b.H)) ≤ R * b.δ := by
  apply le_of_sq_le_sq _ (mul_nonneg hR.le b.step.le)
  rw [dist_clip_sq x y (mul_nonneg hR.le b.cutoff.le)]
  exact (add_le_add (b.half hR h) (b.half hR k)).trans_eq (add_halves _)

variable [Space X]

/-- Full-array error against the geodesic expression, before
restoring any final gate or selecting any window. -/
theorem full (T : Tree α) (o : α) (f : α → X) (hR : 0 < R) (hT : T.cost ≤ N)
    (hf : ∀ i, a.Controls R (f i) (f o) ∧ a.Controls R (f o) (f i)) :
    dist ((T.term o b.H b.δ R).read f) (T.value f) ≤ R * ζ := by
  refine (T.approximate b.cutoff.le b.step hR fun i =>
    b.clipped hR (hf i).1 (hf i).2).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hT) b.step.le).trans b.total) hR.le

end Budget

end
end SectionConjecture.LogBound.SignalTerms
