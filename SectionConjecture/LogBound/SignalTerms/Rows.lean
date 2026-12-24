import SectionConjecture.LogBound.SignalTerms.Scaling
import SectionConjecture.LogBound.Output.Price

/-!
# The same rational presentation at both places

Lemmas 22.1–22.2 (`lem:compile5`, `lem:pivot`). For a given strike in
signal units, the score of each occurrence is the corresponding raw
multiple. The rational equations, output map and hence row normalization
are common to the two places.
-/

namespace SectionConjecture.LogBound.SignalTerms

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Pairing ShiftedLattice CAT
open Filter Topology

variable {α : Type} {R H δ : ℝ}

open Pivot Output.Family

/-- Relabeling scores without changing any row or column of the
rational pivot, including its prescribed output. -/
def scores (R q : ℝ) (A : Branch α) : Branch α :=
  { A with label := fun i => ((A.label i).1, R * ((A.label i).2 + q)) }

private theorem labels (R q : ℝ) (A B : Branch α) :
    Sum.elim (scores R q A).label (scores R q B).label =
      (fun i => ((Sum.elim A.label B.label i).1, R * ((Sum.elim A.label B.label i).2 + q))) := by
  funext i
  cases i <;> rfl

private theorem join (R q : ℝ) (A B : Branch α) :
    (scores R q A).join (scores R q B) = scores R q (A.join B) := by
  unfold Branch.join
  rw [labels]
  rfl

private theorem meet (R q : ℝ) (A B : Branch α) :
    (scores R q A).meet (scores R q B) = scores R q (A.meet B) := by
  unfold Branch.meet
  rw [labels]
  rfl

/-- The raw strike changes only the numerical score of
each column, even for repeated occurrences. -/
theorem strike (R q : ℝ) (u : Term α) :
    Branch.compile ((dilate R u).bump (R * q)) = scores R q (Branch.compile u) := by
  induction u with
  | leaf a s =>
    rw [dilate, Term.bump, ← mul_add]
    rfl
  | sup u v hu hv => rw [dilate, Term.bump, Branch.compile, hu, hv, join, Branch.compile]
  | inf u v hu hv => rw [dilate, Term.bump, Branch.compile, hu, hv, meet, Branch.compile]

/-- A scale change alone, keeping also the score of the other baseline. -/
theorem base (R : ℝ) (u : Term α) :
    Branch.compile (dilate R u) = scores R 0 (Branch.compile u) := by
  have h : ∀ v : Term α, v.bump 0 = v := by
    intro v
    induction v <;> simp only [Term.bump, add_zero, *]
  simpa only [mul_zero, h] using strike R 0 u

/-- The full weight can be fixed before a place or scale is chosen. -/
theorem weight_signal (u v : Tree α) (o : α) (H δ P : ℝ) (hR : 0 < R) :
    weight (u.term o H δ R) (v.term o H δ R) P =
      weight (u.term o H δ 1) (v.term o H δ 1) P := by
  rw [u.raw o H δ hR, v.raw o H δ hR, weight, base, base]
  rfl

end
end SectionConjecture.LogBound.SignalTerms
