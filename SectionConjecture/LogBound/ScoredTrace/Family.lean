import SectionConjecture.LogBound.Scored.Sheets
import SectionConjecture.LogBound.TraceRows.Charts
import SectionConjecture.LogBound.Volume.Pivots

/-!
# Scored internal readings on a single holomorphic family

Lemma 22.4 and the addendum. Take the mean over the full index before comparing endpoints.
-/

namespace SectionConjecture.LogBound.ScoredTrace

noncomputable section

open Filter Topology MeasureTheory Set
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Scored Trace TraceRows

variable {g : ℕ} {r : Region g} {L R M : ℝ}

/-- The one holomorphic family shared by the arc and the common
evaluations of the internal row. The bound is on the input blocks
and scores, before taking any volume or any positive part. -/
structure Family (r : Region g) (L R M : ℝ) (n : ℕ) where
  X : Type
  I : Type
  J : Type
  [rows : Fintype X]
  [left : Fintype I]
  [right : Fintype J]
  [nx : Nonempty X]
  [ni : Nonempty I]
  [nj : Nonempty J]
  bank : Bank X
  T : Sheets bank I J (Fin n) r.B {x | x ∈ r.U ∧ r.b x < L}
  price : VolumeData
  radius : 0 < R
  k : ℝ
  E : ℝ
  cost : 3 * E + E ^ 3 ≤ M
  ctrl : ∀ x, ∀ i, ((T.F x i).P x).Control price k R E

namespace Family

attribute [local instance] rows left right nx ni nj
variable {n : ℕ} [NeZero n] (F : Family r L R M n)

/-- The genuine per-sheet bound needed by the trace inequality. -/
theorem bound (z : {x | x ∈ r.U ∧ r.b x < L}) (j : Fin n) :
    |((((F.T.atlas F.price).chart z).sheet j).value z)| ≤ R * M :=
  (F.ctrl z j).volume.trans (mul_le_mul_of_nonneg_left F.cost F.radius.le)

/-- The normalized mean on the full atlas, before restricting
to the working labels or perturbations. -/
def mean : Space g → ℝ := (F.T.atlas F.price).value R

/-- A reading is the actual list of raw log volumes, up to the
permutation on the entire marking, window and lift set. -/
def Reads (x : Space g) (u : Fin n → ℝ) : Prop :=
  ∃ (a : {x | x ∈ r.U ∧ r.b x < L}) (e : Equiv.Perm (Fin n)),
    x ∈ F.T.V a ∧ ∀ i, u i = ((F.T.F a (e i)).P x).gen.vol F.price

/-- The row score is independent of the local numbering.
The two endpoint lists may use different permutations. -/
theorem score {x : Space g} {u : Fin n → ℝ} (h : F.Reads x u) :
    Volume.score R u = F.mean x := by
  obtain ⟨a, e, hx, hu⟩ := h
  rw [mean, F.T.mean F.price R a hx, Fintype.card_fin, Volume.score, Finset.mul_sum]
  rw [← Equiv.sum_comp e (fun i =>
    (n : ℝ)⁻¹ * (R⁻¹ * ((F.T.F a i).P x).gen.vol F.price))]
  exact Finset.sum_congr rfl fun i _ => by rw [hu i, div_eq_inv_mul]

end Family

end
end SectionConjecture.LogBound.ScoredTrace
