import SectionConjecture.LogBound.MeasuredFlags.Probes

/-!
# The distance bound before averaging

Sections 15–17. The number of levels and the wire exponent bound the
square of the distance in each slot, even one of vanishing weight.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound

noncomputable section

open Active Active.Stage

variable {u v w : ℕ → ℕ} {c n t : ℕ} {U : Ultrafilter (Stage u v c)}

namespace FlagLimits.Sampling

open FlagMetric Ranks

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]
variable {Y : ℕ → Restrictions A} {D : Register.Ensemble A u v c}

/-- Apply the geometric inequalities before taking a weighted mean. -/
theorem Observes.distance_le {P : Sampling D U} {x : ∀ q, Fin (D.n q) → Part → ℝ}
    (h : P.Observes Y n t x) (hU : Tendsto Stage.world U.toFilter World.good) (hn : 0 < n)
    {N : ℝ} (hc : ∀ᶠ q in U.toFilter, Register.Fits (M := q.world) u A q.i N)
    {d : ℕ} (hd : n ≤ d) :
    ∀ᶠ q in U.toFilter, ∀ i, x q i .distance ≤
      ((t : ℝ)^2 + 1) * (((d : ℝ)^2 + 1) * N) := by
  filter_upwards [h, hc, hU.eventually Rules.event, hU.eventually Discard.event,
    hU.eventually Chord.event] with q hw hb hr hk hg
  let : World := q.world
  let : Rules q.world := hr
  let : Discard q.world := hk
  let : Chord q.world := hg
  obtain ⟨hq, F, hx⟩ := hw
  intro i
  rw [← hx i]
  have hv := (P.points q hq i).valid F hn hb hd
  rw [square, sub_eq_add_neg, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hv.cap (sq_nonneg _))
      (neg_le.mp (hv.bounded (.signal t)).1)

end FlagLimits.Sampling

namespace MeasuredFlags

open Flags DigitBlocks
open FlagLimits (Part)

variable {Γ : ℕ → Type*} {s : ∀ i, WeightedSample (Γ i) n}
variable {r : ℕ → Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
variable {N : ℕ}

/-- The order bound for this register controls each of its probes. -/
theorem Sees.distance_le {X : Points r w u v c} {e : Steps r}
    {σ : FlagLimits.Sampling (paired r s X).both U} {x : Stage u v c → Fin n → Part → ℝ}
    (h : Sees (P := paired r s X) e σ t x)
    (hU : Tendsto Stage.world U.toFilter World.good) (sq : ∀ j, u j = w j ^ 2)
    (ho : Orders (fun k => (r k).A) (fun k => (r k).B) w (indices hU) N)
    {b : ℕ} (hb : e.n ≤ b) :
    ∀ᶠ q in U.toFilter, ∀ i, x q i .distance ≤
      ((t : ℝ)^2 + 1) * (((b : ℝ)^2 + 1) * ((N : ℝ) + 1)) :=
  FlagLimits.Sampling.Observes.distance_le h hU e.pos
    (uniform hU (ho.total (.of_forall sq))) hb

variable {h d : ℕ} {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]

/-- The longest of the five flags has four more levels than the diagram. -/
theorem Probes.distance_le {X : Points p.r w u v c} {Y : Points a w u v c}
    {x : Stage u v c → Fin n → Coordinates h d → ℝ}
    (b : Probes p s X Y U t x) (hU : Tendsto Stage.world U.toFilter World.good)
    (sq : ∀ j, u j = w j ^ 2) (hm : Orders p.A p.B w (indices hU) N)
    (ha : Orders (fun k => (a k).A) (fun k => (a k).B) w (indices hU) N)
    (j : Reference h d) :
    ∀ᶠ q in U.toFilter, ∀ i, x q i (j, .distance) ≤
      ((t : ℝ)^2 + 1) * (((↑(p.s + 4) : ℝ)^2 + 1) * ((N : ℝ) + 1)) := by
  have h₁ : 1 ≤ p.s + 4 := by omega
  cases j with
  | H => exact b.H.distance_le hU sq ha h₁
  | F => exact b.F.distance_le hU sq hm (show p.s + 2 ≤ p.s + 4 by omega)
  | E => exact b.E.distance_le hU sq hm h₁
  | graph => exact b.graph.distance_le hU sq hm h₁
  | V ν => exact (b.V ν).distance_le hU sq hm le_rfl

end MeasuredFlags
end
end SectionConjecture.LogBound
