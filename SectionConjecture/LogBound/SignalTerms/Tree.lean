import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Evaluation

/-!
# Geodesic instructions in signal units

Lemma 22.1 (`lem:compile5`), last paragraph. A branch here is a
branch of the tree of block operators. Its size has no dependence
on the number of markings, frequencies, or window positions.
Use the two-chain mesh of [S] with a scaled cutoff at each node.
-/

namespace SectionConjecture.LogBound.SignalTerms

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel
open Pairing ShiftedLattice CAT
open Filter Topology

variable {α : Type} {R H δ : ℝ}

/-- A geodesic instruction before any choice of scale or realization. -/
inductive Tree (α : Type) where
  | leaf (a : α)
  | mix (u v : Tree α) (t : unitInterval)

namespace Tree

/-- An additive allowance for one clipping at each leaf and one mesh
at each non-leaf. -/
def cost : Tree α → ℕ
  | .leaf _ => 1
  | .mix u v _ => 1 + (u.cost + v.cost)

/-- Resulting half-width of the order interval, in signal units. -/
def width (H δ : ℝ) : Tree α → ℝ
  | .leaf _ => H
  | .mix u v _ => δ + (u.width H δ + v.width H δ)

/-- Compile all shifts at the common raw scale. The distinguished
letter `o` will be played by the identity gate. -/
def term (o : α) (H δ R : ℝ) : Tree α → Term α
  | .leaf a => (Term.leaf a 0).guard o (R * H)
  | .mix u v t => Term.blend o (R * u.width H δ) (R * v.width H δ) (R * δ)
      (u.term o H δ R) (v.term o H δ R) t

/-- Every intermediate result is enclosed in a strip of prescribed width. -/
theorem sealed (T : Tree α) (o : α) (hH : 0 ≤ H) (hδ : 0 < δ) (hR : 0 < R) :
    Term.Sealed o (R * T.width H δ) (T.term o H δ R) := by
  induction T with
  | leaf a => exact Term.sealed_guard (mul_nonneg hR.le hH)
  | mix u v t hu hv =>
    rw [width, mul_add, mul_add]
    exact hu.blend hv (mul_pos hR hδ) t

variable {X : Type*} [MetricSpace X] [Space X]

/-- The intended point without clipping or discretization. -/
def value (f : α → X) : Tree α → X
  | .leaf a => f a
  | .mix u v t => chord (u.value f) (v.value f) t

/-- Uniform perturbation of the intended leaves costs at most
the same perturbation at the output. -/
theorem perturb (T : Tree α) {f g : α → X} {ε : ℝ} (h : ∀ a, dist (f a) (g a) ≤ ε) :
    dist (T.value f) (T.value g) ≤ ε := by
  induction T with
  | leaf a => exact h a
  | mix u v t hu hv =>
    rw [value, value]
    refine (dist_chord_le ..).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr t.property.2))
      (mul_le_mul_of_nonneg_left hv t.property.1)).trans_eq (by ring)

variable [Lattice X] [Book X] [Priced X]

/-- The same mesh instruction is valid in every call book, even
when the scale varies and the leaf gates are different. -/
theorem approximate (T : Tree α) {o : α} {f : α → X} (hH : 0 ≤ H)
    (hδ : 0 < δ) (hR : 0 < R)
    (hf : ∀ a, dist (f a) (clip (f a) (f o) (R * H)) ≤ R * δ) :
    dist ((T.term o H δ R).read f) (T.value f) ≤ R * δ * T.cost := by
  induction T with
  | leaf a =>
    rw [term, value, Term.read_guard, cost, Nat.cast_one, mul_one, dist_comm]
    change dist (f a) (clip (shift (f a) 0) (f o) _) ≤ _
    rw [shift_zero]
    exact hf a
  | mix u v t hu hv =>
    rw [term, value, cost, Nat.cast_add, Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_add]
    have hm := Term.dist_read_blend (u.sealed o hH hδ hR) (v.sealed o hH hδ hR)
      (mul_pos hR hδ) t f
    refine (dist_triangle _ _ _).trans (add_le_add hm ((dist_chord_le ..).trans ?_))
    exact add_le_add ((mul_le_of_le_one_left dist_nonneg (sub_le_self 1 t.property.1)).trans hu)
      ((mul_le_of_le_one_left dist_nonneg t.property.2).trans hv)

end Tree

end
end SectionConjecture.LogBound.SignalTerms
