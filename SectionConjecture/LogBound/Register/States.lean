import SectionConjecture.LogBound.Register.Mass

/-!
# Restricting one state at every stage

Section 15 (`sec:metric`). All subgroup tests in the ordinary system
are on the very same nonstandard state at a stage.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Register

open Active Active.Stage Ranks

noncomputable section

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
variable {u v : ℕ → ℕ} {c : ℕ}
variable {X Y : Restrictions A}

/-- The point used for all restrictions of the register at the index i. -/
structure State [M : World] [Arith M] [ExactWireKit M]
    (u : ℕ → ℕ) (A : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
    (i : ★ ℕ) where
  lattice : ValuedLattice (sLog (value u i))
  point : lattice.Obj (wire A i)

/-- Stages of the single sequence. The ambient lattice can vary. -/
abbrev Family (A : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)]
    (u v : ℕ → ℕ) (c : ℕ) :=
  ∀ q : Stage u v c, State (M := q.world) u A q.i

namespace Single

/-- The finite reading at one stage. -/
def reading (D : Family A u v c) (X : Restrictions A) (q : Stage u v c) : ℝ :=
  let : World := q.world
  st (amount (D q).point X)

variable {U : Filter (Stage u v c)} (hU : Tendsto Stage.world U World.good)

include hU

theorem limited {N : ℝ} (hc : ∀ᶠ q in U, Fits (M := q.world) u A q.i N)
    (X : Restrictions A) :
    ∀ᶠ q in U, ∀ D : Family A u v c,
      let : World := q.world
      Limited (amount (D q).point X) ∧ reading D X q ∈ Set.Icc 0 N := by
  filter_upwards [hc, hU.eventually (injection X)] with q h inj
  intro D
  let : World := q.world
  have j := inj q.i
  have lim := size_limited (pull (inc X q.i) (D q).point) (j.narrow q.scale.log.nonneg h.1)
  have low := Limited.zero.st_mono lim (size_nonneg _)
  rw [st_zero] at low
  have up : amount (D q).point X ≤ (wire A q.i).mass (sLog (value u q.i)) := by
    unfold amount
    rw [← size_push_inj j]
    exact (size_mono (push_pull_le ..)).trans (size_le _)
  exact ⟨lim, low, (lim.st_mono h.1 up).trans h.2⟩

theorem order {N : ℝ} (hc : ∀ᶠ q in U, Fits (M := q.world) u A q.i N)
    (h : X ≤ Y) :
    ∀ᶠ q in U, ∀ D : Family A u v c, reading D X q ≤ reading D Y q := by
  filter_upwards [limited hU hc X, limited hU hc Y, hU.eventually (mono h)]
    with q hx hy eq
  intro D
  let : World := q.world
  exact (hx D).1.st_mono (hy D).1 (eq (D q).point)

theorem balance {N : ℝ} (hc : ∀ᶠ q in U, Fits (M := q.world) u A q.i N)
    (X Y : Restrictions A) :
    ∀ᶠ q in U, ∀ D : Family A u v c,
      reading D X q + reading D Y q ≤
      reading D (X ⊓ Y) q + reading D (X ⊔ Y) q := by
  filter_upwards [limited hU hc X, limited hU hc Y, limited hU hc (X ⊓ Y),
    limited hU hc (X ⊔ Y), hU.eventually (supermod X Y)] with q hx hy hi hs eq
  intro D
  let : World := q.world
  have t := ((hx D).1.add (hy D).1).st_mono ((hi D).1.add (hs D).1) (eq (D q).point)
  rw [(hx D).1.st_add (hy D).1, (hi D).1.st_add (hs D).1] at t
  exact t

theorem hot {N : ℝ} (hc : ∀ᶠ q in U, Fits (M := q.world) u A q.i N)
    (h : X ≤ Y) {r : ℝ} (hx : Tendsto (indexCost u X Y) (indices hU) (𝓝 r)) :
    ∀ᶠ q in U, ∀ D : Family A u v c, reading D Y q ≤ reading D X q + q.read (indexCost u X Y) := by
  filter_upwards [limited hU hc X, limited hU hc Y,
    difference hU h hx, hU.eventually (increase h)] with q hx hy eq e
  intro D
  let : World := q.world
  have up := e (D q).point
  rw [eq] at up
  have t := (hy D).1.st_mono ((hx D).1.add (Limited.map_real realEmbed _)) up
  rw [(hx D).1.st_add (Limited.map_real realEmbed _), st_map_real] at t
  exact t

end Single
end

end SectionConjecture.LogBound.Register
