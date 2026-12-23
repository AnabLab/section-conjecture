import SectionConjecture.LogBound.MeasuredFlags.Orders
import SectionConjecture.LogBound.Flags.Registers
import SectionConjecture.LogBound.Register.Complex
import SectionConjecture.LogBound.Shear.Zero

/-!
# The two marginal lengths on ordinary subgroup sequences

Lemmas 17.1 and 17.3. The same construction applies to the
common and arc registers, without identifying their states or
their subgroup sequences.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Ranks Flags
open Shear (twice whole)
open Active Active.Stage

variable {u v w : ℕ → ℕ} {c N : ℕ} {U : Ultrafilter (Stage u v c)}
variable {r : ℕ → Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]

/-- One product object for each entry of the shared average. -/
abbrev States (r : ℕ → Registers) [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
    (w u v : ℕ → ℕ) (c : ℕ) :=
  Shear.Product (fun j => (r (w j)).A) (fun j => (r (w j)).B) u v c

/-- Scale and size control, and compatibility with the original
inclusion of the scalar register. No condition on a restricted
subgroup is needed here. -/
structure Ready (P : States r w u v c) (hU : Tendsto Stage.world U.toFilter World.good)
    (N : ℕ) : Prop where
  square : ∀ᶠ j in indices hU, u j = w j ^ 2
  orders : Orders (fun k => (r k).A) (fun k => (r k).B) w (indices hU) N
  inclusion : ∀ᶠ q in U.toFilter, P.Compatible (fun i => (r (w i)).f) q

/-- All the first-register readings and scalar readings on these
states. The pair comparison and Hot inequality apply to the
first register before and after each ordinary projection. -/
structure Values (P : States r w u v c) (hU : Tendsto Stage.world U.toFilter World.good) where
  m : Restrictions (fun k => (r k).A) → ℝ
  n : Restrictions (fun k => (r k).B) → ℝ
  pair : Pair m
  hot : Hot ((indices hU).map w) m
  first : ∀ X, Tendsto (Register.reading P.left (Register.both w X)) U.toFilter (𝓝 (m X))
  second : ∀ Y, Tendsto (Register.reading P.right (Register.both w Y)) U.toFilter (𝓝 (n Y))

variable {P : States r w u v c} {hU : Tendsto Stage.world U.toFilter World.good}

/-- Both marginal limits exist on the original outer ultrafilter. -/
theorem Ready.values (b : Ready P hU N) : Nonempty (Values P hU) := by
  obtain ⟨m, _, _, ⟨pair⟩, hot, hm⟩ :=
    Register.complex (A := fun k => (r k).A) (w := w) hU P.left b.square
      (b.orders.first b.square)
  obtain ⟨n, _, _, _, _, hn⟩ :=
    Register.complex (A := fun k => (r k).B) (w := w) hU P.right b.square
      (b.orders.second b.square)
  exact ⟨m, n, pair, hot, fun X => (hm X).2, fun Y => (hn Y).2⟩

/-- The same order exponent controls the cost for every product chart. -/
theorem Ready.fits (b : Ready P hU N) :
    ∀ᶠ q in U.toFilter, Register.Fits (M := q.world) u
      (whole (fun j => (r (w j)).A) (fun j => (r (w j)).B)) q.i ((N : ℝ) + 1) :=
  uniform hU (b.orders.total b.square)

end
end SectionConjecture.LogBound.MeasuredFlags
