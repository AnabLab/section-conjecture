import SectionConjecture.LogBound.MeasuredFlags.Slots
import SectionConjecture.LogBound.MeasuredFlags.Interior
import SectionConjecture.LogBound.FlagLimits.Observed

/-!
# All five references on one fixed set of slots

Sections 16–17 and Theorem 19.1 (`thm:pair5`). The only
request-dependent reference is V. The two registers share the
weights, and a single sampling of the common register is used
for F, E, the graph and every V.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Active Active.Stage Flags DigitBlocks
open FlagLimits (Part fromSquares)

/-- References indexed exactly by the probes at infinity. -/
inductive Reference (h d : ℕ)
  | H | F | E | graph
  | V (ν : Request h d)
  deriving DecidableEq

variable {h d : ℕ}

instance : Fintype (Reference h d) :=
  ⟨{.H, .F, .E, .graph} ∪ Finset.univ.image .V, by intro i; cases i <;> simp⟩

/-- Select the common probe, or the hyperplane of the given request. -/
def Reference.probe (ν : Request h d) : Test → Reference h d
  | .H => .H
  | .F => .F
  | .E => .E
  | .graph => .graph
  | .V => .V ν

/-- The finite list of linear measurements. -/
abbrev Coordinates (h d : ℕ) := Reference h d × Part

variable {u v w : ℕ → ℕ} {c n t : ℕ} {U : Ultrafilter (Stage u v c)}
variable {Γ : ℕ → Type*} {s : ∀ i, WeightedSample (Γ i) n}

/-- A point in each slot of the pair of registers. Slots outside
the finite list are unused. -/
abbrev Points (r : ℕ → Registers) [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
    (w u v : ℕ → ℕ) (c : ℕ) :=
  ℕ → ∀ q : Stage u v c, Shear.Two (M := q.world)
    (fun i => (r (w i)).A) (fun i => (r (w i)).B) u q.i

variable {r : ℕ → Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]

/-- Both margins of these points have the assigned stage weights. -/
def paired (r : ℕ → Registers) [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
    (s : ∀ i, WeightedSample (Γ i) n) (X : Points r w u v c) : States r w u v c :=
  WeightedSample.product s X

/-- One reference observed in each selected slot. -/
def Sees (e : Steps r) {P : States r w u v c} (σ : FlagLimits.Sampling P.both U)
    (t : ℕ) (x : ∀ q, Fin (P.n q) → Part → ℝ) : Prop :=
  σ.Observes (fun j => Register.both w (e.Y j)) e.n t x

variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]

/-- Pointwise identifications before the finite weighted sum.
The same measured representatives must work for all common tests. -/
structure Probes (p : Diagram h d) [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
    (s : ∀ i, WeightedSample (Γ i) n) (X : Points p.r w u v c) (Y : Points a w u v c)
    (U : Ultrafilter (Stage u v c)) (t : ℕ)
    (x : Stage u v c → Fin n → Coordinates h d → ℝ) where
  centre : FlagLimits.Sampling (paired p.r s X).both U
  arc : FlagLimits.Sampling (paired a s Y).both U
  H : Sees (Steps.H a) arc t (fun q i j => x q i (.H, j))
  F : Sees (Steps.F p) centre t (fun q i j => x q i (.F, j))
  E : Sees (Steps.E p.r) centre t (fun q i j => x q i (.E, j))
  graph : Sees (Steps.graph p.r) centre t (fun q i j => x q i (.graph, j))
  V : ∀ ν, Sees (Steps.V p ν) centre t (fun q i j => x q i (.V ν, j))

/-- Form the weighted profile of one flag with the actual standard
parts of the selected weights. -/
theorem Sees.weighted {X : Points r w u v c} {e : Steps r}
    {σ : FlagLimits.Sampling (paired r s X).both U} {x : Stage u v c → Fin n → Part → ℝ}
    (h : Sees (P := paired r s X) e σ t x)
    (hU : Tendsto Stage.world U.toFilter World.good) :
    ∃ z : Run σ e, ∀ᶠ q in U.toFilter,
      z.target t q = fromSquares (fun j => ∑ i, WeightedSample.stageWeight s q i * x q i j) := by
  obtain ⟨z, hz⟩ := FlagLimits.Sampling.Observes.run h
  refine ⟨z, ?_⟩
  filter_upwards [hz, WeightedSample.weights_agree s hU] with q hq he
  rw [← he]
  exact hq

/-- The averaged measurement of every requested reference comes
from a chart with exactly the given points and weights. -/
theorem Probes.charts {X : Points p.r w u v c} {Y : Points a w u v c}
    {x : Stage u v c → Fin n → Coordinates h d → ℝ}
    (b : Probes p s X Y U t x) (hU : Tendsto Stage.world U.toFilter World.good) :
    ∃ z : Charts p (paired p.r s X) (paired a s Y) U, ∀ ν j, ∀ᶠ q in U.toFilter,
      z.raw ν j t q = fromSquares (fun k =>
        ∑ i, WeightedSample.stageWeight s q i * x q i (Reference.probe ν j, k)) := by
  obtain ⟨H, hH⟩ := b.H.weighted hU
  obtain ⟨F, hF⟩ := b.F.weighted hU
  obtain ⟨E, hE⟩ := b.E.weighted hU
  obtain ⟨g, hg⟩ := b.graph.weighted hU
  choose V hV using fun ν => (b.V ν).weighted hU
  refine ⟨⟨b.centre, b.arc, H, F, E, g, V⟩, fun ν j => ?_⟩
  cases j
  · exact hH
  · exact hF
  · exact hE
  · exact hg
  · exact hV ν

end
end SectionConjecture.LogBound.MeasuredFlags
