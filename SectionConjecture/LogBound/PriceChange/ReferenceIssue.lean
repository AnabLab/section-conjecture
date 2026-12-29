import SectionConjecture.LogBound.PriceChange.ReferencePiece
import SectionConjecture.LogBound.PriceChange.TerminalPieces

/-!
# The arithmetic unit for a path in the original coordinates

Trchoice 65–107 and 407–425, trcal 449–495. Both endpoint
permutations are included in the unit at the original arithmetic
price. Evaluation at the common port gives the full gate matrix.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}

namespace Schedule

open Filter CAT ShiftedLattice

variable {m : ℕ} {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale)
    (p : ∀ j, GL s.Wire (ZMod n) →* Perm (Y j))
    (v : Fin (m + 2) → ℕ → s.Q → ℂ)
    (a b : ∀ t j, Endpoint n (point (v t j)))

local notation "M₀" j:max => Safe.post (transportModes c orders r j)
local notation "raw₀" => (M₀ 0 ◇ Y ⇝ M₀ 0 ◇ Y)

variable {J K : Type} [Field K] [NumberField K] {e : J → ℕ+} (j : ℕ)

local notation "page₀" => ((M₀ m ◇ Y) j)
local notation "slot₀" => (Fin (Calendar.width orders r j) × Y j)

/-- Install the two endpoint changes on the stored path. -/
def referencePiece (arc : Bool) (u : Piece K e page₀) : Piece K e page₀ :=
  let f (t : Fin (m + 2)) :=
    pageTurn c orders r j Y (p j) m (marking n (v t j)) (roots arc (vertex v a b j t))
  u.changeEnds (f (Fin.last (m + 1))) (f 0)

/-- Both changes have zero price. -/
theorem referencePiece_cost (arc : Bool) (u : Piece K e page₀) :
    (referencePiece c orders r Y p v a b j arc u).cost = u.cost :=
  Piece.changeEnds_cost _ _ _

variable [Fintype J] {port : Port J K .arch}

/-- Evaluation includes both independent changes, with the output
permutation undone on the left. -/
theorem referencePiece_reads (g : Bool → Fin (m + 1) → raw₀) (arc : Bool)
    {u : Piece K e page₀}
    (read : u.Reads port ((gate c orders r Y (g arc) (m := m) id).mat j)) :
    (referencePiece c orders r Y p v a b j arc u).Reads port
      ((referenceGate c orders r Y p v a b g arc).mat j) := by
  let f (t : Fin (m + 2)) :=
    pageTurn c orders r j Y (p j) m (marking n (v t j)) (roots arc (vertex v a b j t))
  unfold referenceGate endpointTurn
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq]
  exact read.changeEnds (f (Fin.last (m + 1))) (f 0)

variable (axes : Fin (m + 1) → s.Q) (w : Fin (m + 1) → s.Code)
    (h : ∀ t, Admissible μ (vertex v a b j t.succ) (vertex v a b j t.castSucc) (axes t) (w t))

local notation "route₀" =>
  Sigma.snd (ofSteps (Calendar.width orders r j) (vertex v a b j) axes w h id)

/-- Step readings on a marked path give the reference gate at the
same port, with the fold of the original prices in their issued order. -/
theorem referencePiece_of_steps (g : Bool → Fin (m + 1) → raw₀) (arc : Bool)
    (marked : Marked c orders r j Y (p j) (g arc) arc route₀)
    (u : Fin (m + 1) → Piece K e slot₀) :
    let full := terminal c orders r j Y (p j) route₀ ((route₀).partsOfPieces u)
    let out := referencePiece c orders r Y p v a b j arc full
    out.cost = (List.ofFn (fun t => (u t).cost)).foldr GrowthBudget.merge 0 ∧
      ∀ p' : Port J K .arch, (∀ t, (u t).Reads p' ((g arc t).mat j)) →
        out.Reads p' ((referenceGate c orders r Y p v a b g arc).mat j) := by
  intro full out
  constructor
  · dsimp only [out]
    rw [referencePiece_cost]
    dsimp only [full, terminal, Piece.relabel]
    rw [Path.cost_eq, costs_partsOfPieces]
  · intro p' read
    have tags : (route₀).tags = id := ofSteps_tags _ _ _ _ _ _
    have path := terminal_reads_pieces orders r j c Y (p j) route₀ u marked
      (v := p') (by rw [tags]; exact read)
    rw [tags] at path
    exact referencePiece_reads c orders r Y p v a b j g arc path

end Schedule
end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
