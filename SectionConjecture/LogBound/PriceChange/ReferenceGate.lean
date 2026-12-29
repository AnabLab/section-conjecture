import SectionConjecture.LogBound.PriceChange.ReferenceTurns
import SectionConjecture.LogBound.PriceChange.PlayedPath

/-!
# The gate in the logarithmic endpoint coordinates

Trcal 449–495 and pojunction 154–201. Restore the prescribed markings
at the input of the paid gate and undo them at the output. The two
choices give the same action on every stable cell.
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

/-- Turn to the chosen roots on one outer page. -/
def endpointTurn (arc : Bool) (t : Fin (m + 2)) : M₀ m ◇ Y ⇝ M₀ m ◇ Y :=
  MatrixIso.perm fun j => pageTurn c orders r j Y (p j) m (marking n (v t j))
    (roots arc (vertex v a b j t))

/-- The extra mode coordinates are untouched by this endpoint turn. -/
theorem endpointTurn_eq (arc : Bool) (t : Fin (m + 2)) :
    endpointTurn c orders r Y p v a b arc t =
      idG ⨷ turn p (v t) (fun j => roots arc (vertex v a b j t)) := by
  unfold turn
  rw [MatrixIso.perm_idG, MatrixIso.perm_par]
  rfl

/-- The gate in the coordinates of the original logarithms. -/
def referenceGate (g : Bool → Fin (m + 1) → raw₀) (arc : Bool) : M₀ m ◇ Y ⇝ M₀ m ◇ Y :=
  (endpointTurn c orders r Y p v a b arc (Fin.last (m + 1)) ⨟ gate c orders r Y (g arc) id) ⨟
    invG (endpointTurn c orders r Y p v a b arc 0)

/-- At any day on which the two schedules are marked, the gate matrices
in logarithmic coordinates are identical. -/
theorem referenceGate_mat (g : Bool → Fin (m + 1) → raw₀)
    (axes : Fin (m + 1) → s.Q) (w : Fin (m + 1) → s.Code) (j : ℕ)
    (h : ∀ t, Admissible μ (vertex v a b j t.succ) (vertex v a b j t.castSucc) (axes t) (w t))
    (marked : ∀ arc, Marked c orders r j Y (p j) (g arc) arc
      (ofSteps (Calendar.width orders r j) (vertex v a b j) axes w h id).2)
    (hv : Radicals.Tame n μ) :
    (referenceGate c orders r Y p v a b g true).mat j =
      (referenceGate c orders r Y p v a b g false).mat j := by
  let l := (ofSteps (Calendar.width orders r j) (vertex v a b j) axes w h id).2
  have eq := gate_in_reference c orders r j Y (p j) g l marked hv
    (marking n (v (Fin.last (m + 1)) j)) (marking n (v 0 j))
  have tags : l.tags = id := ofSteps_tags _ _ _ _ _ _
  rw [tags] at eq
  unfold referenceGate endpointTurn
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_seq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact eq

/-- The gate equality holds on every stable input. Only the marked
comparison on a set of days in the filter is needed. -/
theorem referenceGate_run [InterpolationSystem] (g : Bool → Fin (m + 1) → raw₀)
    (axes : Fin (m + 1) → s.Q) (w : Fin (m + 1) → s.Code) (hv : Radicals.Tame n μ)
    (marked : ∀ᶠ j in c.pod.W.thermalScale.U,
      ∃ h : ∀ t, Admissible μ (vertex v a b j t.succ) (vertex v a b j t.castSucc) (axes t) (w t),
        ∀ arc, Marked c orders r j Y (p j) (g arc) arc
          (ofSteps (Calendar.width orders r j) (vertex v a b j) axes w h id).2)
    (x : Stable (Cell c.pod.W) (M₀ m ◇ Y)) :
    run (referenceGate c orders r Y p v a b g true) x =
      run (referenceGate c orders r Y p v a b g false) x := by
  apply Stable.run_congr
  intro V z
  apply MatrixIso.run_congr
  filter_upwards [marked] with j hj
  obtain ⟨h, both⟩ := hj
  rw [referenceGate_mat c orders r Y p v a b g axes w j h
    both hv]

end Schedule
end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
