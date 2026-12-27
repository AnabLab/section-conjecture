import SectionConjecture.LogBound.MarkedWindows.Costs
import SectionConjecture.LogBound.PassiveWindows.Costs
import SectionConjecture.LogBound.PriceRows.Align

/-!
# Paying the receiver on the same grid as the source

Trmean 37–109 and trchoice 371–425. Round both sealed terms and
both clipping radii. Preserve the reset, terminal and transfer gates
of every original program, in particular the reset of the arc tests.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

open FlagReceivers Volume WindowErrors
attribute [local instance] Row.ne Operands.lattice Operands.book Operands.metric Operands.priced

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

open PriceRows

variable {α : Type} {u v : Term α} {a : Row b K C i h d P (β.envₚ s p) X}
    (A : a.Program u v) (l : ℕ) (δ : ℝ)

/-- The unstruck receiver program at the price grid of the issued row. -/
def Row.Program.onGrid : a.Program (alignTerm l δ u) (alignTerm l δ v) where
  code := {
    bank := A.code.bank
    mild := A.code.mild
    V := A.code.V
    r := fun j => align l δ (A.code.r j)
    g := A.code.g
    hg := A.code.hg
    o := A.code.o
    ho := A.code.ho
    left := alignTerm_sealed l δ A.code.left
    right := alignTerm_sealed l δ A.code.right }
  reset := A.reset
  last := A.last
  transfer := A.transfer

variable {δ} [Fact l.Prime]

theorem Row.Program.grid_dist (hd : 0 < δ) (j : Test) (w : Term α) :
    dist ((A.receiver j).output w)
        (((A.onGrid l δ).receiver j).output (alignTerm l δ w)) ≤ δ := by
  change dist (w.read A.leaves) ((alignTerm l δ w).read A.leaves) ≤ δ
  rw [dist_comm]
  exact alignTerm_dist l hd w A.leaves

variable {r : ℕ} {rows : Fin r → Row b K C i h d P (β.envₚ s p) X}
    {j : Test} {plan : ∀ t, (rows t).Program u v}
    {profile : EndpointFlags.Profile (β.envₚ s p)} {R σ η : ℝ}

/-- One common grid step for the two approximations before the
receiver transport is repeated at the copied length. -/
theorem Paid.onGrid (h : Paid rows j plan profile R η)
    (hd : 0 < δ) (hη : 0 ≤ η) (hR : 0 < R) (fee : η * R + δ ≤ σ * R) :
    Paid rows j (fun t => (plan t).onGrid l δ) profile R σ := by
  have bound {x y : Fin r → ℝ} (hx : ∀ t, 0 ≤ x t) (hxy : ∀ t, x t ≤ y t + δ)
      (hy : ∑ t, y t ^ 2 ≤ r * (η * R) ^ 2) :
      ∑ t, x t ^ 2 ≤ r * (σ * R) ^ 2 := by
    exact (PassiveWindows.sum_sq_le_add (z := fun _ => δ)
      (mul_nonneg hη hR.le) hd.le hx hxy hy (by simp)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fee 2) (by positivity))
  constructor
  · refine bound (fun _ => dist_nonneg) (fun t => ?_) h.1
    exact (dist_triangle _ _ _).trans
      (add_le_add_right ((plan t).grid_dist l hd j u) _)
  · refine bound (fun _ => dist_nonneg) (fun t => ?_) h.2
    exact (dist_triangle _ _ _).trans
      (add_le_add_right ((plan t).grid_dist l hd j v) _)

end
end SectionConjecture.LogBound.MarkedWindows
