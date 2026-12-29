import SectionConjecture.LogBound.MarkedWindows.OriginalReceiver
import SectionConjecture.LogBound.ValuedWindow.Bookkeeping

/-!
# Valued samples at the original relative positions

Trchoice 371–425 and trmean 239–253. The receiver is indexed by
the cloud itself. Reading the reversed program changes neither
the sample nor the marked slot. Only the H positions use the
inverse of the permutation of the matched receiver.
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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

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

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

open Volume
variable {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]
    {n n' r : ℕ} {α : Type} {f g : Term α}
    (a : Fin r → Row b K C i h d P (β.envₚ s p) X)
    (o : Fin n ≃ Fin r × Fin P) (e : Equiv.Perm (Fin n)) (j : Test)
    (A : ∀ t, (a t).Program f g) (c : ∀ t, (a t).Calculation)
    (len : n' = n)

local notation "run₀" => relList a o e j A c

/-- Evaluate both prices of an original receiver at a cloud index.
The slot maps are part of `relList`, including the order at H. -/
def receiverObservation (dir : Bool) (t : ℝ) (l : ℕ) : Volume.Terms n' :=
  if dir then
    ⟨fun i => (run₀ (Fin.cast len i)).forward.plus t l,
     fun i => (run₀ (Fin.cast len i)).forward.minus t l⟩
  else
    ⟨fun i => (run₀ (Fin.cast len i)).backward.plus t l,
     fun i => (run₀ (Fin.cast len i)).backward.minus t l⟩

set_option maxHeartbeats 400000 in
/-- The same trial samples both directions at the given price. The
alignment transports the whole program to the required length and width. -/
theorem receiver_samples {P' : ℕ} [NeZero P'] (width : P' = P)
    {U : Ultrafilter ℕ} (hU : U = β.U) (t : ℝ) :
    let recv := alignLocal len width run₀
    ValuedWindow.Samples U (fun i => (recv i).forward) t
      (receiverObservation a o e j A c len true t) ∧
    ValuedWindow.Samples U (fun i => (recv i).backward) t
      (receiverObservation a o e j A c len false t) := by
  subst U n' P'
  exact ⟨ValuedWindow.Samples.ofEval (fun i => (run₀ i).forward)
      (fun _ => id) (fun _ => tendsto_id),
    ValuedWindow.Samples.ofEval (fun i => (run₀ i).backward)
      (fun _ => id) (fun _ => tendsto_id)⟩

/-- The internal price at the marked slot, before either of the
last gates. Both directions use the same window. -/
def internalObservation (dir : Bool) (t : ℝ) (l : ℕ) (z : Fin r × Fin P) : ℝ :=
  if dir then
    (ValuedWindow.strike (ValuedReading.atWindow z.2 (A z.1).code.family) t).minus l
  else
    (ValuedWindow.strike
      (ValuedReading.atWindow z.2 (Reverse.flipFinite (A z.1).code).family) t).minus l

local notation "obs₀" => receiverObservation a o e j A c len
local notation "inside₀" => internalObservation a A

/-- Undo the physical relabelling and the length transport. This
is the negative observation to compare with the common internal
bank, including when the positive reading is at the arc. -/
theorem receiver_minus (dir : Bool) (t : ℝ) (l : ℕ) (k : Fin n') :
    (obs₀ dir t l).minus k =
      inside₀ dir t l (o (FlagReceivers.slot e j (Fin.cast len k))) := by
  cases dir <;> rfl

/-- Use precisely the order of the issued receiver. -/
theorem receiver_minus_at (dir : Bool) (t : ℝ) (l : ℕ) (k : Fin n') (π : Equiv.Perm (Fin n'))
    (perm : ∀ i, e (Fin.cast len i) = Fin.cast len (π i)) :
    (obs₀ dir t l).minus (if j = .H then π k else k) =
      inside₀ dir t l (o (Fin.cast len k)) := by
  rw [receiver_minus]
  by_cases hj : j = .H
  · rw [ite_eq_left hj, FlagReceivers.slot, ite_eq_left hj, ← perm, Equiv.symm_apply_apply]
  · rw [ite_eq_right hj, FlagReceivers.slot, ite_eq_right hj]

end
end SectionConjecture.LogBound.MarkedWindows
