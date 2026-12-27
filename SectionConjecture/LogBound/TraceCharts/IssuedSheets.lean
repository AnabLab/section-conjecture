import SectionConjecture.LogBound.TraceCharts.SheetOrders
import SectionConjecture.LogBound.JointPlan.Centres.GenericIssue

/-!
# Both sheet orders at the lengths of the actual issued banks

Trchoice 348–425. The packet compiler computes degrees generically.
Only the marking count is transported. The underlying lift, frame index
and window remain those of the original enumeration over the spread.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SpreadSheets.Family

open OAI.NumberTheory.Transcendence PeriodBounds
open TorusCharts JointPlan.Centres OperandLetters

variable {B E S K : Type} [CommRing B] [IsDomain B] [CommRing E] [Nontrivial E]
  {φ : B →+* E} {h d : ℕ} {A : Type} [Fintype A]
  (b : Family φ h d A) (ξ : E →+* ℂ)
  [CommRing S] [Algebra S E] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]
  [Field K] [IsAlgClosed K]
  (P : LiftPairing (S := S) E K) (delay : ℕ → ℕ) {k : ℝ} (hk : 1 < k) (i : ℕ)
  (ν : Request h d) (y : A) (exts : ∀ l j, (b.factor ν y l j).Extends K)
  (s : SpreadFrames (Base φ) h d A) (hs : s = b.spread ξ)
  (n : ℕ+) (hn : (n : ℕ) = Module.finrank S E)

attribute [local instance] domain fibreFintype LiftPairing.fibreNonempty

local notation "actual" => SpreadFrames.table (b.spread ξ)
  (Subtype.mk (Module.finrank S E) (LiftPairing.degree_pos (E := E) (P.common i)) : ℕ+)
local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table (SpreadFrames.generic s) n

omit [Algebra.Etale S E] in
include hs hn in
/-- The same marking count, before choosing a window length. -/
theorem issued_marks (m : ℕ) :
    ((issued).terms delay hk).marks m ν y = ((actual).terms delay hk).marks m ν y := by
  have h : n = ⟨Module.finrank S E, LiftPairing.degree_pos (E := E) (P.common i)⟩ :=
    Subtype.ext hn
  rw [SpreadFrames.generic_table, hs, h]

variable (u : P.Γ i → E →+* K) (m windows : ℕ)

/-- The two inputs `oa` and `ob` to a success witness can be read at the
original bank length. Use the ordinary lift for one and the paired lift for
the other. Both orders are fixed before a success. -/
def atIssue :
    Fin ((((issued).terms delay hk).marks m ν y : ℕ) * windows) ≃
      (Σ x, b.Tuples ν y (u x)) × Fin windows :=
  (finCongr (congrArg (fun c : ℕ+ => (c : ℕ) * windows)
    (b.issued_marks ξ P delay hk i ν y s hs n hn m))).trans
      (b.positions ξ ν y exts P delay hk i u m windows)

local notation "pos" => b.atIssue ξ P delay hk i ν y exts s hs n hn
local notation "ord" => b.order ξ ν y exts P delay hk i

/-- The coordinate used by the bank is unchanged. -/
theorem atIssue_window
    (a : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * windows)) :
    (pos u m windows a).2 =
      (finProdFinEquiv.symm a : Fin (((issued).terms delay hk).marks m ν y) × Fin windows).2 :=
  rfl

/-- Recover the two geometric sheets on the same original slot. -/
theorem atIssue_pair
    (a : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * windows)) :
    let common := fun x : P.Γ i => x.toRingHom
    let arc := fun x : P.Γ i => (P.pair i x).toRingHom
    ∃ x : P.Γ i, ∃ c : Fin ((b.spread ξ).count P delay hk i ν y),
      ∃ w : Fin windows,
        pos common m windows a = (⟨x, ((ord) common).frame x c⟩, w) ∧
        pos arc m windows a = (⟨x, ((ord) arc).frame x c⟩, w) :=
  b.paired_positions ξ ν y exts P delay hk i m windows
    (finCongr (congrArg (fun c : ℕ+ => (c : ℕ) * windows)
      (b.issued_marks ξ P delay hk i ν y s hs n hn m)) a)

end SectionConjecture.LogBound.TraceCharts.SpreadSheets.Family
