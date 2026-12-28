import SectionConjecture.LogBound.PriceChange.TerminalModes
import SectionConjecture.LogBound.PriceChange.ArithmeticTransport

/-!
# Fix the terminal action before taking the thermal sample

Trchoice 348–425 and trmean 81–88. The schedule assigns the same
mode coordinates to the arithmetic actions at issue and the gates
on the later thermal page. The program uses only the calendar,
day, scalar labels and ordered path with its original parts.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.PriceChange

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit CAT Window HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Equiv (Perm)
open HodgeBounds BoundaryCosts.Physical

variable {k : ℝ} {L : ℕ} (orders : SharedOrders k L) (r : ℕ)

private def stepRegister : Reg ℕ :=
  have : ∀ i, NeZero (Calendar.width orders r i) := fun _ => ⟨(Calendar.positive orders).ne'⟩
  Reg.mkOf fun i => Fin (Calendar.width orders r i)

/-- One fixed register for the whole menu, for every day and marking. -/
def issuedModes : ℕ → Reg ℕ
  | 0 => stepRegister orders r
  | j + 1 => (stepRegister orders r).prod (issuedModes j)

theorem issuedModes_eq (j : ℕ) (c : GateScale k) :
    (transportModes c orders r j).toReg = issuedModes orders r j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [issuedModes, ← ih]
    rfl

namespace TerminalBudget.Schedule

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}
    {E : Type} {m : ℕ} {q : Ordered μ o x}
    (i : ℕ) {X : Type} [Fintype X] [DecidableEq X] (p : GL s.Wire (ZMod n) →* Perm X)

local notation "width₀" => Calendar.width orders r i

/-- Order of the terminal data recorded in the issued entry. -/
def issuedLabels {x : Vertex s n} {q : Ordered μ o x} {m : ℕ}
    (l : Schedule E width₀ q m) :
    (q.products p).labels ≃ (issuedModes orders r m) i × X :=
  match l with
  | .first _ => .refl _
  | .next t _ => extendOrder width₀ (issuedLabels t)

private theorem extend_eq {T Q Q' X : Type} (w : ℕ) (h : Q = Q')
    {a : T ≃ Q × X} {b : T ≃ Q' × X} (e : HEq a b) :
    HEq (extendOrder w a) (extendOrder w b) := by
  cases h
  cases eq_of_heq e
  rfl

theorem labels_eq (l : Schedule E width₀ q m) (c : GateScale k) :
    HEq (labels c orders r i p l) (issuedLabels orders r i p l) := by
  induction l with
  | first => rfl
  | @next x z q m j d A B hx hz t u ih =>
    rw [labels, issuedLabels]
    exact extend_eq _ (congrArg (fun T : Reg ℕ => T i) (issuedModes_eq orders r m c)) ih

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}

/-- The terminal unit and its budget on the arithmetic page. -/
def issuedTerminal (l : Schedule E width₀ q m) (a : Path.Parts X K e q) :
    Piece K e ((issuedModes orders r m) i × X) :=
  (Path.compile p q a).relabel (issuedLabels orders r i p l)

private theorem relabel_eq {Z : Type} [Fintype Z] [DecidableEq Z]
    (v : Piece K e Z) {M T : Reg ℕ} (h : M = T)
    {a : Z ≃ M i × X} {b : Z ≃ T i × X} (hl : HEq a b) :
    HEq (v.relabel a) (v.relabel b) := by
  cases h
  cases eq_of_heq hl
  rfl

/-- The sample contributes no new arithmetic choices to the terminal unit. -/
theorem terminal_eq (c : GateScale k) (Y : ThermalReg c.pod.W.thermalScale)
    (pc : GL s.Wire (ZMod n) →* Perm (Y i))
    (l : Schedule E width₀ q m) (a : Path.Parts (Y i) K e q) :
    HEq (terminal c orders r i Y pc l a) (issuedTerminal orders r i pc l a) :=
  relabel_eq i (Path.compile pc q a) (issuedModes_eq orders r m c) (labels_eq orders r i pc l c)

end TerminalBudget.Schedule
end SectionConjecture.LogBound.PriceChange
