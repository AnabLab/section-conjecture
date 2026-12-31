import SectionConjecture.LogBound.PriceChange.ReferenceIssue
import SectionConjecture.LogBound.PriceChange.AdornSchedule

/-!
# Reading both arithmetic paths on the prepared page

Trcal 449–495, trchoice 407–438. Use the same auxiliary registers
for both products. At their own ports the units read the same gate
on the prepared page, with no price beyond the original steps.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Circuit CAT Presentation Filter
open HodgeBounds RecoveryOrders
open scoped Alphabet Kronecker

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A}
  {Y : Type} [PeriodBounds.Alphabet Y] {Q : SeedTable}
  (d : SeedPreparation Q Y) (n : ℕ)

open VolumeComparison Puiseux Groups
open HodgeBounds.DiagramBounds PriceBounds ScalarSteps TerminalBudget TerminalBudget.Schedule
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {N : ℕ} [NeZero N] {μ : AbsoluteValue ℂ ℝ}
    {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r j : ℕ)
    {S : Mask (Safe c.fuel.C.mood)} (t : RecoveryOrders G c.fuel S)
    {m : ℕ} (p : ∀ i, GL s.Wire (ZMod N) →* Equiv.Perm ((c.fuel.page n Y).post i))
    (v : Fin (m + 2) → ℕ → s.Q → ℂ) (a b : ∀ l i, Endpoint N (point (v l i)))

local notation "M₀" z:max => Safe.post (transportModes c orders r z)
local notation "U" => Safe.post (c.fuel.page n Y)
local notation "W" => Safe.post (table t n (Y × SeedPreparation.W d) (SeedPreparation.pile d))
local notation "raw₀" => (M₀ 0 ◇ U ⇝ M₀ 0 ◇ U)

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}

/-- The prepared ordinary gate has readings from either list of stored
actions. Choose its unit and pay its full price before choosing the port. -/
theorem adorn_reference_reads (g : Bool → Fin (m + 1) → raw₀)
    (axes : Fin (m + 1) → s.Q) (w : Fin (m + 1) → s.Code)
    (h : ∀ l, Admissible μ (vertex v a b j l.succ) (vertex v a b j l.castSucc) (axes l) (w l))
    (marked : ∀ arc, Marked c orders r j U (p j) (g arc) arc
      (ofSteps (Calendar.width orders r j) (vertex v a b j) axes w h id).2)
    (hv : Radicals.Tame N μ) (arc : Bool)
    (u : Fin (m + 1) → Piece K e (Fin (Calendar.width orders r j) × U j)) :
    let gate₀ := referenceGate c orders r U p v a b g false
    ∃ out : Piece K e ((M₀ m ◇ W) j),
      out.cost = (List.ofFn (fun l => (u l).cost)).foldr GrowthBudget.merge 0 ∧
        ∀ port : Port J K .arch, (∀ l, (u l).Reads port ((g arc l).mat j)) →
          out.Reads port ((adornGate t d n (M₀ m) gate₀).mat j) := by
  intro gate₀
  let path := (ofSteps (Calendar.width orders r j) (vertex v a b j) axes w h id).2
  let full := terminal c orders r j U (p j) path (path.partsOfPieces u)
  let piece := referencePiece c orders r U p v a b j arc full
  have info := referencePiece_of_steps c orders r U p v a b j axes w h g arc (marked arc) u
  refine ⟨adornPiece t d n (M₀ m) j piece, info.1, ?_⟩
  intro port read
  have eq : (referenceGate c orders r U p v a b g arc).mat j = gate₀.mat j := by
    cases arc
    · rfl
    · exact referenceGate_mat c orders r U p v a b g axes w j h marked hv
  have stored : piece.Reads port (gate₀.mat j) := eq ▸ info.2 port read
  exact adornPiece_reads t d n (M₀ m) j stored

end
end SectionConjecture.LogBound.PriceChange
