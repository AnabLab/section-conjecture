import SectionConjecture.LogBound.OperandSheets.GridBelt
import SectionConjecture.LogBound.MarkedWindows.ReceiverGrid
import SectionConjecture.LogBound.MarkedWindows.ReceiverSamples
import SectionConjecture.LogBound.MarkedWindows.Transfer

/-!
# Evaluate the rounded receiver on its original physical slots

Trmean 190–205 and trsync 165–176. Read the true row index on
the negative side. The positive list retains the inverse reordering
at H. Undo the transfer inside the last gate before pricing.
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

open PriceRows OperandLetters OperandSheets

omit [OperatorBounds] in
private theorem code_eq {α : Type} {u v : Term α} {W : ValuedEnvironment ℕ}
    {Y : Reg ℕ} (a b : ValuedReading.Compiled W Y u v)
    (bank : a.bank = b.bank) (gates : a.V = b.V) (r : ∀ i, a.r i = b.r i)
    (g : a.g = b.g) (o : a.o = b.o) : a = b := by
  have hr := funext r
  cases a
  cases b
  simp only at bank gates hr g o
  subst_vars
  rfl

variable (D : Design) {ρ : ℝ} (hρ : 0 < ρ)
    {a : Row b K C i h d P (β.envₚ s p) X}
    (A : a.Program (D.pair.term ρ false) (D.pair.term ρ true))
    {G : ValuedReading.Product (β.envₚ s p) (active a.run)}
    (play : G.Plays)
    (V : D.α → Gate (β.envₚ s p) ((belt P a.m).prod (active a.run)))
    (clip : V D.pair.o = Gate.identity (β.envₚ s p) _)
    (code : A.code = WireScan.compile play (D.pair.sealed hρ false)
      (D.pair.sealed hρ true) clip)
    (t : ℕ) (δ : ℝ)

include code in
/-- Both directed codes result from the same installed program. -/
theorem Row.Program.belt_codes :
    (A.onGrid t δ).code = beltCode D hρ play V clip t δ false ∧
    Reverse.flipFinite (A.onGrid t δ).code = beltCode D hρ play V clip t δ true := by
  cases A with
  | mk a₀ reset last transfer =>
    change a₀ = _ at code
    subst a₀
    constructor <;> apply code_eq <;> first | rfl | rintro (_ | _) <;> rfl

variable {n n' r : ℕ}
    (rows : Fin r → Row b K C i h d P (β.envₚ s p) X)
    (B : ∀ z, (rows z).Program (D.pair.term ρ false) (D.pair.term ρ true))

local notation "grid₀" => (fun z => Row.Program.onGrid (Row.Program.untransfer (B z)) t δ)

include hρ in
/-- The negative reading uses the original address, even at H. -/
theorem internal_belt (z : Fin r × Fin P)
    {F : ValuedReading.Product (β.envₚ s p) (active (rows z.1).run)}
    (hp : F.Plays)
    (U : D.α → Gate (β.envₚ s p) ((belt P (rows z.1).m).prod (active (rows z.1).run)))
    (hU : U D.pair.o = Gate.identity (β.envₚ s p) _)
    (eq : (B z.1).code = WireScan.compile hp (D.pair.sealed hρ false)
      (D.pair.sealed hρ true) hU)
    (dir : Bool) (q : ℝ) (l : ℕ) :
    internalObservation rows grid₀ dir q l z =
      (ValuedWindow.strike (ValuedReading.atWindow z.2
        (beltCode D hρ hp U hU t δ (!dir)).family) q).minus l := by
  have hh := Row.Program.belt_codes D hρ (B z.1).untransfer hp U hU eq t δ
  cases dir
  · rw [show (!false) = true from rfl, ← hh.2]
    rfl
  · rw [show (!true) = false from rfl, ← hh.1]
    rfl

variable (o : Fin n ≃ Fin r × Fin P) (e : Equiv.Perm (Fin n)) (j : Test)
    (c : ∀ z, (rows z).Calculation) (len : n' = n)

local notation "loc₀" k:max => order o e j (Fin.cast len k)

include hρ in
/-- Keep the actual receiver order in the positive test. The two
terminal gates have already absorbed the transfer. -/
theorem positive_belt (k : Fin n')
    {F : ValuedReading.Product (β.envₚ s p) (active (rows (order o e j (Fin.cast len k)).1).run)}
    (hp : F.Plays)
    (U : D.α → Gate (β.envₚ s p)
      ((belt P (rows (loc₀ k).1).m).prod (active (rows (loc₀ k).1).run)))
    (hU : U D.pair.o = Gate.identity (β.envₚ s p) _)
    (eq : (B (loc₀ k).1).code = WireScan.compile hp (D.pair.sealed hρ false)
      (D.pair.sealed hρ true) hU)
    (dir : Bool) (q : ℝ) (l : ℕ) :
    let z := loc₀ k
    let row := (B z.1).untransfer.relReceiver (c z.1) j
    let Q := if dir then row.Q z.2 else (row.Q z.2).inverse
    Q.matrix l = 1 ∧
      (receiverObservation rows o e j grid₀ c len dir q l).plus k =
        ((beltCode D hρ hp U hU t δ (!dir)).reading z.2
          (fun b => row.T (if b then !(!dir) else !dir)) Q).plus q l := by
  let z := loc₀ k
  let row := (B z.1).untransfer.relReceiver (c z.1) j
  have hh := Row.Program.belt_codes D hρ (B z.1).untransfer hp U hU eq t δ
  cases dir
  · refine ⟨?_, ?_⟩
    · change ((row.Q z.2).matrix l)⁻¹ = 1
      rw [show (row.Q z.2).matrix l = 1 from identity_passive_matrix l, inv_one]
    · rw [show (!false) = true from rfl, ← hh.2]
      rw [show (fun b : Bool => row.T (if b then !true else true)) =
        (fun b => row.T (!b)) from by funext b; cases b <;> rfl]
      rfl
  · refine ⟨identity_passive_matrix l, ?_⟩
    rw [show (!true) = false from rfl, ← hh.1]
    rw [show (fun b : Bool => row.T (if b then !false else false)) =
      row.T from by funext b; cases b <;> rfl]
    rfl

end
end SectionConjecture.LogBound.MarkedWindows
