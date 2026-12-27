import SectionConjecture.LogBound.TorusLevels.NegativeRows
import SectionConjecture.LogBound.TorusLevels.WindowRows

/-!
# The common receiver row on a matched window

Proof-InternalSpecialization §8. A lead row determines all the fields of a common
row except the point gates. Both final gates of the common row are identities.
The two coefficient fields and the two sets of variables can be different.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.FullRows

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot
open scoped Classical

variable {J K : Type} [Fintype J] [Field K] [NumberField K]

/-- The common rows over `L`, `F` with the instruction, preparations, leg sets,
sites and fills of `d`. The point gates are free and both last gates are identities. -/
def RowData.commonRows (d : RowData J K) (L F : Type) [Fintype L] [Field F]
    [NumberField F] : Set (RowData L F) :=
  {e | ∃ point : d.I → (Block d.M L F)ˣ,
    e = ⟨d.M, d.I, d.J, d.u, d.v, point, d.τ, 1, 1, d.present, d.future,
      d.Y, d.hY, d.C₁, d.C₂⟩}

namespace ReceiverReading

variable [HasFullValueGroup] [ValuedLatticeLaws] {I R : Type} {u v : Term (Atom I R)}
  {W : ValuedEnvironment ℕ} {P : ℕ} [NeZero P] {m : ℕ → ℕ} [∀ i, NeZero (m i)]
  {X : Reg ℕ} {pp : Fin P} {Jₐ Kₐ : Type} [Fintype Jₐ] [Field Kₐ] [NumberField Kₐ]
  (A : ReceiverReading W P m X pp u v Jₐ Kₐ)

omit [Fintype J] [NumberField K] in
/-- Identify the entire common row required by `minus_eq_frostRow` using the bank
identification of the lead receiver row. -/
theorem data_of_common (l : ℕ) {L F : Type} [Fintype L] [Field F] [NumberField F]
    {e : RowData L F} {d : RowData J K} (he : e ∈ d.commonRows L F)
    (lead : d.commonRows L F = (A.rows l).data.commonRows L F) :
    ∃ point : I → (Block (A.code.bank l).W.gen.portLayout L F)ˣ,
      e = ⟨(A.code.bank l).W.gen.portLayout, I, R, u, v, point, (A.rows l).perm,
        1, 1, (A.leg l).symm ⁻¹' presentSet pp m X l,
        (A.leg l).symm ⁻¹' futureSet pp m X l, (A.code.bank l).sites, (A.rows l).hY,
        A.r false, A.r true⟩ := by
  rw [lead, A.data_eq l] at he
  exact he

end ReceiverReading
end SectionConjecture.LogBound.FullRows

namespace SectionConjecture.LogBound.OperandSheets.HSlots.LabelData

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean OperandLetters SignedSamples InternalSheets PriceRows CostedLists MarkedCatalogue
open PadicSchanuel.LocalWeights Schanuel.Window Pivot
open scoped Classical

variable {D : Design} {w h o n d : ℕ} [NeZero n] [NeZero d]
  {Λ : Type} [Fintype Λ] {m₀ : ℕ} {K α charge : ℝ}
  {a : Allocation o d Λ m₀ K α charge} {B : WindowBank D w} {win : Fin h → Fin w}
  (u : LabelData a B win n)
  {κ M δ : ℝ} {hk : 2 ≤ κ} {b j : ℕ} {E : Envelope}
  (p : ℕ) [Fact p.Prime] (hδ : 0 < δ) (dir : Bool)
  (ha : u.program.lead.Fits hk b j (M + δ / (units hk b j).R) E)
  (hb : u.program.internal.Fits hk b j (M + δ / (units hk b j).R) E)

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

local notation "arcBlock" => GateBlock.AtPrice.gates (GateBlock.AtPrice.compile (M := M) p hδ (Banks.Fits.price ha false) dir)
local notation "commonBlock" =>
  GateBlock.AtPrice.gates (GateBlock.AtPrice.compile (M := M) p hδ (Banks.Fits.price hb false) dir)

set_option maxHeartbeats 400000 in
/-- The actual compiled rows, with no choice of the common point gates. -/
theorem matched_common (i k : Fin h) (hm : win k = win i) :
    (commonBlock).rows i ∈ ((arcBlock).rows k).commonRows a.slots.L a.slots.K := by
  obtain ⟨hc, hl⟩ := u.matched_rows p hδ dir ha hb i k hm
  rw [hl]
  exact ⟨_, hc⟩

set_option maxHeartbeats 400000 in
/-- When the receiver is built on the grid sheet, transport the installed
lead identification before taking its dependent projections. -/
theorem lead_commonRows {q : ℝ} (U W₀ : ℝ) (hq : |q| ≤ M)
    (G : MarkedRows hk b j h ((units hk b j).R * q) o)
    (hG : G = (arcBlock).marked U W₀ hq)
    (k : Fin h) (L F : Type) [Fintype L] [Field F] [NumberField F] :
    (G.rows k).commonRows L F =
      ((u.program.lead.row k).gridSheet p δ (signal κ j) dir).data.commonRows L F := by
  rw [hG]
  exact congrArg (fun d : RowData (Option Λ ⊕ a.slots.L) a.slots.K => d.commonRows L F)
    (ha.grid_rows p hδ dir k)

variable [HasFullValueGroup] [ValuedLatticeLaws] {I R : Type} {f g : Term (Atom I R)}
  {W : ValuedEnvironment ℕ} {P : ℕ} [NeZero P] {m : ℕ → ℕ} [∀ i, NeZero (m i)]
  {X : Reg ℕ} {pp : Fin P} {Jₐ Kₐ : Type} [Fintype Jₐ] [Field Kₐ] [NumberField Kₐ]

set_option maxHeartbeats 400000 in
/-- At matched positions of the installed lists, the physical lead identification gives
the full equality `hD` for the negative receiver clause. -/
theorem matched_receiver_data (i k : Fin h) (hm : win k = win i)
    {q : ℝ} (U W₀ : ℝ) (hq : |q| ≤ M)
    (C G : MarkedRows hk b j h ((units hk b j).R * q) o)
    (hC : C = (commonBlock).marked U W₀ hq)
    (hG : G = (arcBlock).marked U W₀ hq)
    (A : ReceiverReading W P m X pp f g Jₐ Kₐ) (l : ℕ)
    (lead : (G.rows k).commonRows C.L C.K = (A.rows l).data.commonRows C.L C.K) :
    ∃ point : I → (Block (A.code.bank l).W.gen.portLayout C.L C.K)ˣ,
      C.rows i = ⟨(A.code.bank l).W.gen.portLayout, I, R, f, g, point, (A.rows l).perm,
        1, 1, (A.leg l).symm ⁻¹' presentSet pp m X l,
        (A.leg l).symm ⁻¹' futureSet pp m X l, (A.code.bank l).sites, (A.rows l).hY,
        A.r false, A.r true⟩ := by
  refine A.data_of_common l (d := G.rows k) ?_ lead
  rw [hC, hG]
  exact u.matched_common p hδ dir ha hb i k hm

end SectionConjecture.LogBound.OperandSheets.HSlots.LabelData
end
