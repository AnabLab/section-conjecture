import SectionConjecture.LogBound.MarkedCatalogue.GateDepths
import SectionConjecture.LogBound.MarkedCatalogue.RowFormat
import SectionConjecture.LogBound.PriceRows.ProgramTerms

/-!
# Unsigned blocks at the price of the two operands

Lemmas 22.1–2, Addendum Props. 38–40 and trchoice 351–360.
Prepare the whole unstruck comparison at the given envelope. The row
count in the price is that of the equations and outputs. The format
bound also pays for the fill columns but does not change this count.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open PriceRows FullRows MarkedCatalogue CostedLists
open scoped Classical

namespace SignedSamples.GateBlock.AtPrice

variable {k : ℝ} {b j h o R n : ℕ} {M D H : ℝ} {E : Envelope}
  {L K : Type} [Fintype L] [Field K] [NumberField K] {e : L → ℕ+}

/-- Install the given rows and phase data without making new choices
at the different mesh points. Use the same format bound as the rest
of the packet. The calibrated bound M may include a rounding margin. -/
def of_rows (hk : 2 ≤ k) (hh : 0 < h)
    (ι : K →+* qbar) (S : L → ℝ) (s : GrowthBudget K e)
    (slot : L ↪ Fin o) (wind : L → ℕ+) (shift : L → Circle)
    (rows : Fin h → RowData L K)
    (depth : ∀ i, 0 < S i)
    (pit : tick b * (5 * s.pit S) ≤ signal k j * E.F)
    (letters : (n : ℝ) + 2 ≤ E.F) (space : 8 * D + 2 ≤ E.F) (margin : H + M ≤ E.F)
    (banks : ∀ i, (rows i).OnBank hk b j D E.F)
    (terms : ∀ i, (rows i).u.size + (rows i).v.size ≤ n)
    (scores : ∀ i, (rows i).Scores (signal k j) H)
    (point : ∀ i x, s.Carries ((rows i).point x))
    (left : ∀ i, s.Carries (rows i).L₁) (right : ∀ i, s.Carries (rows i).L₂)
    (count : ∀ i, Fintype.card (Rows (rows i).u (rows i).v) = R) :
    AtPrice hk b j h o M E R where
  block := {
    L := L
    K := K
    e := e
    ι := ι
    S := S
    N := E.F
    one := E.one
    s := s
    R := R
    pos := hh
    depth := depth
    pit := pit
    rows := rows
    bound := fun i => RowData.AtMesh.of_bank (banks i) space (terms i) letters
      (scores i) margin (point i) (left i) (right i) (count i).le
    slot := slot
    wind := wind
    shift := shift }
  size := le_rfl
  exact := count

end SignedSamples.GateBlock.AtPrice

namespace GatedTrees.Pair

variable {C K ζ : ℝ} {hC : 0 < C} {α : Type} (P : Pair α hC K ζ)

/-- Number of original columns of the two unit instructions. -/
def letters : ℕ := (P.term 1 false).size + (P.term 1 true).size

/-- The price uses the rows at unit scale in either order. -/
def rowCount : ℕ := Fintype.card (Rows (P.term 1 false) (P.term 1 true))

/-- One bound for the shifts and fills, before choosing a replica. -/
def scoreBound : ℝ := P.row_format.choose

/-- If the packet uses either order of this instruction at any
positive scale, its term bound and registered price apply unchanged
to the pair used by the bank. -/
theorem program {h d : ℕ} {A : Type} (T : ProgramTerms h d A)
    (b j : ℕ) (ν : Request h d) (y : A) (t : Test) {R : ℝ} (hR : 0 < R) (dir : Bool)
    (he : T.pair b j ν y t = ⟨α, P.term R dir, P.term R (!dir)⟩) :
    P.letters ≤ T.limit ∧ P.rowCount = (T.rows b j ν y t : ℕ) := by
  have hf := P.row_format.choose_spec R hR dir
  have h := T.bound b j ν y t
  rw [he] at h
  refine ⟨hf.1.ge.trans h, ?_⟩
  change P.rowCount = Fintype.card (Rows (T.pair b j ν y t).2.1 (T.pair b j ν y t).2.2)
  rw [he]
  exact hf.2.1.symm

end GatedTrees.Pair

namespace SignedSamples.GateBlock.AtPrice

open InternalSheets

variable {k : ℝ} {b j h o : ℕ} {M D : ℝ} {E : Envelope}
  {I J L K : Type} [Fintype L] [Field K] [NumberField K] {e : L → ℕ+}
  {C K₀ ζ : ℝ} {hC : 0 < C} (P : GatedTrees.Pair (Atom I J) hC K₀ ζ)

/-- A common instruction at every marked window with its actual
sheet data. The identity of the terms and the two fill radii gives
the score, term and exact price hypotheses of `of_rows` at once. -/
def of_pair (hk : 2 ≤ k) (hh : 0 < h) (dir : Bool)
    (ι : K →+* qbar) (S : L → ℝ) (s : GrowthBudget K e)
    (slot : L ↪ Fin o) (wind : L → ℕ+) (shift : L → Circle)
    {X : Fin h → Type} [∀ i, Fintype (X i)] (B : ∀ i, Scored.Bank (X i))
    (a : ∀ i, SheetRow (B i) (P.term (signal k j) dir) (P.term (signal k j) (!dir)) L K)
    (depth : ∀ i, 0 < S i)
    (pit : tick b * (5 * s.pit S) ≤ signal k j * E.F)
    (letters : (P.letters : ℝ) + 2 ≤ E.F) (space : 8 * D + 2 ≤ E.F)
    (margin : P.scoreBound + M ≤ E.F)
    (heat : ∀ i, (B i).Heated (units hk b j) E.F)
    (size : ∀ i, BankSize k b j D (X i))
    (first : ∀ i, (a i).C₁ = P.radius (signal k j) dir)
    (second : ∀ i, (a i).C₂ = P.radius (signal k j) (!dir))
    (point : ∀ i x, s.Carries ((a i).point x))
    (left : ∀ i, s.Carries (a i).first) (right : ∀ i, s.Carries (a i).second) :
    AtPrice hk b j h o M E P.rowCount :=
  of_rows hk hh ι S s slot wind shift (fun i => (a i).data) depth pit letters space margin
    (fun i => (a i).onBank (heat i) (size i))
    (fun _ => (P.row_format.choose_spec _ (units hk b j).R_pos dir).1.le)
    (fun i => by
      change ∀ z, |canonicalScore (P.term (signal k j) dir) (P.term (signal k j) (!dir))
        0 (a i).C₁ (a i).C₂ z| ≤ _
      rw [first, second]
      exact (P.row_format.choose_spec _ (units hk b j).R_pos dir).2.2)
    point left right (fun _ => (P.row_format.choose_spec _ (units hk b j).R_pos dir).2.1)

end SignedSamples.GateBlock.AtPrice
end
end SectionConjecture.LogBound
