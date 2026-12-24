import SectionConjecture.LogBound.ArchDecay.Product
import SectionConjecture.LogBound.TemplateWires.Complex

/-!
# The doubled wire with dyadic padding at infinity

Addendum W3–W4 and W6 (Lemma 22.1). Identify the actual cell
in the compiler with the input of the placement formula. Record
the two calls before either of the window operations.
-/

namespace SectionConjecture.LogBound.ArchProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice
open Circuit.LatticeAction PlacementMean
open WireDecay (Bound)
open ScanReading (Product)
open scoped Classical

variable {ι : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}
    [Presentation.Sound] [HasCellAction] [HasInterchange]
    (T : GHZ.System W) (hx : X.Warm)

/-- At each expansion the new slots are filled with zero wires. -/
def bank (t : ℝ) : (n : ℕ) → Product W (ampR X n)
  | 0 => Product.active T hx t
  | n+1 => (bank t n).prod (Product.origin W (ampR X n))

omit [HasInterchange] in
/-- Origins have the same tensor rule as the empty slots. -/
theorem empty (W : Env ι) (Y : ThermalReg W.thermalScale) (n : ℕ) :
    amp (cellO W Y) n = cellO W (ampR Y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [amp, ih]
    exact (Anchor.base_pair (X := Cell W) (ampR Y n) (ampR Y n)).symm

/-- The padded second register presents the unpermuted signal. -/
theorem first_point (t : ℝ) (n : ℕ) :
    (bank T hx t n).x = first (cellO W X) (T.ghz X t t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bank, first, empty, ← ih]
    rfl

/-- One product for both midpoint terms and every placement. -/
def both (a t : ℝ) (n : ℕ) : Product W (X ◇ ampR X n) :=
  (Product.active T hx a).prod (bank T hx t n)

/-- The input of the cell calculation is the literal product. -/
theorem pad_point (a t : ℝ) (n : ℕ) :
    (both T hx a t n).x = pad (cellO W X) (T.ghz X a a ⊠ T.ghz X t t) n := by
  rw [pad_pack, ← first_point T hx]
  rfl

variable {d e : ℝ}

/-- The two calls are unchanged by expansion on the right. -/
theorem unused {F : Product W X} (h : ArchDecay.Rate F d) (Y : ThermalReg W.thermalScale) :
    ArchDecay.Rate (F.prod (Product.origin W Y)) d := by
  have he : cellO W (X ◇ Y) = cellO W X ⊠ cellO W Y := Anchor.base_pair X Y
  refine ⟨h.positive, ?_, ?_⟩
  · change Bound d (F.x ⊠ cellO W Y) (cellO W (X ◇ Y))
    rw [he, Bound, call_pack_right]
    exact h.inward
  · change Bound d (cellO W (X ◇ Y)) (F.x ⊠ cellO W Y)
    rw [he, Bound, call_pack_right]
    exact h.outward

/-- The original rate works throughout the tower. -/
theorem first_rate (t : ℝ) (hd : 0 < d) (h : X.rate * t ^ 2 ≤ d ^ 2) (n : ℕ) :
    ArchDecay.Rate (bank T hx t n) d := by
  induction n with
  | zero => exact ArchDecay.active T hx t hd h
  | succ n ih => exact unused ih (ampR X n)

/-- Only the two heated slots contribute to this bound. -/
theorem full_rate (a t : ℝ) (hd : 0 < d) (he : 0 < e)
    (h : X.rate * a ^ 2 ≤ d ^ 2) (g : X.rate * t ^ 2 ≤ e ^ 2) (n : ℕ) :
    ArchDecay.Rate (both T hx a t n) (d + e) :=
  (ArchDecay.active T hx a hd h).prod (first_rate T hx t he g n)

end
end SectionConjecture.LogBound.ArchProducts
