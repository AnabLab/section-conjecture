import SectionConjecture.LogBound.ScanReading.Clipping
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.CoreStates
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellProduct

/-!
# Generate the common bank from products of template wires

Lemma 22.1 (`lem:compile5`). At each index take precisely the
sites of the product layout together with zero, which serves as
the anchor. The [S] generator laws supply the required cell and the
mildness estimate, including for an unused frequency factor.
-/

open Matrix

namespace SectionConjecture.LogBound.ScanReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter
open Output (pair)
open WindowPrice (Gates gate gate_surj)
open scoped Kronecker Classical

variable {ι α : Type} {W : Env ι} {R : ThermalReg W.thermalScale}
  {u v : Term α}

variable [Presentation.Sound]

/-- A product of wires together with its cell at the original scale. -/
structure Product (W : Env ι) (R : ThermalReg W.thermalScale) where
  /-- A generator with zero volume and unit operator bound. -/
  wire : ∀ i, Scored.Wire (R i)
  /-- The corresponding template. -/
  x : Cell W R
  /-- Agreement with the template at the original register bulk. -/
  play : x.Play (fun i => (wire i).gen)

namespace Product

variable {Y : ThermalReg W.thermalScale} (F : Product W R)

/-- Including zero as an anchor also works when the layout has empty support. -/
def bank (i : ι) : Scored.Bank (R i) where
  W := F.wire i
  sites := (F.wire i).gen.portLayout.sites
  anchor := ⟨0, (F.wire i).gen.portLayout.zero_mem_sites⟩
  cover := fun _ h => (PortLayout.mem_sites ..).mpr (.inr h)

/-- In this choice of bank the site radius is the original layout radius. -/
theorem mild : W.Mild (fun i => Output.radius (F.bank i) / W.eps i) :=
  F.play.mild

/-- Passage to paired bulk preserves the literal presentation. -/
theorem wires (u v : Term α) (V : α → R ⇝ R) (r : Bool → ℝ) :
    F.x.plate (paired W _) = (program u v F.bank F.mild V r).wires.lat := by
  rw [Cell.plate, ← F.play.lat, ← Rep.rescale_lat]
  rfl

/-- The same product of wires and list of gates compile both clipped
expressions, with no ambient lattice comparisons remaining. -/
def compile {o : α} {r : Bool → ℝ} (hu : u.Sealed o (r false)) (hv : v.Sealed o (r true))
    {V : α → R ⇝ R} (ho : V o = idG) : Compiled W R u v :=
  ofSealed hu hv F.bank F.mild ho F.x (F.wires u v V r)

/-- An unused slot has a wire at position zero. -/
def origin (W : Env ι) (R : ThermalReg W.thermalScale) : Product W R where
  wire i := Scored.Wire.atom 0 (R i)
  x := cellO W R
  play := Cell.play_cellO W R

variable [HasCellAction]

/-- An active wire with normalized position `a` in the template system. -/
def active (T : GHZ.System W) (hR : R.Warm) (a : ℝ) : Product W R where
  wire i := Scored.Wire.atom (a * W.eps i) (R i)
  x := T.ghz R a a
  play := by
    change (T.ghz R a a).Play (fun i => Gen.wire (a * W.eps i) (R i))
    simp only [Gen.wire_pulse]
    exact T.play_wire hR a

variable [HasInterchange]

/-- Multiplication of generators agrees with the cell product. -/
def prod (G : Product W Y) : Product W (R ◇ Y) where
  wire i := (F.wire i).prod (G.wire i)
  x := F.x ⊠ G.x
  play := by
    rw [Cell.pack_eq_tensor]
    exact F.play.prod G.play

/-- The baseline with an unused frequency register scans to the same
product with just one window of frequencies. -/
theorem scan_origin {P : ℕ} [NeZero P] (p : Fin P)
    (m : ι → ℕ) [∀ i, NeZero (m i)] :
    scan p (((origin W (beltP P m)).prod F).x) =
      ((origin W (rackP m)).prod F).x :=
  scan_repeat p F.x

end Product

end
end SectionConjecture.LogBound.ScanReading
