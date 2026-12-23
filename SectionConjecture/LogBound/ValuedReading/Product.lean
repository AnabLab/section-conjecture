import SectionConjecture.LogBound.ValuedReading.Compiled

/-!
# Wire products for the valued scan

Lemma 22.1 (`lem:compile5`) and equation (21.4). The product
presentation is at the original scale. We record membership of the
origin component explicitly. The rescaling for the two arithmetic
programs and the generation of their common bank follow from the
unshifted presentation.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open Filter ValuedAction
open Output (pair)
open WindowPrice (Gates gate gate_surj)
open ValuedWindow (operand Aligned)
open ScanReading (gates fills intertwine half scaling)
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι α : Type} {W : ValuedEnvironment ι}
  {R X : Reg ι} {u v : Term α}

/-- A product of scored wires at each index. -/
structure Product (W : ValuedEnvironment ι) (R : Reg ι) where
  /-- Literal generator and zero-volume complex wire data. -/
  wire : ∀ i, Scored.Wire (R i)
  /-- The scaled radii are mild. -/
  rad : W.Mild (fun i => (wire i).gen.portLayout.rad / W.eps i)

namespace Product

variable (F : Product W R)

/-- Use all occupied sites and the anchor at zero. -/
def bank (i : ι) : Scored.Bank (R i) where
  W := F.wire i
  sites := (F.wire i).gen.portLayout.sites
  anchor := ⟨0, (F.wire i).gen.portLayout.zero_mem_sites⟩
  cover := fun _ h => (PortLayout.mem_sites ..).mpr (.inr h)

/-- This is exactly the radius needed for the original presentation. -/
theorem mild : W.Mild (fun i => Output.radius (F.bank i) / W.eps i) := F.rad

/-- Original presentation before rescaling. -/
def native : ValuedPresentation W R.bulk R.toFrame :=
  ValuedPresentation.ofGen R.toFrame (fun i => (F.wire i).gen)
    (by simpa only [Reg.bulk, div_self (R.dim_pos _).ne'] using W.mild_const 1) F.rad

/-- A single heated or unheated wire. -/
def atom (W : ValuedEnvironment ι) (R : Reg ι) (y : ι → ℝ)
    (h : W.Mild (fun i => |y i| / W.eps i)) : Product W R where
  wire i := Scored.Wire.atom (y i) (R i)
  rad := h.of_le fun i =>
    div_le_div_of_nonneg_right (PortLayout.rad_atom_le ..) (W.eps_pos i).le

/-- A fixed temperature in the units of the cloud. -/
def active (W : ValuedEnvironment ι) (R : Reg ι) (a : ℝ) : Product W R :=
  atom W R (fun i => a * W.eps i) (by
    simpa only [abs_mul, abs_of_pos (W.eps_pos _), mul_div_cancel_right₀ _ (W.eps_pos _).ne']
      using W.mild_const |a|)

/-- The product radius is bounded by the maximum of the two radii. -/
def prod (G : Product W X) : Product W (R.prod X) where
  wire i := (F.wire i).prod (G.wire i)
  rad := (F.rad.max G.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (W.eps_pos i).le

variable [ValuedLatticeLaws]

/-- The two directed calls have integrable tails. -/
def Plays : Prop := Same (originₚ W R) F.native.lat

/-- The point of the component represented by this product. -/
def point (h : F.Plays) : ValuedOriginComponent W R := ⟨F.native.lat, h⟩

/-- The paired program represents exactly this rescaled lattice. -/
theorem wires (h : F.Plays) (u v : Term α) (V : α → Gate W R) (r : Bool → ℝ) :
    plate (F.point h) (paired W _) = (program u v F.bank F.mild V r).wires.lat := by
  rw [plate, point, ← ValuedPresentation.rescale_lat]
  rfl

/-- Assemble the program on a wire product before selecting a window. -/
def compile (h : F.Plays) {o : α} {r : Bool → ℝ}
    (hu : u.Sealed o (r false)) (hv : v.Sealed o (r true))
    {V : α → Gate W R} (ho : V o = Gate.identity W R) : Compiled W R u v :=
  ⟨F.bank, F.mild, V, r, F.point h, F.wires h u v V r, o, ho, hu, hv⟩

/-- An unused register at temperature zero. -/
def origin (W : ValuedEnvironment ι) (R : Reg ι) : Product W R :=
  atom W R (fun _ => 0) (by simpa using W.mild_const 0)

/-- The unheated product always plays. -/
theorem plays_origin (W : ValuedEnvironment ι) (R : Reg ι) : (origin W R).Plays :=
  Same.refl (originₚ W R)

end Product

end
end SectionConjecture.LogBound.ValuedReading
