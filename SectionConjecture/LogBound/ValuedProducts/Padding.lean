import SectionConjecture.LogBound.ValuedProducts.Rate
import SectionConjecture.LogBound.TemplateWires.Hall

/-!
# Exact empty slots in the marked product

For the padded input to the circuit in the addendum W3–W4
to Lemma 22.1, install literal zero wires on every extra slot.
The size of the tensor product will not enter the decay parameter.
-/

namespace SectionConjecture.LogBound.ValuedProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit FlagTests
open ValuedReading ValuedCenter

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X Y : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p


open PlacementMean

/-- A cold register may be used at any depth of the placement tree. -/
theorem cold (X : Safe (b.frost k)) :
    Presents s p (X := X) (Product.origin W₀ X.toReg) (hallO C₀ X) := by
  refine ⟨vol_roomO C₀ X,
    WireBound.volume (W := W₀) (a := fun _ => 0) (by simpa using (W₀).mild_const 0) X.toReg,
    Track.wireAt X 0, (Track.lat_wire_zero (X := X) C₀).symm, fun i => ?_⟩
  change Gen.wire (0 * (C₀).step i) (X i) = Gen.wire 0 (X i)
  rw [zero_mul]

/-- The origin amplified by the circuit is the origin of the product. -/
theorem empty (X : Safe (b.frost k)) (n : ℕ) :
    amp (hallO C₀ X) n = hallO C₀ (ampR X n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [amp, ih]
    exact (Hall.hallO_pair C₀ (ampR X n) (ampR X n)).symm

/-- In the expanded second register only the first slot is populated. -/
def bank (X : Safe (b.frost k)) (t : ℝ) :
    (n : ℕ) → Product W₀ (ampR X n).toReg
  | 0 => wire s p X t
  | n+1 => (bank X t n).prod (Product.origin W₀ (ampR X n).toReg)

/-- Keep the actual scored generators, even on padding. -/
theorem first_point (l : Laced C₀) (w : FlagTemplateLaws C₀) (hx : X.Warm) (t : ℝ) (n : ℕ) :
    Presents s p (X := ampR X n) (bank s p X t n)
      (first (hallO C₀ X) ((C₀).ghz X t t) n) := by
  induction n with
  | zero => exact diagonal s p w hx t
  | succ n ih =>
    rw [first, empty]
    exact Presents.prod s p ih (cold s p _) l

/-- The same input will be used for every leaf of the tree. -/
def both (X : Safe (b.frost k)) (a t : ℝ) (n : ℕ) : Product W₀ (X ◇ ampR X n).toReg :=
  (wire s p X a).prod (bank s p X t n)

/-- Padding the doubled wire needs no change in the measured point. -/
theorem pad_point (l : Laced C₀) (w : FlagTemplateLaws C₀) (hx : X.Warm)
    (a t : ℝ) (n : ℕ) :
    Presents s p (X := X ◇ ampR X n) (both s p X a t n)
      (pad (hallO C₀ X) ((C₀).ghz X a a ⊠ (C₀).ghz X t t) n) := by
  rw [pad_pack]
  exact Presents.prod s p (diagonal s p w hx a) (first_point s p l w hx t n) l

end
end SectionConjecture.LogBound.ValuedProducts
