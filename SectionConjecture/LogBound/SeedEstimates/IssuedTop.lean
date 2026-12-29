import SectionConjecture.LogBound.SeedEstimates.ScalarPanel
import SectionConjecture.LogBound.SeedEstimates.Program

/-!
# The scalar page that was actually issued

Trcal 104–138 and 449–468. The plan, the two charts and the primitive
rows belong to the same sample. The source bands are shifted at the
long labels. Both copies of a shared label use the same grade and row.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ScalarColumns

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Modularity.Pat
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan M5
open scoped Grid Alphabet

variable {k η J ε : ℝ} (Z : Systems) (power : Long Z → ℕ)
    (L : Region) (v : Program k η J ε)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The output register, input plan and pattern of the particular
scalar program. The quotient relation keeps both components of each
primitive row, including the sections and transposed labels in `BandRow`.
The target comparison is in the original register order. -/
structure IssuedTop where
  shift : Long Z → ℤ
  grades : (ActiveRegister.scalar Z).α → ℕ → Type
  grade : ∀ j : Long Z, grades (.inl j) (L.shift (shift j)).len
  plan : Plan grades v.N
  rows : ∀ i, BandRow (power i) (L.shift (shift i)) L
  E : PairedData
  q : (panelData (Z := Z) power L shift).W →+ E.W
  j : (Band.regionWire L (ActiveRegister.scalar Z)).W →+ E.W
  pattern : DigitWindows.Pattern (panelData (Z := Z) power L shift).X
    (Band.regionWire L (ActiveRegister.scalar Z)).X
  onto : Function.Surjective q
  injective : Function.Injective j
  relation : ∀ x y, (∀ i b,
    (DP.eval (rowAt (Z := Z) power L shift rows i).q
      (m := 2 * repeated (Z := Z) power i) (fun n => x i (n, b))).val =
        (y (i, b)).val) ↔ q x = j y
  charts : IssuedCharts.Presents (panelData (Z := Z) power L shift)
    (Band.regionWire L (ActiveRegister.scalar Z)) E q j pattern
  labels : v.B = (ActiveRegister.scalar Z).α
  columns : HEq v.ι (powers (Z := Z) power)
  tags : HEq v.R grades
  issued : HEq v.p plan
  output : v.Y = (Band.regionWire L (ActiveRegister.scalar Z)).X
  eA : CTag (ActiveRegister.scalar Z).α L ≃+ v.Y
  canonical : HEq eA (AddEquiv.refl (CTag (ActiveRegister.scalar Z).α L))
  sample : HEq v.m (SamplePages.sample (seated (Z := Z) power L shift grade) pattern)

end SectionConjecture.LogBound.SeedEstimates.ScalarColumns
end
