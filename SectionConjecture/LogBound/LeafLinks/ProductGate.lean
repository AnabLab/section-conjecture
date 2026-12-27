import SectionConjecture.LogBound.LeafLinks.PairOrder
import SectionConjecture.LogBound.MarkedWindows.TemplateIdentification

/-!
# The scalar preparation in the sampled tree

Trcal 153–189 and trwindow 209–221. Distribute the scalar
preparation without changing the belt sampling. The conjugating
Fourier transform acts only on the belt.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction FinitePanels PassiveWindows
open scoped Classical

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {W : Env ι} {B X Y D : ThermalReg W.thermalScale}

/-- Run the moving gate on the belt and the moving page, and the
scalar gate on the second page, in the same order at every frequency. -/
def pairedGate (g : B ◇ X ⇝ B ◇ X) (h : Y ⇝ Y) :
    B ◇ (X ◇ Y) ⇝ B ◇ (X ◇ Y) :=
  invG assocG ⨟ (g ⨷ h) ⨟ assocG

private theorem paired_act (g : B ◇ X ⇝ B ◇ X) (h : Y ⇝ Y)
    (t : Cell W B) (x : Cell W X) (y : Cell W Y) (d : Cell W D) :
    (besideGate _ (besideGate Y g)).enter (t ⊠ ((x ⊠ run h y) ⊠ d)) =
      (besideGate _ (pairedGate g h)).enter (t ⊠ ((x ⊠ y) ⊠ d)) := by
  unfold besideGate pairedGate
  simp only [ScanReading.enter_eq]
  circuit

open PlacementMean

/-- One sampled moving tree with the same scalar input throughout
is the actual product tree of the two preparations. Each moving
gate is repeated over all the leaves of the scalar tree. -/
theorem paired_value {L R : Type} (E : SignalTerms.Tree L) (F : SignalTerms.Tree R)
    (g : L → B ◇ X ⇝ B ◇ X) (h : R → Y ⇝ Y) (t : Cell W B)
    (x : L → Cell W X) (y : R → Cell W Y) (d : Cell W D) :
    (E.value fun l => (besideGate _ (besideGate Y (g l))).enter
      (t ⊠ ((x l ⊠ (F.value fun r => run (h r) (y r))) ⊠ d))) =
    (product E F).value fun l => (besideGate _ (pairedGate (g l.1) (h l.2))).enter
      (t ⊠ ((x l.1 ⊠ y l.2) ⊠ d)) := by
  rw [product, blocks]
  apply congrArg E.value
  funext l
  rw [blocks]
  let G := besideGate D (besideGate Y (g l))
  have hi : Isometry fun a : Cell W Y => G.enter (t ⊠ ((x l ⊠ a) ⊠ d)) := by
    simp only [ScanReading.enter_eq]
    exact (isometry_run G).comp ((isometry_pack_left t).comp
      ((isometry_pack_right d).comp (isometry_pack_left (x l))))
  exact (carry F hi (fun r => run (h r) (y r)) _ fun r => (paired_act ..).symm).symm

/-- The Fourier change is confined to the moving factor. The
constant scalar gate may therefore be installed after pumping. -/
theorem paired_conj (f : B ⇝ B) (g : B ◇ X ⇝ B ◇ X) (h : Y ⇝ Y) :
    invG (f ⨷ idG) ⨟ pairedGate g h ⨟ (f ⨷ idG) =
      pairedGate (invG (f ⨷ idG) ⨟ g ⨟ (f ⨷ idG)) h := by
  apply Coherent.ext
  intro V _ t z
  unfold pairedGate
  circuit

end
end SectionConjecture.LogBound.LeafLinks
