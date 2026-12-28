import SectionConjecture.LogBound.SeedEstimates.LandingReference

/-!
# Ordered frame identities for the displaced measurements

Normalizing the turn commutes with tensor and dual. The new node
uses the same de Rham data and the centre grading in each case.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree

universe z v w

variable [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
    {S : Transport.Scale} {Ctr : Type z} {L : Ctr → Type v} {A : Type w}

namespace AtFibre

private def dualNode (x : FuelNode S Unit) : FuelNode S Unit where
  tag := ()
  J := x.J
  Y := x.Y.dual
  G := dualF x.G
  E p := glDual (x.E p)

private def tensNode (x y : FuelNode S Unit) : FuelNode S Unit where
  tag := ()
  J := x.J × y.J
  Y := x.Y.tensor y.Y
  G := x.G.tensor y.G
  E p := glTens (x.E p, y.E p)

omit [IndexWorld M] in
private theorem dual_node (x : FuelNode S Unit) (H : GL x.J (★ℂ)) :
    dualNode (diagonalNode x H) = diagonalNode (dualNode x) (glDual H) := by
  have e : (fun p n => glDual (x.Y.across p n p 0)) =
      (fun p n => x.Y.dual.across p n p 0) := by
    funext p n
    simp only [ComparisonFamily.across, ComparisonFamily.dual, map_inv, _root_.map_mul]
  exact congrArg (fun f => { diagonalNode (dualNode x) (glDual H) with
      Y := { x.Y.dual with H := fun _ => glDual H, move := f } }) e

private theorem tens_node (x y : FuelNode S Unit) (H : GL x.J (★ℂ)) (K : GL y.J (★ℂ)) :
    tensNode (diagonalNode x H) (diagonalNode y K) = diagonalNode (tensNode x y) (glTens (H, K)) := by
  have e : (fun p n => glTens (x.Y.across p n p 0, y.Y.across p n p 0)) =
      (fun p n => (x.Y.tensor y.Y).across p n p 0) := by
    funext p n
    change _ = glTens (x.Y.move p n, y.Y.move p n) * (glTens (x.Y.move p 0, y.Y.move p 0))⁻¹
    rw [← map_inv, ← _root_.map_mul]
    rfl
  exact congrArg (fun f => { diagonalNode (tensNode x y) (glTens (H, K)) with
      Y := { x.Y.tensor y.Y with H := fun _ => glTens (H, K), move := f } }) e

end AtFibre

namespace LeafData

variable {x x' : LeafData S Ctr L} {y y' : LeafData S Unit (fun _ => A)}
    {H : GL x.ν.J (★ℂ)} {K : GL x'.ν.J (★ℂ)}

omit [IndexWorld M] in
theorem atFibre_dual (e : y.ν = diagonalNode x.ν H) :
    y.dual.ν = diagonalNode x.dual.ν (glDual H) :=
  (congrArg AtFibre.dualNode e).trans (AtFibre.dual_node x.ν H)

theorem atFibre_tensor (e : y.ν = diagonalNode x.ν H) (f : y'.ν = diagonalNode x'.ν K) :
    (y.tensor y').ν = diagonalNode (x.tensor x').ν (glTens (H,K)) :=
  (congrArg₂ AtFibre.tensNode e f).trans (AtFibre.tens_node x.ν x'.ν H K)

theorem atFibre_unit :
    (LeafData.unit S (fun _ : Unit => A)).ν = diagonalNode (LeafData.unit S L).ν 1 := by
  have e : (1 : S.Pick → S.diagram.Turn → GL Unit (★ℚ_[2])) =
      (fun p n => (ComparisonFamily.unit S.diagram).across p n p 0) := by
    simp [ComparisonFamily.across, ComparisonFamily.unit]
    rfl
  exact congrArg (fun f => { (LeafData.unit S L).ν with
    Y := { ComparisonFamily.unit S.diagram with move := f } }) e

end LeafData
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
