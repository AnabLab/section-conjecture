import SectionConjecture.LogBound.SeedEstimates.CompactRight
import SectionConjecture.LogBound.SeedEstimates.PeriodEntries
import SectionConjecture.LogBound.SeedEstimates.PeriodSquare

/-!
# Bound the periods of rational images and inverse images

The rational splitting controls one direction directly. The period
square yields full rank of the de Rham map at each point of the
window. Its uniformly bounded one-sided inverse controls the other
direction, even when different minors are needed at different points.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

namespace PeriodBound

variable {R P : Type} [CommRing R] [TopologicalSpace P] {W : Set P}
    {φ : P → R →+* ℂ} {i j : FI}
    {X : P → PointComparison i} {Y : P → PointComparison j} {f : Arrow R i j}

private theorem dr_continuous (f : Arrow R i j)
    (h : ∀ a, ContinuousOn (fun p => φ p a) W) :
    ContinuousOn (fun p => f.dr.map (φ p)) W := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact continuous_matrix fun i j => (h (f.dr i j)).domRestrict

theorem image (hW : IsCompact W) (h : ∀ a, ContinuousOn (fun p => φ p a) W)
    (sq : f.agrees φ X Y) (epi : Function.Surjective f.betti.mulVec) (src : PeriodBound X W) :
    PeriodBound Y W := by
  let A := fun p => f.dr.map (φ p)
  let B := f.betti.map (algebraMap ℚ ℂ)
  have cont : ContinuousOn A W := dr_continuous f h
  have eq (p) : (Y p).P.val * A p = B * (X p).P.val := (sq p).P
  obtain ⟨C, hc⟩ := right_complex f.betti epi
  have right (p) (_ : p ∈ W) : ∃ U : Matrix i j ℂ, A p * U = 1 :=
    ⟨_, right_dr (eq p) hc⟩
  obtain ⟨U, hu, bu⟩ := compact_right W hW A cont right
  obtain ⟨val, inv⟩ := src.split
  refine join ?_ ?_
  · refine (((EntriesBounded.const B).mul val).mul bu).congr ?_
    intro p hp
    rw [← eq p, Matrix.mul_assoc, hu p hp, Matrix.mul_one]
  · refine (((EntriesBounded.of_compact hW cont).mul inv).mul (EntriesBounded.const C)).congr ?_
    intro p _
    rw [inverse_square (eq p), Matrix.mul_assoc, show B * C = 1 from hc, Matrix.mul_one]

theorem inverse_image (hW : IsCompact W) (h : ∀ a, ContinuousOn (fun p => φ p a) W)
    (sq : f.agrees φ X Y) (mono : Function.Injective f.betti.mulVec) (dst : PeriodBound Y W) :
    PeriodBound X W := by
  let A := fun p => f.dr.map (φ p)
  let B := f.betti.map (algebraMap ℚ ℂ)
  have cont : ContinuousOn A W := dr_continuous f h
  have eq (p) : (Y p).P.val * A p = B * (X p).P.val := (sq p).P
  obtain ⟨C, hc⟩ := left_complex f.betti mono
  have left (p) (_ : p ∈ W) : ∃ U : Matrix i j ℂ, U * A p = 1 :=
    ⟨_, left_dr (eq p) hc⟩
  obtain ⟨U, hu, bu⟩ := compact_left W hW A cont left
  obtain ⟨val, inv⟩ := dst.split
  refine join ?_ ?_
  · refine ((EntriesBounded.const C).mul (val.mul (.of_compact hW cont))).congr ?_
    intro p _
    rw [eq p, ← Matrix.mul_assoc, show C * B = 1 from hc, Matrix.one_mul]
  · have u : EntriesBounded W U := bu
    refine (u.mul (inv.mul (.const B))).congr ?_
    intro p hp
    rw [← inverse_square (eq p), ← Matrix.mul_assoc, hu p hp, Matrix.one_mul]

end PeriodBound
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
