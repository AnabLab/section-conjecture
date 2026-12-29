import SectionConjecture.LogBound.PlaneAnchor.OrdinateInfinity
import SectionConjecture.LogBound.PlaneAnchor.OrdinateOverlap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # The two monic chart equations

Use the characteristic polynomial of multiplication by the ordinate in
each finite algebra. The common localization identifies the degrees and
determines the terms at infinity, even at a ramified fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial Module

/-- The coefficient of the highest possible power of the abscissa in
each row is the corresponding coefficient of the opposite fibre at zero. -/
def ChartDegrees {K : Type} [Field K] (m : ℕ) (H G : K[X][X]) : Prop :=
  H.Monic ∧ G.Monic ∧ H.natDegree = m ∧ G.natDegree = m ∧
    ∀ i ≤ m, (H.coeff i).natDegree ≤ m - i ∧
      (H.coeff i).coeff (m - i) = (G.coeff i).coeff 0

/-- Compare the characteristic polynomials without choosing bases as data. -/
theorem two_ordinates {K A B W : Type} [Field K] [Infinite K]
    [CommRing A] [CommRing B] [CommRing W]
    [Algebra K[X] A] [Algebra K[X] B] [Algebra A W] [Algebra B W]
    [Module.Finite K[X] A] [Module.Free K[X] A]
    [Module.Finite K[X] B] [Module.Free K[X] B]
    [IsLocalization.Away (algebraMap K[X] A X) W]
    [IsLocalization.Away (algebraMap K[X] B X) W]
    (hc : ∀ t : K, algebraMap A W (algebraMap K[X] A (C t)) =
      algebraMap B W (algebraMap K[X] B (C t)))
    (hu : algebraMap A W (algebraMap K[X] A X) * algebraMap B W (algebraMap K[X] B X) = 1)
    (y : A) (z : B)
    (hy : algebraMap A W y = algebraMap A W (algebraMap K[X] A X) * algebraMap B W z) :
    ChartDegrees (finrank K[X] A) (Algebra.lmul K[X] A y).charpoly
      (Algebra.lmul K[X] B z).charpoly := by
  let a := Module.finBasis K[X] A
  let b := Module.finBasis K[X] B
  obtain ⟨e, he⟩ := ordinate_overlap hc hu y z hy a b
  have hr : finrank K[X] B = finrank K[X] A := Fin.equiv_iff_eq.mp ⟨e⟩
  refine ⟨LinearMap.charpoly_monic _, LinearMap.charpoly_monic _,
    LinearMap.charpoly_natDegree _, (LinearMap.charpoly_natDegree _).trans hr, ?_⟩
  have h := ordinate_infinity _ _ he
  simp only [LinearMap.charpoly_toMatrix] at h
  exact h

end SectionConjecture.LogBound.PlaneAnchor
