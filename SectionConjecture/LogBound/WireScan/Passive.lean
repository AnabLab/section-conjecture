import SectionConjecture.LogBound.WireScan.Product

/-!
# Integral operations on a repeated valued wire

Equations (21.4) and (22.1) (`eq:sign5`). We let a rectangular
matrix act on the unused factor. The identity on the occupied
factor is implemented on its port space, which can be different
from its hub space.
-/

open Matrix

namespace SectionConjecture.LogBound.WireScan

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open OAI.Analysis
open Filter ValuedAction WireTensor ValuedReading
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R S X : Reg ι} {d : Bulk ι}

/-- Extend a matrix across the register held fixed. -/
def extend (M : Mats S.toFrame R) (X : Reg ι) :
    Mats (S.prod X).toFrame (R.prod X) :=
  fun i => M i ⊗ₖ (1 : Matrix (X i) (X i) ℂ)

omit [HasFullValueGroup] in
/-- The port operator for an integral change on the unused factor. -/
theorem port {I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype K] [DecidableEq K] (M : Matrix J I ℂ) (g : Gen K) :
    ((Gen.wire 0 I).prod g).pp.Action ((Gen.wire 0 J).prod g).pp
      (M ⊗ₖ (1 : Matrix K K ℂ))
      (M ⊗ₖ (1 : Matrix g.portLayout.port g.portLayout.port ℂ)) := by
  intro v x hx
  rw [PP.sol_pp] at hx ⊢
  rw [mulVec_mulVec, ← hx, mulVec_mulVec]
  dsimp only [Gen.prod, Gen.wire]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

variable {G : Product W X} {M : Mats S.toFrame R} {N : Mats R.toFrame S}
  (f : W.Fits (R.prod X).bulk d) (g : W.Fits (S.prod X).bulk d)

/-- Integral matrices have zero cost on the repeated presentation. -/
theorem literal (G : Product W X) (hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1) :
    (((Product.origin W R).prod G).native.rescale f).Lit
      (((Product.origin W S).prod G).native.rescale g) (extend M X) := by
  refine ⟨fun _ => 0, by simpa using W.mild_const 0, ?_⟩
  filter_upwards [hm] with i hi
  have h := cost (ValuedColumnCost.atom (W.t i) 0 hi)
    (ValuedColumnCost.one (W.t i) (G.wire i).gen.portLayout)
  rw [add_zero] at h
  exact ⟨_, h, port (M i) (G.wire i).gen⟩

variable [ValuedLatticeLaws] (k : G.Plays)

/-- The corresponding arrow on the common volume scale. -/
theorem maps (hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1) :
    ((Product.repeatOn R k).val.rescale f).Arrow
      ((Product.repeatOn S k).val.rescale g) (extend M X) := by
  have h := (literal f g G hm).lat_arrow
  rw [ValuedPresentation.rescale_lat, ValuedPresentation.rescale_lat] at h
  exact h

/-- Restrict along a split inclusion with integral retraction. -/
theorem pull (hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1)
    (hn : ∀ᶠ i in W.U, matrixMaxNorm (N i) ≤ 1)
    (he : ∀ i, extend N X i * extend M X i = 1) (hi : ∀ i, Inj (extend M X i)) :
    ((Product.repeatOn S k).val.rescale g).pull (R.prod X).toFrame (extend M X) hi =
      (Product.repeatOn R k).val.rescale f :=
  ValuedLattice.pull_eq_of_inverse he (maps f g k hm) (maps g f k hn)

/-- Project along a split surjection with integral section. -/
theorem push (hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1)
    (hn : ∀ᶠ i in W.U, matrixMaxNorm (N i) ≤ 1)
    (he : ∀ i, extend M X i * extend N X i = 1) (hs : ∀ i, Surj (extend M X i)) :
    ((Product.repeatOn R k).val.rescale f).push (S.prod X).toFrame (extend M X) hs =
      (Product.repeatOn S k).val.rescale g :=
  ValuedLattice.push_eq_of_inverse he (maps f g k hm) (maps g f k hn)

end
end SectionConjecture.LogBound.WireScan
