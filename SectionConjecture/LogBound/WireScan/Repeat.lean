import SectionConjecture.LogBound.WireScan.Passive

/-!
# Scanning a repeated valued wire

The baseline in (21.4), Lemma 21.4 (`lem:permfix`) and §22.
The frequency suffix and its first window are exact split
coordinates on the unused register. Both changes of volume scale
are made explicit.
-/

open Matrix

namespace SectionConjecture.LogBound.WireScan

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window
open OAI.Analysis
open Filter ValuedAction WireTensor ValuedReading
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {X : Reg ι} {P : ℕ} [NeZero P] (p : Fin P)
  (m : ι → ℕ) [∀ i, NeZero (m i)] [ValuedLatticeLaws]
  {G : Product W X} (k : G.Plays)

/-- First restrict to the suffix at the full volume scale. -/
theorem nonpast :
    (Product.repeatOn (belt P m) k).val.pull ((aisle p m).prod X).toFrame
      (cutAt p m X).r (cutAt p m X).inj_r =
        (Product.repeatOn (aisle p m) k).val.rescale
          (ValuedScan.fits_inj W (cutAt p m X).r (cutAt p m X).inj_r) := by
  let M : Mats (belt P m).toFrame (aisle p m) := fun i => cut p (m i)
  let N : Mats (aisle p m).toFrame (belt P m) := fun i => (M i)ᴴ
  have hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1 :=
    .of_forall fun i => (ValuedScan.selector (seat p (m i))).2
  have hn : ∀ᶠ i in W.U, matrixMaxNorm (N i) ≤ 1 := by
    refine .of_forall fun i => ?_
    change matrixMaxNorm (rd (seat p (m i)))ᴴᴴ ≤ 1
    rw [conjTranspose_conjTranspose]
    exact (ValuedScan.selector _).1
  have he (i) : extend N X i * extend M X i = 1 := by
    have hi := blot_iso p m X i
    rw [blot, conjTranspose_kronecker, conjTranspose_one] at hi
    exact hi
  have h := pull (ValuedScan.fits_inj W (cutAt p m X).r (cutAt p m X).inj_r)
    (Pace.fits_refl ..) k hm hn he (cutAt p m X).inj_r
  rw [ValuedLattice.rescale_self] at h
  exact h

/-- Then project away the future, still at the bulk of the full belt. -/
theorem present :
    ValuedGain.present (cutAt p m X) (Product.repeatOn (belt P m) k).val =
      (Product.repeatOn (rack m) k).val.rescale
        (ValuedScan.fits_inj W (cutAt p m X).embed (cutAt p m X).inj_embed) := by
  rw [ValuedGain.present, nonpast]
  let M : Mats (rack m).toFrame (aisle p m) := fun i => see p (m i)
  let N : Mats (aisle p m).toFrame (rack m) := fun i => (M i)ᴴ
  have hm : ∀ᶠ i in W.U, matrixMaxNorm (M i) ≤ 1 :=
    .of_forall fun i => (ValuedScan.selector (slot p (m i))).1
  have hn : ∀ᶠ i in W.U, matrixMaxNorm (N i) ≤ 1 :=
    .of_forall fun i => (ValuedScan.selector (slot p (m i))).2
  have he (i) : extend M X i * extend N X i = 1 := by
    have hi := read_epi p m X i
    rw [Window.read, conjTranspose_kronecker, conjTranspose_one] at hi
    exact hi
  exact push _ _ k hm hn he (cutAt p m X).surj_m

/-- Every window, including the endpoints, has the same repeated input. -/
theorem scan_repeat :
    ValuedScan.scan p (Product.repeatOn (belt P m) k) = Product.repeatOn (rack m) k := by
  apply Component.ext
  rw [ValuedScan.scan_val, present, ValuedLattice.rescale_rescale, ValuedLattice.rescale_self]

end
end SectionConjecture.LogBound.WireScan
