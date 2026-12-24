import SectionConjecture.LogBound.TapWindows.Array

/-!
# Exact selection on a centered repeated generator

Lemma 22.1. The scalar correction of the original generator
applies both before and after a window has been selected. Use
the two split maps at a common bulk, then normalize the bulk.
-/

namespace SectionConjecture.LogBound.TapWindows

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open Matrix Filter Schanuel.ShiftedLattice
open scoped Classical Kronecker ValuedScan
open Schanuel.Window WireTensor
open ValuedScan (cutAt scan)

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {R S X : Reg ι} {d : Bulk ι}


variable [ValuedLatticeLaws] (q : Source W X)

/-- The origin factor contributes no volume at the native bulk. -/
theorem volume (R : Reg ι) :
    vol (array R q).rep.lat = vol q.rep.lat := by
  have z : vol (Source.origin W R).rep.lat = 0 := by
    rw [Source.volume]
    apply trim_zero
    apply tendsto_const_nhds.congr'
    exact .of_forall fun i => (Gen.vol_wireₚ (W.bell i) 0).symm
  rw [array, Source.volume_prod, z, zero_add]

/-- A single scalar on the active register suffices for every
size of unused register. -/
theorem centered (R : Reg ι) :
    ValuedCenter.center (array R q).rep.lat =
      charged R q (ValuedCenter.correction q.rep) := by
  symm
  apply ValuedCenter.eq_center
  rw [ValuedCenter.volume, volume, ← ValuedCenter.volume]
  exact ValuedCenter.cancel q.rep

variable {P : ℕ} [NeZero P] (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)]

open WireScan (extend)

/-- First retain the suffix, including the present and the future. -/
theorem suffix (s : ι → ℝ) :
    (charged (belt P m) q s).pull ((aisle p m).prod X).toFrame
      (cutAt p m X).r (cutAt p m X).inj_r =
        (charged (aisle p m) q s).rescale
          (ValuedScan.fits_inj W (cutAt p m X).r (cutAt p m X).inj_r) := by
  let f := ValuedScan.fits_inj W (cutAt p m X).r (cutAt p m X).inj_r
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
  have h := ValuedLattice.pull_eq_of_inverse (hm := (cutAt p m X).inj_r) he
    (maps q f (Pace.fits_refl ..) s hm) (maps q (Pace.fits_refl ..) f s hn)
  rw [ValuedLattice.rescale_self] at h
  exact h

/-- Remove the future and renormalize. Each window gives the
same lattice, including the end windows. -/
theorem extract (s : ι → ℝ) :
    (ValuedGain.present (cutAt p m X) (charged (belt P m) q s)).rescale
      (ValuedScan.fits m X P W) = charged (rack m) q s := by
  rw [ValuedGain.present, suffix]
  let f := ValuedScan.fits_inj W (cutAt p m X).r (cutAt p m X).inj_r
  let g := ValuedScan.fits_inj W (cutAt p m X).embed (cutAt p m X).inj_embed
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
  have h := ValuedLattice.push_eq_of_inverse (hm := (cutAt p m X).surj_m) he
    (maps q f g s hm) (maps q g f s hn)
  rw [h, ValuedLattice.rescale_rescale, ValuedLattice.rescale_self]

/-- The actual centered reference after the finite-place scan. -/
theorem reference (x : ValuedOriginComponent W ((belt P m).prod X))
    (hx : x.val = ValuedCenter.center (array (belt P m) q).rep.lat) :
    (scan p x).val = ValuedCenter.center (array (rack m) q).rep.lat := by
  rw [ValuedScan.scan_val, hx, centered, centered, extract]

end
end SectionConjecture.LogBound.TapWindows
