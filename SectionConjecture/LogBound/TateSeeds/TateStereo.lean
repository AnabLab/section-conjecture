import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiDivided
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DigitPair

/-!
# The full paired input of a scalar line

Fxstart 26–42, [S] 8382–8426. Relabel both sides of the primitive
quotient on equal-width bands. The real and imaginary signs occur
in both pairings, so no additional sign enters the label map.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.NumberTheory.Transcendence Modularity.Pat PeriodBounds DigitWindows Matrix
open scoped Matrix

/-- Read the primitive covector on each part of the full panel.
Record the transpose on labels by its actual divided-power coefficients,
including the binomial factors. The regions may have different offsets. -/
theorem tate_stereo [Digit] {K L : Region} (equal : K.len = L.len)
    (m : ℕ) (q v : Fin 2 → Word K) (unit : q ⬝ᵥ v = 1) :
    let A := PairedData.stereo (Fin (m+1)) K
    let B := PairedData.stereo Unit L
    ∃ f : A.W →+ B.W, Function.Surjective f ∧
      (∀ x b, (f x ((), b)).val = (DP.eval q (m := m) (fun i => x (i, b))).val) ∧
      (∀ y i b, (PairedData.tr A B f y (i, b)).val =
        (DP.eval q (m := m) (Pi.single i 1) * ((y ((), b)).val : Word K) : Word K).val) := by
  intro A B
  have hN : Digit.val ^ K.len = Digit.val ^ L.len := by rw [equal]
  let e : Word K ≃+* Word L := ZMod.ringEquivCongr hN
  have e_symm (y : Word L) : e.symm y = ((y.val : ℕ) : Word K) := by
    apply ZMod.val_injective
    have h := ZMod.ringEquivCongr_val hN (e.symm y)
    rw [show ZMod.ringEquivCongr hN (e.symm y) = y from e.apply_symm_apply y] at h
    rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (ZMod.val_lt y) hN.symm)]
  have ofZ (a : Word K) :
      QZ.ofZMod (Digit.val ^ K.len) a = QZ.ofZMod (Digit.val ^ L.len) (e a) := by
    have hq : ((Digit.val ^ K.len : ℕ) : ℚ) = ((Digit.val ^ L.len : ℕ) : ℚ) := by rw [hN]
    rw [QZ.ofZMod_apply, QZ.ofZMod_apply, ZMod.ringEquivCongr_val, hq]
  have lin (c : Fin (m+1) → Word K) :
      DP.eval q (m := m) c = ∑ i, c i * DP.eval q (m := m) (Pi.single i 1) := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext j
    simp [Pi.single_apply]
  let f : A.W →+ B.W := AddMonoidHom.mk'
    (fun x j => e (DP.eval q (m := m) (fun i => x (i, j.2))))
    (by
      intro x y
      funext j
      change e (DP.eval q (m := m) ((fun i => x (i, j.2)) + fun i => y (i, j.2))) = _
      rw [map_add, map_add]
      rfl)
  let g : B.X →+ A.X := AddMonoidHom.mk'
    (fun y j => DP.eval q (m := m) (Pi.single j.1 1) * e.symm (y ((), j.2)))
    (by
      intro y z
      funext j
      change _ * e.symm (y ((), j.2) + z ((), j.2)) = _
      rw [map_add, mul_add]
      rfl)
  have hf (x : A.W) (b : Bool) : f x ((), b) = e (DP.eval q (m := m) (fun i => x (i, b))) := rfl
  have hg (y : B.X) (i : Fin (m+1)) (b : Bool) :
      g y (i, b) = DP.eval q (m := m) (Pi.single i 1) * e.symm (y ((), b)) := rfl
  have htr : PairedData.tr A B f = g := by
    refine (PairedData.tr_eq_iff ..).mpr fun y x => ?_
    have key (b : Bool) :
        e (∑ i, DP.eval q (m := m) (Pi.single i 1) * e.symm (y ((), b)) * x (i, b)) =
          y ((), b) * e (DP.eval q (m := m) fun i => x (i, b)) := by
      rw [lin (fun i => x (i, b)), map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_mul, e.apply_symm_apply]
      ring
    rw [PairedData.char_stereo, PairedData.char_stereo, ofZ]
    congr 1
    simp only [dotProduct, Fintype.univ_unit, Finset.sum_singleton, hg, hf, map_sub, key]
  refine ⟨f, ?_, fun x b => by rw [hf, ZMod.ringEquivCongr_val], fun y i b => ?_⟩
  · intro y
    refine ⟨fun j => e.symm (y ((), j.2)) * DP.pure m v j.1, ?_⟩
    funext ⟨u, b⟩
    rw [hf]
    change e (DP.eval q (m := m) (e.symm (y ((), b)) • DP.pure m v)) = y (u, b)
    rw [map_smul, DP.eval_pure, unit, one_pow, smul_eq_mul, mul_one, e.apply_symm_apply]
  · rw [htr, hg, e_symm]

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
