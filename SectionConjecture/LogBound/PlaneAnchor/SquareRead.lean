import SectionConjecture.LogBound.PlaneAnchor.FermatGraph
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatGraph

open OAI.NumberTheory.Transcendence Betti

variable (d : ℕ) [NeZero d]

/-- Adjacent squares telescope in each coordinate, even for a class
which has no extension to the points at infinity. -/
theorem square_lines (v : cohom ℚ (Curve d) 1) :
    (∀ i : ℕ, (∑ j : ZMod d, loopValue (square d i j.val) v) = 0) ∧
    (∀ j : ℕ, (∑ i : ZMod d, loopValue (square d i.val j) v) = 0) := by
  obtain ⟨c, hc, hv⟩ := Cx.cl_surj v
  have hζ : ζ d ^ d = 1 := (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).pow_eq_one
  -- Arcs whose indices agree modulo `d` coincide, so `c` takes the same value on them.
  have harc {i j i' j' : ℕ} (hi : (i : ZMod d) = i') (hj : (j : ZMod d) = j') :
      pathEval (arcAt d i j) c = pathEval (arcAt d i' j') c := by
    have hpow {m n : ℕ} (h : (m : ZMod d) = n) : ζ d ^ m = ζ d ^ n := by
      rw [pow_eq_pow_mod m hζ, pow_eq_pow_mod n hζ, (ZMod.natCast_eq_natCast_iff' m n d).mp h]
    refine DFunLike.congr_fun (pathEval_congr fun u => Subtype.ext ?_) c
    change (ζ d ^ i * ((u : ℝ) : ℂ), ζ d ^ j * (arcY d u : ℂ)) =
      (ζ d ^ i' * ((u : ℝ) : ℂ), ζ d ^ j' * (arcY d u : ℂ))
    rw [hpow hi, hpow hj]
  have hsucc (k : ZMod d) : (((k + 1).val : ℕ) : ZMod d) = ((k.val + 1 : ℕ) : ZMod d) := by
    simp
  -- Each square reads the difference of two adjacent differences of arc values.
  have hsq (i j : ℕ) : loopValue (square d i j) v =
      (pathEval (arcAt d i j) c - pathEval (arcAt d (i + 1) j) c) -
        (pathEval (arcAt d i (j + 1)) c - pathEval (arcAt d (i + 1) (j + 1)) c) := by
    rw [← hv, loopValue_cl _ hc]
    simp only [square, pathEval_trans hc, pathEval_symm hc]
    abel
  -- A cyclic sum of consecutive differences vanishes after the shift `k ↦ k + 1`.
  have tele (G : ℕ → ℚ) : ∑ k : ZMod d, (G k.val - G (k + 1).val) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod d)) fun k => G k.val).symm
  constructor
  · intro i
    refine (Finset.sum_congr rfl fun k _ => ?_).trans
      (tele fun j => pathEval (arcAt d i j) c - pathEval (arcAt d (i + 1) j) c)
    simp only [hsq, harc rfl (hsucc k)]
  · intro j
    refine (Finset.sum_congr rfl fun k _ => ?_).trans
      (tele fun i => pathEval (arcAt d i j) c - pathEval (arcAt d i (j + 1)) c)
    simp only [hsq, harc (hsucc k) rfl]
    abel

/-- Record the effect of pulling back along either rotation, with
all wraparounds of the indices included. -/
theorem square_shift (v : cohom ℚ (Curve d) 1) (i j k l : ℕ) :
    loopValue (square d i j) ((pull ℚ (rot d k l)).H 1 v) =
      loopValue (square d ((i + k) % d) ((j + l) % d)) v := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj v
  have hζ : ζ d ^ d = 1 := (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).pow_eq_one
  have hpow {m n : ℕ} (h : (m : ZMod d) = n) : ζ d ^ m = ζ d ^ n := by
    rw [pow_eq_pow_mod m hζ, pow_eq_pow_mod n hζ, (ZMod.natCast_eq_natCast_iff' m n d).mp h]
  -- The rotation carries each arc to the arc with translated indices.
  have harc {i j i' j' : ℕ} (hi : ((i + k : ℕ) : ZMod d) = i')
      (hj : ((j + l : ℕ) : ZMod d) = j') :
      pathEval (arcAt d i j) ((pull ℚ (rot d k l)).f 1 c) = pathEval (arcAt d i' j') c := by
    rw [pathEval_pull]
    refine DFunLike.congr_fun (pathEval_congr fun u => Subtype.ext ?_) c
    change (ζ d ^ k * (ζ d ^ i * ((u : ℝ) : ℂ)), ζ d ^ l * (ζ d ^ j * (arcY d u : ℂ))) =
      (ζ d ^ i' * ((u : ℝ) : ℂ), ζ d ^ j' * (arcY d u : ℂ))
    rw [← hpow hi, ← hpow hj, pow_add, pow_add]
    congr 1 <;> ring
  have hmod (m n : ℕ) : ((m + n : ℕ) : ZMod d) = (((m + n) % d : ℕ) : ZMod d) :=
    (ZMod.natCast_mod _ _).symm
  have hmod' (m n : ℕ) : ((m + 1 + n : ℕ) : ZMod d) = (((m + n) % d + 1 : ℕ) : ZMod d) := by
    push_cast [ZMod.natCast_mod]
    ring
  have hc' := hc.map (pull ℚ (rot d k l))
  rw [Cx.Hom.H_cl _ hc, loopValue_cl _ hc', loopValue_cl _ hc]
  simp only [square, pathEval_trans hc', pathEval_symm hc', pathEval_trans hc, pathEval_symm hc]
  rw [harc (hmod i k) (hmod j l), harc (hmod i k) (hmod' j l), harc (hmod' i k) (hmod' j l),
    harc (hmod' i k) (hmod j l)]

end SectionConjecture.LogBound.PlaneAnchor.FermatGraph
