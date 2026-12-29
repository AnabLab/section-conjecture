import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A continuous parametrization of the vanishing circle through deformation

Let `p_a(x) = x ^ d - d a ^ (d - 1) x + (d - 1) a ^ d`, and let `z (h, s)` be a continuous family
of roots of `p_h(x) = -s` in the upper half-plane, with `z (h, 0) = h`. For `r ^ d = -1` the map
that sends `u < 0` to `r z (h, u ^ 2)` and `u ≥ 0` to `r` times the conjugate of `z (h, u ^ 2)` is
continuous in `(h, u)`, injective in `u`, and satisfies `p_{r h} = u ^ 2`. At `h = 0` it
parametrizes two arms with multipliers `r ^ 2` and `1`. This is the theorem
`SectionConjecture.LogBound.PlaneAnchor.Fermat.signed_lift`.

Source: C2 step 6 of the plan on issue #2721. The hypotheses on `z` are those that the upper
branch of the Fermat deformation satisfies (C2 step 5).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

/-- The two choices of square root are encoded by the sign of the real input. -/
def signedLift (r : ℂ) (z : ℝ × ℝ → ℂ) (h u : ℝ) : ℂ :=
  r * (if u < 0 then z (h, u ^ 2) else star (z (h, u ^ 2)))

/-- The deformed Fermat polynomial `x ^ d - d a ^ (d - 1) x + (d - 1) a ^ d`, which has a double
root at `x = a`. -/
def deform (d : ℕ) (a x : ℂ) : ℂ :=
  x ^ d - (d : ℂ) * a ^ (d - 1) * x + ((d : ℂ) - 1) * a ^ d

namespace SignedLift

/-- `deform` is homogeneous of degree `d` in both variables together. -/
lemma deform_mul {d : ℕ} (hd : d ≠ 0) (r a x : ℂ) :
    deform d (r * a) (r * x) = r ^ d * deform d a x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  simp only [deform, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

/-- `a` is a root of `deform d a`. -/
lemma deform_self {d : ℕ} (hd : d ≠ 0) (a : ℂ) : deform d a a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  simp only [deform, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

/-- For a real parameter, `deform` commutes with complex conjugation. -/
lemma deform_star (d : ℕ) (h : ℝ) (x : ℂ) :
    deform d (h : ℂ) (star x) = star (deform d (h : ℂ) x) := by
  simp [deform]

/-- The two formulas for the signed lift agree on `u = 0`, so they paste to a continuous map. -/
lemma continuousOn_signedLift (r : ℂ) {z : ℝ × ℝ → ℂ}
    (cont : ContinuousOn z (Set.Ici 0 ×ˢ Set.Ici 0))
    (zero : ∀ h : ℝ, 0 ≤ h → z (h, 0) = (h : ℂ)) :
    ContinuousOn (Function.uncurry (signedLift r z)) (Set.Ici 0 ×ˢ Set.univ) := by
  have key : ContinuousOn (fun p : ℝ × ℝ => z (p.1, p.2 ^ 2)) (Set.Ici 0 ×ˢ Set.univ) :=
    cont.comp (by fun_prop) fun p hp => ⟨hp.1, sq_nonneg p.2⟩
  have hS : (Set.Ici 0 ×ˢ Set.univ : Set (ℝ × ℝ)) =
      Set.Ici 0 ×ˢ Set.Iic 0 ∪ Set.Ici 0 ×ˢ Set.Ici 0 := by
    rw [← Set.prod_union, Set.Iic_union_Ici]
  rw [hS]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Ici.prod isClosed_Iic)
    (isClosed_Ici.prod isClosed_Ici)
  · refine ((continuousOn_const (c := r)).mul
      (key.mono (Set.prod_mono_right (Set.subset_univ _)))).congr ?_
    rintro ⟨h, u⟩ ⟨hh, hu⟩
    rcases (show u ≤ 0 from hu).lt_or_eq with hu | rfl
    · simp [signedLift, hu]
    · simp [signedLift, zero h hh]
  · refine ((continuousOn_const (c := r)).mul
      (key.mono (Set.prod_mono_right (Set.subset_univ _))).star).congr ?_
    rintro ⟨h, u⟩ ⟨-, hu⟩
    simp [signedLift, not_lt.mpr (show 0 ≤ u from hu)]

end SignedLift

open SignedLift in
/-- Applying this continuous injection in both variables realizes the collapsing disks
over x^2 + y^2 ≤ t. Only the closed half-plane is used.

The two formulas agree at `u = 0`, where `z (h, 0) = h` is real, so they paste. The equation
follows from the homogeneity of `deform` and its invariance under conjugation. It determines
`u ^ 2`, and the sign of `u` is determined by the sign of the imaginary part. -/
theorem signed_lift {d : ℕ} (hd : 3 ≤ d) {r : ℂ} (hr : r ^ d = -1) (hr' : ‖r‖ = 1)
    (z : ℝ × ℝ → ℂ)
    (cont : ContinuousOn z (Set.Ici 0 ×ˢ Set.Ici 0))
    (zero : ∀ h : ℝ, 0 ≤ h → z (h, 0) = (h : ℂ))
    (rim : ∀ s : ℝ, 0 ≤ s → z (0, s) = r * (↑(s ^ (1 / (d : ℝ))) : ℂ))
    (eq : ∀ h s : ℝ, 0 ≤ h → 0 < s → deform d (h : ℂ) (z (h, s)) = -(s : ℂ))
    (upper : ∀ h s : ℝ, 0 ≤ h → 0 < s → 0 < (z (h, s)).im) :
    ContinuousOn (Function.uncurry (signedLift r z)) (Set.Ici 0 ×ˢ Set.univ) ∧
    (∀ h : ℝ, 0 ≤ h → Function.Injective (signedLift r z h)) ∧
    (∀ h u : ℝ, 0 ≤ h →
      deform d (r * h) (signedLift r z h u) = (u : ℂ) ^ 2) ∧
    (∀ u : ℝ, signedLift r z 0 u =
      (if u < 0 then r ^ 2 else 1) * (↑((u ^ 2) ^ (1 / (d : ℝ))) : ℂ)) := by
  have hd0 : d ≠ 0 := by omega
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by simp [hr'])
  have root : ∀ h u : ℝ, 0 ≤ h → deform d (h : ℂ) (z (h, u ^ 2)) = -(u : ℂ) ^ 2 := by
    intro h u hh
    rcases eq_or_ne u 0 with rfl | hu
    · simp [zero h hh, deform_self hd0]
    · rw [eq h (u ^ 2) hh (by positivity), Complex.ofReal_pow]
  have equation : ∀ h u : ℝ, 0 ≤ h →
      deform d (r * h) (signedLift r z h u) = (u : ℂ) ^ 2 := by
    intro h u hh
    rw [signedLift, deform_mul hd0, hr]
    split_ifs
    · rw [root h u hh]; ring
    · rw [deform_star, root h u hh]; simp
  have opposite : ∀ h u v : ℝ, 0 ≤ h → u < 0 → 0 ≤ v → u ^ 2 = v ^ 2 →
      signedLift r z h u ≠ signedLift r z h v := by
    intro h u v hh hu hv huv H
    rw [signedLift, signedLift, ite_eq_left hu, ite_eq_right hv.not_gt, ← huv] at H
    have him := congrArg Complex.im (mul_left_cancel₀ hr0 H)
    rw [Complex.star_def, Complex.conj_im] at him
    linarith [upper h (u ^ 2) hh (sq_pos_of_neg hu)]
  refine ⟨continuousOn_signedLift r cont zero, fun h hh u v H => ?_, equation, fun u => ?_⟩
  · have hsq : u ^ 2 = v ^ 2 := by
      have := (equation h u hh).symm.trans ((congrArg _ H).trans (equation h v hh))
      exact_mod_cast this
    rcases lt_or_ge u 0 with hu | hu <;> rcases lt_or_ge v 0 with hv | hv
    · exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (by intro; linarith)
    · exact absurd H (opposite h u v hh hu hv hsq)
    · exact absurd H.symm (opposite h v u hh hv hu hsq.symm)
    · exact (sq_eq_sq₀ hu hv).mp hsq
  · rw [signedLift, rim _ (sq_nonneg u)]
    split_ifs
    · ring
    · have hrr : r * star r = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr']; simp
      rw [star_mul', ← mul_assoc, hrr, Complex.star_def, Complex.conj_ofReal]

end SectionConjecture.LogBound.PlaneAnchor.Fermat
