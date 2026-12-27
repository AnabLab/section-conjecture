import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniformly separated polygonal paths

This file proves the uniform choice of rotations and the bounds for the seven segments
of the explicit comb paths in C2 step 5 of the plan on issue #2721 (work item #2992).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

/-- A finite family of positive numbers has a positive common lower bound at most one. -/
private lemma finite_lower_bound {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : ∀ a ∈ s, 0 < f a) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ a ∈ s, c ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc, hc1, hcs⟩ := ih (fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
    refine ⟨min c (f a), lt_min hc (h a (Finset.mem_insert_self _ _)),
      (min_le_left _ _).trans hc1, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hcs b hb)

/-- A finite family of nonzero complex numbers admits a unit direction with nonzero
real projections. The finitely many forbidden slopes can be avoided in the real line. -/
private lemma avoiding_direction {α : Type*} [Fintype α] (v : α → ℂ)
    (hv : ∀ a, v a ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ a, (u * v a).re ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := (Set.finite_range (fun a ↦ (v a).re / (v a).im)).exists_notMem
  let w : ℂ := 1 + (t : ℂ) * Complex.I
  have hw : w ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [w] at this
  have hwv (a : α) : (w * v a).re ≠ 0 := by
    intro h
    have he : (v a).re - t * (v a).im = 0 := by simpa [w, Complex.mul_re] using h
    by_cases hi : (v a).im = 0
    · have hre : (v a).re = 0 := by simpa [hi] using he
      exact hv a (Complex.ext hre hi)
    · apply ht
      refine ⟨a, ?_⟩
      apply (div_eq_iff hi).2
      linarith
  refine ⟨(‖w‖ : ℂ)⁻¹ * w, ?_, ?_⟩
  · simp [norm_inv, Complex.norm_real, hw]
  · intro a
    rw [mul_assoc]
    simpa [Complex.mul_re] using mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw))
      (hwv a)

/-- Compactness makes the projection bound uniform over all tuples of unit vectors. -/
private lemma uniform_directions (α : Type*) [Fintype α] :
    ∃ (U : Finset ℂ) (c : ℝ), 0 < c ∧ c ≤ 1 ∧ (∀ u ∈ U, ‖u‖ = 1) ∧
      ∀ v : α → ℂ, (∀ a, ‖v a‖ = 1) → ∃ u ∈ U, ∀ a, c ≤ |(u * v a).re| := by
  classical
  let A := {p : ℂ × ℝ // ‖p.1‖ = 1 ∧ 0 < p.2 ∧ p.2 ≤ 1}
  let K : Set (α → ℂ) := {v | ∀ a, ‖v a‖ = 1}
  have hK : IsCompact K := by
    convert isCompact_univ_pi (fun _ : α ↦ isCompact_sphere (0 : ℂ) 1) using 1
    ext v
    simp [K]
  let W : A → Set (α → ℂ) := fun p ↦ {v | ∀ a, p.val.2 / 2 < |(p.val.1 * v a).re|}
  have hW (p : A) : IsOpen (W p) := by
    simp only [W, Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro a
    exact isOpen_lt continuous_const
      ((Complex.continuous_re.comp (continuous_const.mul (continuous_apply a))).abs)
  have hcover : K ⊆ ⋃ p, W p := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := avoiding_direction v (fun a ↦ by
      have ha := hv a
      intro hz
      simp [hz] at ha)
    obtain ⟨c, hc, hc1, hcv⟩ := finite_lower_bound Finset.univ
      (fun a ↦ |(u * v a).re|) (fun a _ ↦ abs_pos.mpr (huv a))
    refine Set.mem_iUnion.mpr ⟨⟨(u, c), hu, hc, hc1⟩, ?_⟩
    intro a
    exact (by linarith : c / 2 < c).trans_le (hcv a (Finset.mem_univ _))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hW hcover
  obtain ⟨c, hc, hc1, hcs⟩ := finite_lower_bound s (fun p ↦ p.val.2 / 2)
    (fun p _ ↦ half_pos p.property.2.1)
  refine ⟨s.image (fun p ↦ p.val.1), c, hc, hc1, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact p.property.1
  · intro v hv
    obtain ⟨p, hp, hvp⟩ := Set.mem_iUnion₂.mp (hs hv)
    exact ⟨p.val.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      fun a ↦ (hcs p hp).trans (hvp a).le⟩

/-- One of a fixed finite list of rotations separates the projections.
The list and the constant only depend on the number of points. -/
theorem directions (n : ℕ) :
    ∃ (U : Finset ℂ) (c : ℝ), 0 < c ∧ c ≤ 1 ∧
      (∀ u ∈ U, ‖u‖ = 1) ∧ ∀ z : Fin n → ℂ, ∃ u ∈ U, ∀ i j,
        c * ‖z i - z j‖ ≤ |(u * z i).re - (u * z j).re| := by
  classical
  obtain ⟨U, c, hc, hc1, hU, h⟩ := uniform_directions (Fin n × Fin n)
  refine ⟨U, c, hc, hc1, hU, ?_⟩
  intro z
  let v : Fin n × Fin n → ℂ := fun a ↦
    if z a.1 - z a.2 = 0 then 1 else (‖z a.1 - z a.2‖ : ℂ)⁻¹ * (z a.1 - z a.2)
  have hv (a : Fin n × Fin n) : ‖v a‖ = 1 := by
    dsimp [v]
    split_ifs with ha
    · exact norm_one
    · simp [norm_inv, Complex.norm_real, ha]
  obtain ⟨u, hu, huv⟩ := h v hv
  refine ⟨u, hu, ?_⟩
  intro i j
  by_cases hij : z i - z j = 0
  · simp [hij]
  · have hn : 0 < ‖z i - z j‖ := norm_pos_iff.mpr hij
    have hh := huv (i, j)
    dsimp [v] at hh
    rw [ite_eq_right hij] at hh
    have he : (u * ((‖z i - z j‖ : ℂ)⁻¹ * (z i - z j))).re =
        ‖z i - z j‖⁻¹ * ((u * z i).re - (u * z j).re) := by
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [he, abs_mul, abs_of_pos (inv_pos.mpr hn)] at hh
    have := mul_le_mul_of_nonneg_right hh hn.le
    simpa [mul_assoc, hn.ne', mul_comm, mul_left_comm] using this

open Complex

/-- Coordinate bounds imply the norm bound needed for every vertex. -/
private lemma coordinate_norm_bound {R : ℝ} {w : ℂ}
    (hre : |w.re| ≤ R + 1) (him : |w.im| ≤ R + 2) : ‖w‖ ≤ 2 * (R + 2) := by
  have := Complex.norm_le_abs_re_add_abs_im w
  linarith

/-- Two access segments from a common base point and five segments around a
square, starting and ending the square at the midpoint of its lower edge. -/
def vertex (R r : ℝ) (z : ℂ) : Fin 8 → ℂ :=
  let h := -(↑(R + 2) : ℂ) * I
  ![h, (z.re : ℂ) + h, z - r * I, z + r - r * I, z + r + r * I,
    z - r + r * I, z - r - r * I, z - r * I]

def leg (R r : ℝ) (z : ℂ) (k : Fin 7) (t : ℝ) : ℂ :=
  (1 - (t : ℂ)) * vertex R r z k.castSucc + (t : ℂ) * vertex R r z k.succ

/-- All the displayed vertices lie in a fixed coordinate rectangle. -/
private lemma vertex_bounds {R r : ℝ} (hR : 1 ≤ R) (hr : 0 < r) (hr' : r ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ R) (k : Fin 8) :
    |(vertex R r w k).re| ≤ R + 1 ∧ |(vertex R r w k).im| ≤ R + 2 := by
  have hre := (abs_le.mp ((abs_re_le_norm w).trans hw))
  have him := (abs_le.mp ((abs_im_le_norm w).trans hw))
  constructor
  · apply abs_le.mpr
    fin_cases k <;> simp [vertex] <;> (try constructor) <;> linarith
  · apply abs_le.mpr
    fin_cases k <;> simp [vertex] <;> (try constructor) <;> linarith

/-- Interpolation between two bounded vertices preserves their norm bound. -/
private lemma interpolate_norm {B t : ℝ} {a b : ℂ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - (t : ℂ)) * a + (t : ℂ) * b‖ ≤ B := by
  have h1 : ‖1 - (t : ℂ)‖ = 1 - t := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have ht' : ‖(t : ℂ)‖ = t := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc
    _ ≤ ‖(1 - (t : ℂ)) * a‖ + ‖(t : ℂ) * b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by rw [norm_mul, norm_mul, h1, ht']
    _ ≤ (1 - t) * B + t * B := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hb ht.1)
    _ = B := by ring

/-- Except on the bottom access segment, the real coordinate stays within the square. -/
private lemma leg_re_bound {R r t : ℝ} (hr : 0 < r) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (w : ℂ) (k : Fin 7) (hk : k ≠ 0) : |(leg R r w k t).re - w.re| ≤ r := by
  apply abs_le.mpr
  have htr : 0 ≤ t * r := mul_nonneg ht.1 hr.le
  have htr' : t * r ≤ r := by nlinarith [ht.2]
  fin_cases k
  · exact (hk rfl).elim
  all_goals simp [leg, vertex, Complex.mul_re, Complex.mul_im]
  all_goals constructor <;> nlinarith

/-- Every segment stays at least the square radius from its own centre. -/
private lemma leg_self {R r t : ℝ} (hr' : r ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ R) (k : Fin 7) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    r ≤ ‖leg R r w k t - w‖ := by
  have him := (abs_le.mp ((abs_im_le_norm w).trans hw))
  have hre := abs_re_le_norm (leg R r w k t - w)
  have him' := abs_im_le_norm (leg R r w k t - w)
  fin_cases k
  · refine le_trans ?_ ((neg_le_abs _).trans him')
    simp [leg, vertex, Complex.mul_im, Complex.mul_re]
    nlinarith
  · refine le_trans ?_ ((neg_le_abs _).trans him')
    simp [leg, vertex, Complex.mul_im, Complex.mul_re]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2)
      (show 0 ≤ R + 2 + w.im - r by linarith)]
  · refine le_trans ?_ ((neg_le_abs _).trans him')
    simp [leg, vertex, Complex.mul_im, Complex.mul_re]
    nlinarith
  · refine le_trans ?_ ((le_abs_self _).trans hre)
    simp [leg, vertex, Complex.mul_im, Complex.mul_re]
    nlinarith
  · refine le_trans ?_ ((le_abs_self _).trans him')
    simp [leg, vertex, Complex.mul_im, Complex.mul_re]
    nlinarith
  · refine le_trans ?_ ((neg_le_abs _).trans hre)
    simp [leg, vertex, Complex.mul_im, Complex.mul_re]
    nlinarith
  · refine le_trans ?_ ((neg_le_abs _).trans him')
    simp [leg, vertex, Complex.mul_im, Complex.mul_re]
    nlinarith

/-- Simultaneous bounds on the seven explicit segments in rotated coordinates. -/
theorem legs {n : ℕ} {R r : ℝ} (hR : 1 ≤ R) (hr : 0 < r) (hr' : r ≤ 1)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ R)
    (sep : ∀ i j, i ≠ j → 4*r ≤ |(z i).re - (z j).re|)
    (i : Fin n) (k : Fin 7) :
    ‖vertex R r (z i) k.succ - vertex R r (z i) k.castSucc‖ ≤ 4 * (R+2) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖leg R r (z i) k t‖ ≤ 2 * (R+2) ∧
      ∀ j, r ≤ ‖leg R r (z i) k t - z j‖ := by
  have hv (a : Fin 8) : ‖vertex R r (z i) a‖ ≤ 2 * (R + 2) := by
    obtain ⟨hre, him⟩ := vertex_bounds hR hr hr' (hz i) a
    exact coordinate_norm_bound hre him
  constructor
  · exact (norm_sub_le _ _).trans (by linarith [hv k.succ, hv k.castSucc])
  intro t ht
  refine ⟨interpolate_norm (hv k.castSucc) (hv k.succ) ht, ?_⟩
  intro j
  by_cases hk : k = 0
  · subst k
    have him := abs_im_le_norm (leg R r (z i) 0 t - z j)
    have hj := (abs_le.mp ((abs_im_le_norm (z j)).trans (hz j))).1
    refine le_trans ?_ ((neg_le_abs _).trans him)
    simp [leg, vertex, Complex.mul_im, Complex.mul_re]
    nlinarith
  · by_cases hij : i = j
    · subst j
      exact leg_self hr' (hz i) k ht
    · have hreal := leg_re_bound (R := R) hr ht (z i) k hk
      have hsep := sep i j hij
      have htriangle := abs_sub_le (z i).re (leg R r (z i) k t).re (z j).re
      rw [abs_sub_comm (z i).re (leg R r (z i) k t).re] at htriangle
      have hnorm := abs_re_le_norm (leg R r (z i) k t - z j)
      rw [Complex.sub_re] at hnorm
      linarith

end SectionConjecture.LogBound.PlaneAnchor.Comb
