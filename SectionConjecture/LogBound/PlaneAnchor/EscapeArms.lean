import SectionConjecture.LogBound.PlaneAnchor.CollarBranch
import SectionConjecture.LogBound.PlaneAnchor.FermatEscape

/-!
# Two paths leaving the node on opposite branches

On the singular member of the pencil, the two local branches through the
node also connect through a common smooth point. This gives the exterior
part of a loop crossing the collar of the vanishing circle.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open scoped unitInterval
open Filter Topology

/-- The broken segment from 1 through 0 to b. -/
private def broken (b : ℂ) (t : I) : ℂ :=
  ↑(max (1 - 2 * t.val) 0) + ↑(max (2 * t.val - 1) 0) * b

private theorem broken_continuous (b : ℂ) : Continuous (broken b) := by
  unfold broken
  fun_prop

private theorem broken_start (b : ℂ) : broken b 0 = 1 := by
  norm_num [broken]

private theorem broken_end (b : ℂ) : broken b 1 = b := by
  norm_num [broken]

private theorem broken_positive {d : ℕ} {b : ℂ}
    (h : ∀ r : ℝ, 0 ≤ r → r < 1 →
      0 < (P d 1 (r : ℂ)).re ∧ 0 < (P d 1 ((r : ℂ) * b)).re)
    (t : I) (ht : 0 < t) (ht' : t < 1) : 0 < (P d 1 (broken b t)).re := by
  change 0 < t.val at ht
  change t.val < 1 at ht'
  unfold broken
  rcases le_total (2 * t.val) 1 with h₁ | h₁
  · rw [max_eq_left (by linarith), max_eq_right (by linarith),
      Complex.ofReal_zero, zero_mul, add_zero]
    exact (h _ (by linarith) (by linarith)).1
  · rw [max_eq_right (by linarith), max_eq_left (by linarith),
      Complex.ofReal_zero, zero_add]
    exact (h _ (by linarith) (by linarith)).2

variable {d : ℕ} {a : ℂ}

/-- The two arcs are on the singular member of the pencil, meet at the
other end, and have interchanged coordinates at the node. -/
structure EscapeArms (d : ℕ) (a : ℂ) (u : OpenPartialHomeomorph ℂ ℂ) where
  plus : C(I, ℂ × ℂ)
  minus : C(I, ℂ × ℂ)
  initial : plus 0 = (a, a) ∧ minus 0 = (a, a)
  ends : plus 1 = minus 1
  away : ∀ t : I, 0 < t → plus t ≠ (a, a) ∧ minus t ≠ (a, a)
  fibre : ∀ t : I, deform d a (plus t).1 + deform d a (plus t).2 = 0 ∧
    deform d a (minus t).1 + deform d a (minus t).2 = 0
  near : ∀ᶠ t in 𝓝 (0 : I),
    (plus t).1 ∈ u.source ∧ (minus t).1 ∈ u.source ∧ (plus t).2 ∈ u.source ∧
    (minus t).2 = (plus t).2 ∧ u (minus t).1 = -u (plus t).1

/-- The second simple root of the deformed polynomial gives a path between
the local branches which avoids the singular point after leaving it. -/
theorem escape_arms (hd : 3 ≤ d) (ha : a ^ d = -1)
    (u : OpenPartialHomeomorph ℂ ℂ) (hu : a ∈ u.source) (h₀ : u a = 0)
    (hs : ∀ x ∈ u.source, (u x) ^ 2 = deform d a x) :
    Nonempty (EscapeArms d a u) := by
  obtain ⟨b, hb, hb₀, h⟩ := escape_endpoint hd
  let Y := broken b
  let z := fun t : I => P d 1 (Y t)
  let D := {w : ℂ | 0 < w.re ∨ w = 0}
  have hY : Continuous Y := broken_continuous b
  have hz : Continuous z := (continuous_P d).comp (continuous_const.prodMk hY)
  have ha₀ : a ≠ 0 := fun e => by
    rw [e, zero_pow (by omega : d ≠ 0)] at ha
    norm_num at ha
  have ho : P d 1 1 = 0 := by simp [P]
  have z₀ : z 0 = 0 := by simp only [z, Y, broken_start, ho]
  have z₁ : z 1 = 0 := by simp only [z, Y, broken_end, hb₀]
  have zD (t : I) : z t ∈ D := by
    rcases eq_or_lt_of_le (bot_le (a := t)) with e | ht
    · exact Or.inr (e ▸ z₀)
    rcases eq_or_lt_of_le (le_top (a := t)) with e | ht'
    · exact Or.inr (e.symm ▸ z₁)
    exact Or.inl (broken_positive h t ht ht')
  let y := fun t => a * Y t
  have hy : Continuous y := continuous_const.mul hY
  have hy₀ : y 0 = a := by simp [y, Y, broken_start]
  have hy' (t : I) (ht : 0 < t) : y t ≠ a := by
    intro e
    have e' : Y t = 1 := mul_left_cancel₀ ha₀ (e.trans (mul_one a).symm)
    rcases eq_or_lt_of_le (show t ≤ 1 from t.2.2) with rfl | ht'
    · rw [show Y 1 = b from broken_end b] at e'
      norm_num [e'] at hb
    · have pos : 0 < (P d 1 (Y t)).re := broken_positive h t ht ht'
      simp [e', ho] at pos
  obtain ⟨X, hX, XA, XE, Xu⟩ := collar_branch hd ha u hu h₀ hs 1 (by simp)
  obtain ⟨Z, hZ, ZA, ZE, Zu⟩ := collar_branch hd ha u hu h₀ hs (-1) (by norm_num)
  have hval (t : I) : deform d a (y t) = -z t := by
    have hmul := SignedLift.deform_mul (by omega : d ≠ 0) a 1 (Y t)
    rw [mul_one, ha, neg_one_mul] at hmul
    simpa only [y, z, P, Complex.ofReal_one, deform] using hmul
  refine ⟨⟨⟨fun t => (X (z t), y t), (hX.comp_continuous hz zD).prodMk hy⟩,
      ⟨fun t => (Z (z t), y t), (hZ.comp_continuous hz zD).prodMk hy⟩,
      ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [z₀, XA, ZA, hy₀]
  · simp [z₁, XA, ZA]
  · exact fun t ht => ⟨fun e => hy' t ht (congrArg Prod.snd e),
      fun e => hy' t ht (congrArg Prod.snd e)⟩
  · intro t
    exact ⟨by dsimp; rw [XE _ (zD t), hval, add_neg_cancel],
      by dsimp; rw [ZE _ (zD t), hval, add_neg_cancel]⟩
  · have hz' : Tendsto z (𝓝 0) (𝓝[D] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨z₀ ▸ hz.continuousAt, Eventually.of_forall zD⟩
    have hy' : Tendsto y (𝓝 0) (𝓝 a) := hy₀ ▸ hy.continuousAt
    filter_upwards [hz'.eventually Xu, hz'.eventually Zu,
      hy'.eventually (u.open_source.eventually_mem hu)] with t xt zt yt
    refine ⟨xt.1, zt.1, yt, rfl, ?_⟩
    change u (Z (z t)) = -u (X (z t))
    rw [xt.2, zt.2, neg_one_mul, one_mul]

end SectionConjecture.LogBound.PlaneAnchor.Fermat
