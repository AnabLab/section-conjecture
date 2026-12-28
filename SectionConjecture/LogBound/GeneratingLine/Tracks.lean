import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-!
Based paths for the generating line in #2721 and #3672. The crossing of a real
diameter carries the desired loop, with a pause at each end. The other portions
of the path stay a fixed distance from every centre.
-/

set_option autoImplicit false

noncomputable section
open scoped unitInterval

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

/-- The real centres of the disjoint disks carrying the prescribed loops. -/
def centre (j : ℕ) : ℝ := 4 + 6 * (j : ℝ)

private def zone (j : ℕ) : Set (ℂ × I) :=
  {p | 1 ≤ ‖p.1‖ ∧ (∀ k : ℕ, k ≠ j → 2 ≤ ‖p.1 - (centre k : ℂ)‖) ∧
    ((2 ≤ ‖p.1 - (centre j : ℂ)‖ ∧ (p.2 = 0 ∨ p.2 = 1)) ∨
      ∃ s : ℝ, s ∈ Set.Icc (-2 : ℝ) 2 ∧ p.1 = (centre j : ℂ) + s ∧
        ((s ≤ -1/2 ∧ p.2 = 0) ∨ (1/2 ≤ s ∧ p.2 = 1) ∨ ((p.2 : ℝ) = s + 1/2)))}

private lemma diameter_re (j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-2 : ℝ) 2) :
    1 ≤ centre j + s := by
  unfold centre
  linarith [Nat.cast_nonneg (α := ℝ) j, hs.1]

private lemma diameter_gap {j k : ℕ} (hk : k ≠ j) {s : ℝ}
    (hs : s ∈ Set.Icc (-2 : ℝ) 2) :
    2 ≤ |centre j + s - centre k| := by
  unfold centre
  rcases lt_or_gt_of_ne hk with h | h
  · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact le_trans (by linarith [hs.1]) (le_abs_self _)
  · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    exact le_trans (by linarith [hs.2]) (neg_le_abs _)

private lemma diameter (j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-2 : ℝ) 2)
    {u : I} (hu : (s ≤ -1/2 ∧ u = 0) ∨ (1/2 ≤ s ∧ u = 1) ∨ ((u : ℝ) = s + 1/2)) :
    (((centre j + s : ℝ) : ℂ), u) ∈ zone j := by
  refine ⟨?_, ?_, .inr ⟨s, hs, Complex.ofReal_add _ _, hu⟩⟩
  · exact le_trans (by simpa using diameter_re j hs) (Complex.re_le_norm _)
  · intro k hk
    apply le_trans _ (Complex.abs_re_le_norm _)
    simpa using diameter_gap hk hs

private lemma off (j : ℕ) {u : I} (hu : u = 0 ∨ u = 1) {z : ℂ}
    (hz : 1 ≤ z.re) (h : 2 ≤ z.im ∨ ∀ k, 2 ≤ |z.re - centre k|) :
    (z, u) ∈ zone j := by
  have hd (k : ℕ) : 2 ≤ ‖z - (centre k : ℂ)‖ := by
    rcases h with h | h
    · exact le_trans (by simpa using h) (Complex.im_le_norm _)
    · exact le_trans (by simpa using h k) (Complex.abs_re_le_norm _)
  exact ⟨hz.trans (Complex.re_le_norm _), fun k _ => hd k, .inl ⟨hd j, hu⟩⟩

private lemma interval {j : ℕ} {x y : ℝ} (h : x ≤ y) (f : ℝ → ℂ × I)
    (hf : Continuous f) (hmem : ∀ z ∈ Set.Icc x y, f z ∈ zone j) :
    JoinedIn (zone j) (f x) (f y) := by
  have hc := (convex_Icc (𝕜 := ℝ) x y).isPathConnected (Set.nonempty_Icc.mpr h)
  refine ((hc.joinedIn x (Set.left_mem_Icc.mpr h) y (Set.right_mem_Icc.mpr h)).map
    hf.continuousOn).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hmem z hz

private lemma vertical (j : ℕ) {u : I} (hu : u = 0 ∨ u = 1)
    (x : ℝ) (hx : 1 ≤ x) (hd : ∀ k, 2 ≤ |x - centre k|) :
    JoinedIn (zone j) ((x : ℂ), u) ((x : ℂ) + 2 * Complex.I, u) := by
  have hv := interval (j := j) (show (0 : ℝ) ≤ 2 by norm_num)
    (fun t => ((x : ℂ) + t * Complex.I, u)) (by fun_prop)
    (fun t _ => off j hu (by simpa using hx) (.inr (by simpa using hd)))
  simpa using hv

private lemma connector (j : ℕ) {u : I} (hu : u = 0 ∨ u = 1)
    {s : ℝ} (hs : |s| = 2) :
    JoinedIn (zone j) (1, u) (((centre j + s : ℝ) : ℂ), u) := by
  have hi : s ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp hs.le
  have hx := diameter_re j hi
  have h₁ : JoinedIn (zone j) (1, u) (1 + 2 * Complex.I, u) := by
    have hn (k : ℕ) : 2 ≤ |1 - centre k| := by
      unfold centre
      exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) (neg_le_abs _)
    simpa using vertical j hu 1 le_rfl hn
  have h₂ : JoinedIn (zone j) (1 + 2 * Complex.I, u)
      (((centre j + s : ℝ) : ℂ) + 2 * Complex.I, u) := by
    have hor := interval (j := j) hx (fun t => ((t : ℂ) + 2 * Complex.I, u))
      (by fun_prop) (fun t ht => off j hu (by simpa using ht.1) (.inl (by simp)))
    simpa using hor
  refine (h₁.trans h₂).trans (vertical j hu _ hx ?_).symm
  intro k
  by_cases hk : k = j
  · subst k
    simpa using hs.ge
  · exact diameter_gap hk hi

private lemma cross (j : ℕ) :
    JoinedIn (zone j) (((centre j + -2 : ℝ) : ℂ), 0) (((centre j + 2 : ℝ) : ℂ), 1) := by
  have left := interval (j := j) (show (-2 : ℝ) ≤ -1/2 by norm_num)
    (fun s => (((centre j + s : ℝ) : ℂ), (0 : I))) (by fun_prop)
    (fun _ h => diameter j ⟨h.1, by linarith [h.2]⟩ (.inl ⟨h.2, rfl⟩))
  have right := interval (j := j) (show (1/2 : ℝ) ≤ 2 by norm_num)
    (fun s => (((centre j + s : ℝ) : ℂ), (1 : I))) (by fun_prop)
    (fun _ h => diameter j ⟨by linarith [h.1], h.2⟩ (.inr (.inl ⟨h.1, rfl⟩)))
  refine left.trans (JoinedIn.trans ?_ right)
  refine ⟨⟨⟨fun t : I => (((centre j + ((t : ℝ) - 1/2) : ℝ) : ℂ), t), by fun_prop⟩,
    by norm_num, by norm_num⟩, ?_⟩
  intro t
  refine diameter j (s := (t : ℝ) - 1/2) (u := t) ?_ (.inr (.inr (by linarith)))
  exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- Travel to the selected diameter and back at height two. Only the middle
unit of this diameter advances the parameter of the prescribed loop. -/
theorem track (j : ℕ) :
    ∃ (w : Path (1 : ℂ) 1) (u : C(I,I)), u 0 = 0 ∧ u 1 = 1 ∧
      ∀ t, 1 ≤ ‖w t‖ ∧ (∀ k : ℕ, k ≠ j → 2 ≤ ‖w t - (centre k : ℂ)‖) ∧
        ((2 ≤ ‖w t - (centre j : ℂ)‖ ∧ (u t = 0 ∨ u t = 1)) ∨
          ∃ s : ℝ, s ∈ Set.Icc (-2 : ℝ) 2 ∧ w t = (centre j : ℂ) + s ∧
            ((s ≤ -1/2 ∧ u t = 0) ∨ (1/2 ≤ s ∧ u t = 1) ∨ ((u t : ℝ) = s + 1/2))) := by
  have p := connector j (u := 0) (.inl rfl) (s := -2) (by norm_num)
  have q := connector j (u := 1) (.inr rfl) (s := 2) (by norm_num)
  obtain ⟨g, hg⟩ := (p.trans (cross j)).trans q.symm
  refine ⟨g.map continuous_fst, ⟨fun t => (g t).2, g.continuous.snd⟩, ?_, ?_, hg⟩
  · exact congrArg Prod.snd g.source
  · exact congrArg Prod.snd g.target

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
