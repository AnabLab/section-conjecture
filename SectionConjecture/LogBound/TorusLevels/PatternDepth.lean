import SectionConjecture.LogBound.TorusLevels.StageDepth

/-!
# Choosing the residue pattern on the grid

The pattern from the circle comparison may depend on the stage. Descend
it with the disk before taking the marking. Both the sector and the
sample can depend on the marking. An additional ordinary condition on
the pattern and the field survives without changing either witness.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels.PhysicalPrograms

noncomputable section

open Filter OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid Wire Wire.Register
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open Active Active.Stage Construction JointPlan.DiskCentre

variable {A : ℕ → Arena} {D : ℕ → DigitWindows.PairedData}
  {F : ℕ → Type 1} {M : ℕ → Type}
  (u : ℕ → ℕ) (c : ℕ) (α : ℝ)
  (S b : ℕ → ℝ) (sector : ∀ i, M i → Set ℝ)
  (smp : ∀ i, F i → M i → ℂ → ℝ → A i (D i).X) (P : ∀ i, A i (D i).X)
  (extra : ∀ i, F i → (ℂ → A i (D i).X) → Prop)

/-- The pattern type may include its own auxiliary alphabets, as in
`DigitWindows.Pattern`. One pattern and one field serve all markings. -/
def StagePatternSpec [W : World] (i : ★ ℕ) : Prop :=
  ∃ f : ★ (F i), ∃ y : Wire.Field ☆(A i) ☆(D i),
    (∀ ν : ★ (M i), IsSpec (a := ☆(A i)) (A := ☆(D i))
      ☆(ScaleCap.width) ☆((u i : ℝ)) ☆(S i) ☆(((c + 3 : ℕ) : ℝ)) ☆(α / 16)
      ☆(smp i f ν) y ☆(sector i ν)) ∧
    rd (y 0) ☆(P i) ≤ ☆(b i) ∧ ☆(extra i f y)

private theorem test_pattern_spec {C : ℝ} (hd : ((c + 3 : ℕ) : ℝ) ≤ C) :
    ∀ᵂ W, ∀ i : ★ ℕ, StagePatternSpec (D := D) u c α S b sector smp P extra i →
      test {j | ∃ f : F j, ∃ y : ℂ → A j (D j).X,
        (∀ ν, SpecAt ScaleCap.width (u j) (S j) C (α / 16) (smp j f ν) y (sector j ν)) ∧
        dist (y 0) (P j) ≤ b j ∧ extra j f y} i := by
  eventually W =>
  intro i ⟨f, y, hs, hb, hx⟩
  unfold test
  unfold IsSpec at hs
  transfer [hs, hb, hx]
  exact ⟨f, y, fun ν => (hs ν).weaken
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) le_rfl (Set.Subset.refl _), hb, hx⟩

variable {u c α}

/-- Use the lift and the equality of filters returned by `GridDepth`.
The same strip works for every resulting pattern at the chosen size. -/
theorem eventually_pattern_geometry {v : ℕ → ℕ} {U : Filter (Active.Stage u v c)}
    {L : Filter ℕ} (hU : Tendsto Active.Stage.world U World.good) (hi : indices hU = L)
    {w : Regime} {N : ℕ} {J : ℝ}
    (hs : Lengths.span ((N : ℝ) * N) (1 / 2) J (α / 4) ≤ w.L)
    (hd : ((c + 3 : ℕ) : ℝ) ≤ w.C)
    (hg : ∀ᶠ q in U, StagePatternSpec (W := q.world) (D := D) u c α S b sector smp P extra q.i) :
    ∀ᶠ i in L,
      Lengths.span ((N : ℝ) * N) ScaleCap.width J (α / 4) ≤ w.L ∧
      ∃ f : F i, ∃ y : ℂ → A i (D i).X,
        (∀ ν, SpecAt ScaleCap.width (u i) (S i) w.C (α / 16) (smp i f ν) y (sector i ν)) ∧
        dist (y 0) (P i) ≤ b i ∧ extra i f y := by
  have hspan : Lengths.span ((N : ℝ) * N) ScaleCap.width J (α / 4) ≤ w.L := by
    rwa [rig_width]
  rw [← hi]
  refine Eventually.and (Eventually.of_forall fun _ => hspan) ?_
  exact (Active.Stage.mem hU).mpr <|
    ((hU.eventually (test_pattern_spec (D := D) u c α S b sector smp P extra hd)).and hg).mono
      fun q hq => hq.1 q.i hq.2

end
end SectionConjecture.LogBound.TorusLevels.PhysicalPrograms
