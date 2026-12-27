import SectionConjecture.LogBound.SeedEstimates.MarkedBlocks
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DiskProducts

/-!
# Error of replacing the Hodge flag on the issued diagram

Proof-ComplexWindow, first section. Compare the two flags in
the same binary marking. Only the contributing seed factors
can introduce an error. Restriction, relabelling and projection
to the chosen subquotient do not amplify this error.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Transport HodgeBounds Schanuel.Circuit
open scoped Grid Alphabet

local instance : FullBandLaws := FullBandLaws.holds

variable {a : Arena} [a.FlagInterpolation] [a.Fold] {t : Therm}

/-- The zero endpoint is exact, regardless of the marking. -/
theorem cap_recenter {I : Type} [Fintype I] [DecidableEq I] (x : Smooth I)
    (w : ℤ → ComplexState a t Unit) (r : Region) :
    Arena.Caps 0 t.width (recenter x w r) := by
  have h := StateSpace.caps_restrict (r.all (I × Bool)) (x.roll w)
  have z := (h.run (renameP r x.moveZ⁻¹)).shift (-t.l)
  rw [add_neg_cancel, ← sub_eq_add_neg] at z
  exact z

/-- Measure the change before restricting the flag. Only equality
of the underlying integral marking is used. -/
theorem dist_recenter {I : Type} [Fintype I] [DecidableEq I] {x y : Smooth I}
    (w : ℤ → ComplexState a t Unit) (r : Region) (hm : x.m = y.m) :
    dist (recenter x w r) (recenter y w r) ≤ dist (x.roll w) (y.roll w) := by
  have e : x.moveZ = y.moveZ := by unfold Smooth.moveZ; rw [hm]
  rw [recenter, recenter, Arena.dist_shift_shift, Smooth.rawSong, Smooth.rawSong, e]
  erw [dist_run]
  exact AmbientSpace.dist_restrict _ (StateSpace.lives _) (StateSpace.lives _)

variable {B : Type} {ι : B → Type} {R : B → ℕ → Type}
    {Y : Type} [AddCommGroup Y] {T δ : ℝ}

omit [a.FlagInterpolation] [a.Fold] in
/-- A pointwise estimate on the seed feeds controls the graded
reading, with the square root of the number of source factors. -/
theorem dist_sample (m : SampleProduct ι R Y)
    {x y : BlockStates ι R a} (hd : 0 ≤ δ)
    (h : ∀ b r g, dist (x b r g) (y b r g) ≤ δ) :
    dist (m.sample T x) (m.sample T y) ≤ √(Nat.card m.src.J : ℝ) * δ := by
  unfold SampleProduct.sample DigitWindows.Pattern.eval
  refine (Arena.dist_gradeQ ..).trans ((Arena.dist_gradeK ..).trans ?_)
  apply dist_packPi_le hd
  intro j
  cases m.src.feed j with
  | anchor hot => simpa [Feed.emit] using hd
  | seed b r g e =>
    rw [Feed.emit, Feed.emit, dist_run]
    exact h b r g

variable [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (w : ℤ → ComplexState a t Unit)

variable (ι R) in
/-- Hodge flags on the allowed sectors and grades. -/
abbrev Flags := ∀ b (r : Region), R b r.len → Smooth (ι b)

/-- The marked states on these flags. -/
abbrev states (x : Flags ι R) : BlockStates ι R a :=
  fun b r g => recenter (x b r g) w r

/-- The actual projection of the states still fits in the cap. -/
theorem cap_sample (m : SampleProduct ι R Y) (x : Flags ι R) :
    Arena.Caps 0 t.width (m.sample t.width (states w x)) := by
  have h := m.src.caps_emit (song := states w x) t.width_nonneg
    (fun b r g => cap_recenter (x b r g) w r)
  exact (h.gradeK m.pat.good_left).gradeQ m.pat.good_right

/-- Compare two choices of flags before any restriction is made. -/
theorem sample_flags (m : SampleProduct ι R Y) {x y : Flags ι R} (hd : 0 ≤ δ)
    (mark : ∀ b r g, (x b r g).m = (y b r g).m)
    (h : ∀ b r g, dist ((x b r g).roll w) ((y b r g).roll w) ≤ δ) :
    dist (m.sample T (states w x)) (m.sample T (states w y)) ≤
      √(Nat.card m.src.J : ℝ) * δ :=
  dist_sample m hd fun b r g => (dist_recenter w r (mark b r g)).trans (h b r g)

end
end SectionConjecture.LogBound.SeedEstimates.HodgeState
