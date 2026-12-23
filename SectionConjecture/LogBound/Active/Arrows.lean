import SectionConjecture.LogBound.Active.Markers

/-!
# Morphisms with the prescribed markers

Section 14, after (14.6). A subpower matrix lowering weights has
subpower size in the two moving frames. This is independent of the
binary rounding chosen for either marker.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid PadCalculus ValuedLattice Availability
open FlagInterpolation hiding ht Maps

namespace SectionConjecture.LogBound.Active

noncomputable section

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
variable {ι : Type} [DecidableEq ι] [Fintype ι] [FrameIx ι]
variable {κ : Type} [DecidableEq κ] [Fintype κ] [FrameIx κ]
variable {J : Band} {X : Case ι} {Y : Case κ} {P : ℕ}
variable {w : ι → ℝ} {v : κ → ℝ}

/-- A nonzero coefficient can only go from an exponent to a weakly
smaller one. This is the weight condition on a map of columns. -/
def Lowers (w : ι → ℝ) (v : κ → ℝ) (f : Matrix κ ι (★ ℝ)) : Prop :=
  ∀ j i, f j i ≠ 0 → v j ≤ w i

omit [FrameIx ι] [FrameIx κ] in
theorem comparison (hk : Huge k) (hx : Markers k X w) (hy : Markers k Y v)
    {f : Matrix κ ι (★ ℝ)} (hf : MaxEntry (Subpower k) f) (hl : Lowers w v f) :
    ComparisonGauge (Subpower k) X.D Y.D f := by
  have : Giant k := ⟨hk⟩
  obtain ⟨n, hn, ln⟩ := hx
  obtain ⟨q, hq, lq⟩ := hy
  have eq : Y.D = dyadic q := Units.ext hq
  unfold ComparisonGauge
  rw [hn, eq]
  intro j i
  change Holds _ (((Matrix.diagonal fun j => (twoRaised (q j))⁻¹.val) * f *
    Matrix.diagonal (fun i => (twoRaised (n i)).val)) j i)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : f j i = 0
  · rw [h, mul_zero, zero_mul]
    exact Holds.zero
  have x := (twoRaised (n i)).ne_zero
  have y := (twoRaised (q j))⁻¹.ne_zero
  apply (lg_subpower hk (mul_ne_zero (mul_ne_zero y h) x)).mpr
  rw [lg_mul (mul_ne_zero y h) x, lg_mul y h, Units.val_inv_eq_inv_val, lg_inv,
    ← level_lg, ← level_lg, ln, lq]
  have h₁ := (lg_subpower hk h).mp (hf j i)
  have h₂ : realEmbed (-w i) ≤ realEmbed (-v j) := realEmbed.monotone' (neg_le_neg (hl j i h))
  linarith only [h₁, h₂]

/-- The arrow on the object assigned by the same two-flag measurement
as in `marked_size`. In particular no size threshold on the band is used. -/
theorem arrow (h : m.Generic β) (hj : Valid k J)
    (hx : Markers k X w) (hy : Markers k Y v) (gx : X.Good k) (gy : Y.Good k)
    {f : Matrix κ ι (★ ℤ)} (hf : MaxEntry (Subpower k) (f.map zReal))
    (hl : Lowers w v (f.map zReal))
    (hF : FlagInterpolation.Maps X.F Y.F ((f.map zReal).map cxMap))
    (hG : FlagInterpolation.Maps X.G Y.G ((f.map zReal).map cxMap)) :
    Arr (J.zMap f) ((measure m h).run J X) ((measure m h).run J Y) :=
  (measure m h).arr hj gx gy ⟨hF, hG, comparison m.huge_k hx hy hf hl⟩

end

end SectionConjecture.LogBound.Active
