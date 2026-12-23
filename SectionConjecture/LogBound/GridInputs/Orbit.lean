import SectionConjecture.LogBound.GridInputs.Costs

/-!
# Uniform orbit rates for normalized comparisons

[A, §§G.1–2, G.7–8] and [S] on the bottom row.
Each speed exponent and disk allowance is fixed before the
arena and the sites. The cost of a parallel move uses only
the two input pairs.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec

local instance : Vec.Meter := Vec.Meter.holds
local instance : Vec.Diamonds := Vec.Diamonds.holds
local instance : Vec.Speed := Vec.Speed.holds
local instance : Vec.MoreSpeed := Vec.MoreSpeed.holds
local instance : Vec.Flat := Vec.Flat.holds

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
  {P : PairGauge} {t : Therm} {x y : Grid.Site A t}

omit [A.Spry] in
/-- Estimate for a finite set of registers. The parameter b
simultaneously bounds the dilation speeds and is at least one. -/
theorem family {b C : ℝ} (hb : 1 ≤ b) (hw : 100 * t.width ≤ b)
    {I : Type} [Fintype I] [DecidableEq I] {f : I → Grid.Site A t}
    (hx : ∀ i, Grid.Ready (f i)) (hn : 0 ≤ C) (hs : ∀ i j, ShearBound (f i) (f j) C) :
    OrbitBound (StateSpace.cfamily f) ((Nat.card I : ℝ) ^ 2 * b * (C + 1)) := by
  have h : b ≤ b * (C + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
  have g : C ≤ b * (C + 1) := (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_left (by linarith) hb)
  rw [Nat.card_eq_fintype_card, mul_assoc]
  exact Vec.Speed.atA.family_of f (hn.trans g) (fun i => (hx i).maxwell)
    (fun i => (Vec.Speed.atA.local_dial (hx i).maxwell (hx i).localized).mono (hw.trans h))
    (fun i j _ => Vec.MoreSpeed.atA.shear_mono (hs i j) g)

/-- The cost of the identity edge in the chosen gauge. -/
theorem diagonal (hP : Vec.Matches P) {b : ℝ} (hx : Grid.Ready x)
    (hd : DilationSpeedBound x b) : P.X x x ≤ fee b := by
  rw [PairGauge.X, (Vec.Diamonds.atA hP).diagonal hx.maxwell
    (Vec.Speed.atA.bound_ne_top hd)]
  have hd' := pow_le_pow_left₀ ENNReal.toReal_nonneg (Vec.Speed.atA.speed_le hd) 2
  unfold fee
  linarith [sq_nonneg b]

omit [A.Spry] in
/-- Both shear directions cost at most a factor of four on a
normalized comparison. -/
theorem moves {z : Grid.Site A t} {C : ℝ} (hx : Grid.Ready x) (hy : Grid.Ready y)
    (hz : Grid.Ready z) (high : Bool) (b : ℝ) :
    (ShearBound x z C → ShearBound y z C →
      ShearBound (Grid.output high x y) z (fee b * C)) ∧
    (ShearBound z x C → ShearBound z y C →
      ShearBound z (Grid.output high x y) (fee b * C)) := by
  have left := Vec.Speed.atA.shear_out hx.maxwell hy.maxwell hz.maxwell true
  have right := Vec.Speed.atA.shear_in hx.maxwell hy.maxwell hz.maxwell true
  have small (h : 0 ≤ C) : 2 * C ≤ fee b * C :=
    mul_le_mul_of_nonneg_right (by linarith [fee_min b]) h
  have big (h : 0 ≤ C) : 2 * (C + C) ≤ fee b * C := by
    linarith [mul_le_mul_of_nonneg_right (fee_min b) h]
  simp only [Vec.loss, Vec.down, Vec.up, ite_true] at left right
  cases high <;> simp only [Grid.output, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨fun h g => Vec.MoreSpeed.atA.shear_mono (left.sum h g) (big h.1),
      fun h _ => Vec.MoreSpeed.atA.shear_mono (right.left h) (small h.1)⟩
  · exact ⟨fun h _ => Vec.MoreSpeed.atA.shear_mono (left.left h) (small h.1),
      fun h g => Vec.MoreSpeed.atA.shear_mono (right.sum h g) (big h.1)⟩

omit [Digit] in
/-- The exact quantitative interface for the comparator construction
in [A, Theorem G.9], for every width cap and digit. -/
theorem rates : Vec.OrbitRateBound := by
  intro digit w
  let b := max 1 (100 * w)
  have hb : 1 ≤ b := le_max_left _ _
  choose C hC hflat using fun R : {R : ℝ // 0 < R} => Vec.Flat.graphs R.val R.property
  let disk (R : ℝ) := if hR : 0 < R then C ⟨R, hR⟩ * fee b else 0
  let r : Grid.GridRateBounds :=
    ⟨fun n => (n : ℝ)^2 * b, fee b, by linarith [fee_min b], disk⟩
  refine ⟨r, ?_⟩
  intro A _ _ _ P t hP hw
  have ht : 100 * t.width ≤ b :=
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 100)).trans (le_max_right ..)
  have dil {x : Grid.Site A t} (h : Grid.Ready x) : DilationSpeedBound x b :=
    (Vec.Speed.atA.local_dial h.maxwell h.localized).mono ht
  have pairEdge {x y : Grid.Site A t} (hx : Grid.Ready x) (hy : Grid.Ready y)
      (h : Grid.PairLip x y) : Vec.Edge x y := ⟨hx.maxwell, hy.maxwell, h⟩
  refine {
    shear := fun {_} [_] [_] {_} _ {_} h {_ _} he =>
      Vec.MoreSpeed.atA.pair_shear (Vec.Speed.atA.family_pair h he)
    orbit := fun {_} [_] [_] {_} hx {_} hn h => family hb ht hx hn h
    shear_self := fun hx => Vec.MoreSpeed.atA.shear_mono
      (Vec.MoreSpeed.atA.shear_self hx.maxwell (dil hx)) (twice b)
    X_self := fun hx => diagonal hP hx (dil hx)
    out_left := fun {_ _ _} hx hy hz {_} h g high => (moves hx hy hz high b).1 h g
    out_right := fun {_ _ _} hx hy hz {_} h g high => (moves hx hy hz high b).2 h g
    nonneg := fun hx hy h => (Vec.Meter.atA hP).nonneg (edge_arc (pairEdge hx hy h))
    parallel := fun hx hy hu hv h g high =>
      parallel hP (pairEdge hx hu h) (pairEdge hy hv g) high
    row := fun hx hy h => low hP (pairEdge hx hy h) (dil hy)
    diamond := ?_
  }
  intro x y hx hy h R hR
  simp only [r, disk, dite_eq_left hR]
  exact four hP (pairEdge hx hy h) (dil hx) (dil hy) (hC ⟨R, hR⟩).le
    (hflat ⟨R, hR⟩ hP)

omit [Digit] in
/-- Products of selected grid nodes and the signed boundary
maps satisfy the pinned selection laws. -/
theorem selection : Grid.Selection :=
  @Grid.Selection.of_prerequisites FullBandLaws.holds Vec.MoreSpeed.holds Vec.Meter.holds rates

end
end SectionConjecture.LogBound.GridInputs
