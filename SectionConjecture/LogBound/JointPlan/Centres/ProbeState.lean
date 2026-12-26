import SectionConjecture.LogBound.JointPlan.Centres.Transfer
import SectionConjecture.LogBound.Active.Size
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TemperedBases

/-!
# The ordinary state of a two-flag measurement

`Proof-ProbeGrids` §5, items 1–3 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, and the
two-flag operation of §14, `trperiod.tex` 1173–1232: from the cells of one ordinary sheet, two
ordinary flags and real markers, an ordinary state whose transfer represents the measurement
(`Active.measure`) of every internal case with these flags and markers, on every grid system for
whose nodes the transferred cells are sound.

The construction is the same for every finite list of columns, so it serves the full list and the
scalar sublist. In item 1 any diagonal with the levels of the markers will do, since the
measurement does not depend on the gauge up to subpower ratios. We take the entries `k ^ (-m_j)`
themselves instead of nearest powers of two, so there is no rounding error to estimate.

* `ProbeState.gauge`, `ProbeState.powers`, `ProbeState.powers_close`: item 1, the diagonal and its
  comparison with the gauge of a marked case;
* `ProbeState.degree`, `ProbeState.basis`, `ProbeState.sound_row`: item 2, orthonormal bases of the
  flags, which act on the stacks of nodes `(d_j, -P)`;
* `ProbeState.probe`, `ProbeState.rep_probe`: item 3, the two-flag operation and its band.
-/

namespace SectionConjecture.LogBound.JointPlan.ProbeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open Nonstandard Grid Availability PadCalculus
open FlagInterpolation (Fits Shows Tape InScale)
open Matrix

/-- `Proof-ProbeGrids` §5, item 2: a bounded filtration has an adapted basis that is orthonormal
(openai/math `FlagInterpolation/TemperedBases.lean`, `Fits.unitary`), so the entries of its matrix
and of the inverse are at most one. -/
theorem exists_frame {K : FI} (F : Tape ℂ K.α) : ∃ (d : K.α → ℤ) (Q : Matrix K.α K.α ℂ),
    ∀ n, Fits n F → Shows F d Q ∧ (∀ i j, ‖Q i j‖ ≤ 1) ∧ ∀ i j, ‖Q⁻¹ i j‖ ≤ 1 := by
  by_cases h : ∃ n, Fits n F
  · obtain ⟨n, hn⟩ := h
    obtain ⟨d, Q, hs, hi, hb⟩ := hn.unitary
    refine ⟨d, Q, fun _ _ => ⟨hs, hb, fun i j => ?_⟩⟩
    rw [hi, conjTranspose_apply, norm_star]
    exact hb j i
  · exact ⟨0, 1, fun n hn => absurd ⟨n, hn⟩ h⟩

/-- The degrees of the chosen orthonormal basis of a filtration. -/
def degree {K : FI} (F : Tape ℂ K.α) : K.α → ℤ := (exists_frame F).choose

/-- The matrix of the chosen orthonormal basis of a filtration. -/
def basis {K : FI} (F : Tape ℂ K.α) : Matrix K.α K.α ℂ := (exists_frame F).choose_spec.choose

/-- The chosen basis is adapted to a bounded filtration, with entries at most one. -/
theorem frame_spec {K : FI} {F : Tape ℂ K.α} {n : ℕ} (h : Fits n F) :
    Shows F (degree F) (basis F) ∧ (∀ i j, ‖basis F i j‖ ≤ 1) ∧ ∀ i j, ‖(basis F)⁻¹ i j‖ ≤ 1 :=
  (exists_frame F).choose_spec.choose_spec n h

/-- `Proof-ProbeGrids` §5, items 2–3: the row of a filtration, the chosen basis acting on the stack
of the cells `(d_j, -P)`. -/
def row {A : Arena} (W : LocalScale A) (P : ℕ) {K : FI} (F : Tape ℂ K.α) :
    ComplexState A ScaleCap K.α :=
  (StateSpace.cfamily fun j => W (degree F j, -(P : ℤ))).wire (basis F)

/-- `Proof-ProbeGrids` §5, item 3: the stack of the bottom cells `(-P, -P)`. -/
def bottom {A : Arena} (W : LocalScale A) (P : ℕ) (K : FI) : ComplexState A ScaleCap K.α :=
  StateSpace.cfamily fun _ => W (-(P : ℤ), -(P : ℤ))

/-- `Proof-ProbeGrids` §5, item 2: the transferred row is sound for the row of the transferred
filtration (openai/math `Availability/Measurement/Orientation.lean` 87, `row_eq`), if the cells are
sound for the nodes on the square of radius `P`. The transferred degrees are standard since they
are at most `P`. -/
theorem sound_row (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I]
    [DecidableEq I] [Fintype I] {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (e : OrientationData k β a c)
    (W : Sheet a) (F : iFlt ℂ I), ☆(Fits P F) →
    (∀ j, Grid.In P j → e.Sound (I := Unit) (cellAt W j) (e.node j)) →
    e.Sound (I := I) ✧(row W P F) (e.row P (asFlt ℂ I F)) := by
  eventually M =>
  intro _ _ I _ _ _ k β a c e W F hF hW
  obtain ⟨d, hd⟩ : ∃ d : iVec ℤ I, d = ✧(degree F) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : iMat ℂ I I, g = ✧(basis F) := ⟨_, rfl⟩
  have hs : ☆(Shows F d g) := by
    transfer [hF, hd, hg]
    subst hd hg
    exact (frame_spec hF).1
  have hd' (j : I) : ∃ z : ℤ, asVec ℤ I d j = z := by
    refine standard_int_of_abs_le (n := P) ?_
    unfold asVec
    rw [‡(Centres.star_natCast_int P)]
    transfer [hF, hs]
    exact abs_le.mpr (hs.fits_iff.mp hF _)
  choose δ hδ using hd'
  have hs' := ((‡(asFlt_shows ℂ) I F δ d g (funext fun j => (hδ j).symm)).2 hs).1
  have hF' := ‡(Centres.fits_asFlt P) I F hF
  have hb (i j : I) : cnorm (asMat ℂ I I g i j) ≤ 1 := by
    unfold asMat
    rw [of_apply]
    transfer [hF, hg]
    subst hg
    exact (frame_spec hF).2.1 _ _
  have hb' (i j : I) : cnorm ((asMat ℂ I I g)⁻¹ i j) ≤ 1 := by
    rw [‡(asMat_inv ℂ) I g]
    unfold asMat
    rw [of_apply]
    transfer [hF, hg]
    subst hg
    exact (frame_spec hF).2.2 _ _
  let g' : GL I (★ ℂ) := hs'.unit.unit
  have hsub {x : ★ ℂ} (hx : cnorm x ≤ 1) : Holds (Subpower k) x := by
    rw [Holds, abv_cnorm]
    exact (Limited.of_abs_le Limited.one (by
      rwa [abs_of_nonneg (ComplexAPI.cnorm_nonneg _)])).subpower e.huge_k
  have hB : Both (Subpower k) g' := ⟨fun i j => hsub (hb i j), fun i j => hsub (by
    rw [GeneralLinearGroup.coe_inv]
    exact hb' i j)⟩
  rw [e.row_eq P (good_of_fits hF') (g := g') hs' hB]
  obtain ⟨x, hx⟩ : ∃ x : Files a rig (ixOf I), x = ✧(fun j => W (d j, -(P : ℤ))) := ⟨_, rfl⟩
  have hxs (j : I) : e.Sound (I := Unit) (x (toIx I j)) (e.node (δ j, -(P : ℤ))) := by
    have : x (toIx I j) = cellAt W (δ j, -(P : ℤ)) := by
      unfold cellAt cell
      dsimp only
      rw [← hδ j, ‡(Centres.star_intCast (-(P : ℤ)))]
      unfold asVec
      transfer [hx]
      subst hx
      rfl
    rw [this]
    have := hs'.fits_iff.mp hF' j
    exact hW _ ⟨this, by simp, by simp⟩
  have h := (sound_stack x _ hxs).play g g'.det_ne_zero
  have hp : (✧(row W P F) : Roll a rig (ixOf I)) = x.stack.play g := by
    unfold row
    transfer [hx, hd, hg]
    subst hx hd hg
    rfl
  rw [hp]
  exact h

/-- `Proof-ProbeGrids` §5, item 1: the diagonal matrix with entries `k ^ w_j`. -/
def gauge {K : FI} (k : ℝ) (w : K.α → ℝ) : Matrix K.α K.α ℂ :=
  diagonal fun j => ((k ^ w j : ℝ) : ℂ)

/-- `Proof-ProbeGrids` §5, items 1–3: with `D` the diagonal `k ^ (-w_j)`, `z = exp (-k ^ β)`, `A`
the stack of bottom cells and `R_F`, `R_G` the rows of `D⁻¹ F` and `D⁻¹ G`, the state
`D (B ∨ B̄)` with `B = (A ∨ z R_F) ∨ (R_G ∧ z⁻¹ A)`, with normalized high and low for joins and
meets. -/
def probe {A : Arena} (W : LocalScale A) (P : ℕ) (k β : ℝ) {K : FI} (F G : Tape ℂ K.α)
    (w : K.α → ℝ) : ComplexState A ScaleCap K.α :=
  let z : ℂ := (Real.exp (-(k ^ β)) : ℝ)
  let B := ((bottom W P K).normalizedHigh
      ((row W P (FlagInterpolation.push (gauge k w) F)).wire (z • 1))).normalizedHigh
    ((row W P (FlagInterpolation.push (gauge k w) G)).normalizedLow
      ((bottom W P K).wire (z⁻¹ • 1)))
  (B.normalizedHigh B.conj).wire (gauge k fun j => -w j)

/-- The transferred diagonal is the diagonal of the internal powers. -/
theorem asMat_gauge : ∀ᵂ M, ∀ [Arith M] (I : Type) [FrameIx I] [DecidableEq I]
    (k : ★ ℝ) (w : iVec ℝ I), asMat ℂ I I ✧(gauge k w) =
      (diagonal fun j => k ^ asVec ℝ I w j).map cxMap := by
  eventually M =>
  intro _ I _ _ k w
  obtain ⟨v, hv⟩ : ∃ v : iVec ℂ I, v = ✧(fun j => ((k ^ w j : ℝ) : ℂ)) := ⟨_, rfl⟩
  have h : (✧(gauge k w) : iMat ℂ I I) = ✧(diagonal v) := by
    unfold gauge
    transfer [hv]
    rw [hv]
  rw [h, ← ‡(asMat_diagonal ℂ) I v, diagonal_map (map_zero _)]
  congr 1
  funext j
  rw [← coeRC]
  unfold asVec
  transfer [hv]
  subst hv
  rfl

/-- The transferred stack of bottom cells is sound for the stack of bottom nodes. -/
theorem sound_bottom (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I]
    [Finite I] {k : ★ ℝ} {a : ★ Arena} {c : ℕ} (e : GridSystem k a c)
    (W : Sheet a), (∀ j, Grid.In P j → e.Sound (I := Unit) (cellAt W j) (e.node j)) →
    e.Sound (I := I) ✧(bottom W P ⬡(ixOf I)) (padSections I (e.lo P)) := by
  eventually M =>
  intro _ _ I _ _ k a c e W hW
  obtain ⟨x, hx⟩ : ∃ x : Files a rig (ixOf I), x = ✧(fun _ => W (-(P : ℤ), -(P : ℤ))) := ⟨_, rfl⟩
  have hxs (j : I) : e.Sound (I := Unit) (x (toIx I j)) (e.lo P) := by
    have : x (toIx I j) = cellAt W (-(P : ℤ), -(P : ℤ)) := by
      unfold cellAt cell
      dsimp only
      rw [‡(Centres.star_intCast (-(P : ℤ)))]
      transfer [hx]
      subst hx
      rfl
    rw [this]
    exact hW _ ⟨by simp, by simp⟩
  have h := sound_stack x _ hxs
  have hp : (✧(bottom W P ⬡(ixOf I)) : Roll a rig (ixOf I)) = x.stack := by
    unfold bottom
    transfer [hx]
    subst hx
    rfl
  rw [hp]
  exact h

section Internal

variable [M : World] [Arith M] {I : Type} [DecidableEq I] [Fintype I] {k : ★ ℝ}

/-- The gauge `k ^ (-w)` with its exact inverse. -/
def powers (hk : 0 < k) (w : I → ★ ℝ) : GL I (★ ℝ) where
  val := diagonal fun j => k ^ (-w j)
  inv := diagonal fun j => k ^ w j
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    rw [RealAPI.rpow_neg hk.le, inv_mul_cancel₀ (RealAPI.rpow_pos_of_pos hk _).ne']
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    rw [RealAPI.rpow_neg hk.le, mul_inv_cancel₀ (RealAPI.rpow_pos_of_pos hk _).ne']

/-- The gauge of markers bounded by `P` has the cost `P`. -/
theorem powers_cost (hk : Huge k) {w : I → ★ ℝ} {P : ℕ} (hw : ∀ j, |w j| ≤ P) :
    Both (Cost k P) (powers hk.pos w) := by
  have : Giant k := ⟨hk⟩
  constructor
  · refine MaxEntry.diagonal fun j => ?_
    refine (lg_cost hk (RealAPI.rpow_pos_of_pos hk.pos _).ne' _).2 ?_
    rw [lg_rpow_self hk]
    simpa using trim_mono (abs_le'.1 (hw j)).2
  · refine MaxEntry.diagonal fun j => ?_
    refine (lg_cost hk (RealAPI.rpow_pos_of_pos hk.pos _).ne' _).2 ?_
    rw [lg_rpow_self hk]
    simpa using trim_mono (abs_le'.1 (hw j)).1

/-- `Proof-ProbeGrids` §5, item 1: the gauge `k ^ (-w)` differs from the gauge of a case with the
markers `st w` by ratios of level zero, which are `Subpower` (`level_lg`, `lg_subpower`). -/
theorem powers_close [BandRules M] (hk : Huge k) {w : I → ★ ℝ} {v : I → ℝ} {X : Case I}
    (hX : Active.Markers k X v) (hw : ∀ j, Limited (w j)) (hv : ∀ j, v j = st (w j)) :
    GaugeClose (Subpower k) X.D (powers hk.pos w) := by
  have : Giant k := ⟨hk⟩
  obtain ⟨n, hn, hl⟩ := hX
  have hD : X.D = Active.dyadic n := Units.ext hn
  have hp (j : I) (x : ★ ℝ) : k ^ x ≠ 0 := (RealAPI.rpow_pos_of_pos hk.pos _).ne'
  have hlg (j : I) : lg k (twoRaised (n j)).val = -trim (w j) := by
    rw [← level_lg, hl, trim_of_limited (hw j), hv, map_neg]
  rw [hD]
  constructor
  · change MaxEntry _ ((diagonal fun j => (twoRaised (n j))⁻¹.val) *
      diagonal fun j => k ^ (-w j))
    rw [diagonal_mul_diagonal]
    refine MaxEntry.diagonal fun j => (lg_subpower hk ?_).2 ?_
    · exact mul_ne_zero (Units.ne_zero _) (hp j _)
    · rw [lg_mul (Units.ne_zero _) (hp j _), Units.val_inv_eq_inv_val, lg_inv, hlg,
        lg_rpow_self hk, map_neg]
      simp
  · rw [_root_.mul_inv_rev, inv_inv]
    change MaxEntry _ ((diagonal fun j => k ^ w j) * diagonal fun j => (twoRaised (n j)).val)
    rw [diagonal_mul_diagonal]
    refine MaxEntry.diagonal fun j => (lg_subpower hk ?_).2 ?_
    · exact mul_ne_zero (hp j _) (Units.ne_zero _)
    · rw [lg_mul (hp j _) (Units.ne_zero _), hlg, lg_rpow_self hk]
      simp

end Internal

/-- The transferred `probe` at internal arguments. -/
def probeAt [M : World] {I : Type} [FrameIx I] {a : ★ Arena} (W : Sheet a) (P : ℕ) (k β : ★ ℝ)
    (F G : iFlt ℂ I) (w : iVec ℝ I) : Roll a rig (ixOf I) :=
  ✧(probe W P k β F G w)

/-- `Proof-ProbeGrids` §5, items 1–3: on a grid system for whose nodes the cells of `W` are sound
up to radius `P`, the band of the transferred `probe` represents the measurement of every case with
the transferred flags, in the range `P`, and the transferred markers. The case may be replaced by
the one with the gauge `k ^ (-w)` (`weigh_regauge`), whose measurement is given by the range `P`
(`weigh_eq`), and `PadCalculus.Sound` passes through each operation. -/
theorem rep_probe (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I]
    [DecidableEq I] [Fintype I] {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
    (h : m.Generic β) (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I) {v : I → ℝ} {X : Case I}
    {Q : ℕ} (J : Band),
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
    X.F = asFlt ℂ I F → X.G = asFlt ℂ I G → Active.Markers k X v →
    (∀ j, v j = st (asVec ℝ I w j)) → X.Costs k Q →
    m.toRegisterModel.Rep ((probeAt W P k β F G w).band J)
      ((Active.measure m h).run J X) := by
  eventually M =>
  intro _ _ I _ _ _ k β a c m h W F G w v X Q J hW hF hG hw hXF hXG hX hv hc
  have hk := m.huge_k
  have hk0 : 0 < k := hk.pos
  let e : OrientationData k β a c := ⟨m, h⟩
  let D := powers hk0 (asVec ℝ I w)
  have hY : (X.regauge D).Costs k P := by
    refine ⟨?_, ?_, powers_cost hk hw⟩
    · exact hXF ▸ ‡(Centres.fits_asFlt P) I F hF
    · exact hXG ▸ ‡(Centres.fits_asFlt P) I G hG
  have hrun : (Active.measure m h).run J X = band J (e.weigh X) := rfl
  rw [hrun, e.weigh_regauge hc (powers_close hk hX
    (fun j => Limited.of_abs_le (Limited.natCast P) (hw j)) hv), e.weigh_eq hY]
  obtain ⟨g, hg⟩ : ∃ g : iMat ℂ I I, g = ✧(gauge k w) := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : iVec ℝ I, w' = ✧(fun j => -w j) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : iMat ℂ I I, g' = ✧(gauge k w') := ⟨_, rfl⟩
  have hgi : asMat ℂ I I g = (X.regauge D).rack⁻¹.val := by
    rw [hg, ‡asMat_gauge I k w, Case.rack, ← map_inv]
    rfl
  have hgv : asMat ℂ I I g' = (X.regauge D).rack.val := by
    rw [hg', ‡asMat_gauge I k w']
    have : asVec ℝ I w' = fun j => -asVec ℝ I w j := by
      funext j
      unfold asVec
      transfer [hw']
      subst hw'
      rfl
    rw [this]
    rfl
  obtain ⟨F', hF'⟩ : ∃ F' : iFlt ℂ I, F' = ✧(FlagInterpolation.push g F) := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : iFlt ℂ I, G' = ✧(FlagInterpolation.push g G) := ⟨_, rfl⟩
  have hu : ☆(IsUnit g) := by
    refine (‡(asMat_isUnit ℂ) I g).1 ?_
    rw [hgi]
    exact Units.isUnit _
  have fF : ☆(Fits P F') := by
    transfer [hF, hF', hu]
    subst hF'
    exact hF.push hu
  have fG : ☆(Fits P G') := by
    transfer [hG, hG', hu]
    subst hG'
    exact hG.push hu
  have bF : (X.regauge D).bare (X.regauge D).F = asFlt ℂ I F' := by
    rw [Case.bare, ← hgi, hF']
    refine ((congrArg _ hXF).trans (‡(asFlt_push ℂ) I I g F)).trans ?_
    congr 1
    transfer
    rfl
  have bG : (X.regauge D).bare (X.regauge D).G = asFlt ℂ I G' := by
    rw [Case.bare, ← hgi, hG']
    refine ((congrArg _ hXG).trans (‡(asFlt_push ℂ) I I g G)).trans ?_
    congr 1
    transfer
    rfl
  have sA := ‡(sound_bottom P) I m W hW
  have sF := ‡(sound_row P) I e W F' fF hW
  have sG := ‡(sound_row P) I e W G' fG hW
  have hz := pulse_ne k β
  have sB := (sA.high (sF.scale hz)).high (sG.low (sA.scale (inv_ne_zero hz)))
  have s := (sB.high sB.conj).play g' (by
    rw [hgv]
    exact (X.regauge D).rack.det_ne_zero)
  have hs := s.band J
  rw [hgv] at hs
  rw [act_apply, OrientationData.base, bF, bG]
  have hp : probeAt W P k β F G w = Roll.play g'
      ((((✧(bottom W P ⬡(ixOf I)) : Roll a rig (ixOf I)).high
        ((✧(row W P F') : Roll a rig (ixOf I)).scale (pulse k β))).high
        ((✧(row W P G') : Roll a rig (ixOf I)).low
          ((✧(bottom W P ⬡(ixOf I)) : Roll a rig (ixOf I)).scale (pulse k β)⁻¹))).high
      (((✧(bottom W P ⬡(ixOf I)) : Roll a rig (ixOf I)).high
        ((✧(row W P F') : Roll a rig (ixOf I)).scale (pulse k β))).high
        ((✧(row W P G') : Roll a rig (ixOf I)).low
          ((✧(bottom W P ⬡(ixOf I)) : Roll a rig (ixOf I)).scale (pulse k β)⁻¹))).conj) := by
    unfold probeAt probe pulse
    transfer [hF', hG', hg, hg', hw']
    subst hF' hG' hg' hw' hg
    rfl
  rw [hp]
  exact hs

end
end SectionConjecture.LogBound.JointPlan.ProbeState
