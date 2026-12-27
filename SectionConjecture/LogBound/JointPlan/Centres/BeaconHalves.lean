import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids

/-!
# The two halves of the positive beacon

`Proof-ProbeGrids` §3 ("The positive marked cell", blueprint, #2349), for the one Hodge grid of
§23.8, `trsync.tex` 112–116, and the common representatives of `trwindow.tex` 118–133. Let `b_i`
be the positive beacons of the engines of a thermal input, and `L_i`, `R_i` their upper and lower
halves rebased to the cap (`Clip.leftFin`, `Clip.rightFin`).

* `GridInputs.obj_le_of_D_le`: two live families whose defects are bounded by a family of
  macroscopic value zero, up to a constant, are in order;
* `GridInputs.Input.beaconHigh`, `GridInputs.Input.beaconLow`: the families `L` and `R`;
* `GridInputs.Input.clip_one_mem_Icc`: for certified paths `x_i` at depths tending to infinity,
  the clipped endpoints `clip x_i(1)` lie between the objects of `L` and `R`, by the endpoint
  inequalities `Clip.sandwich` and the bound `Ellipse.high` on the shifted defect;
* `GridInputs.Input.clip_beacon_mem_Icc`: so do the clipped beacons `clip b_i`, by the
  self-defect at zero and monotonicity in the shift;
* `GridInputs.Input.length_beaconHigh_eq_length_beaconLow`: if the beacons represent the unit
  positive object of an actual activation, then `L` and `R` have equal length: rebasing preserves
  length, the halves represent the half-interval activations, and the edges of these add the width
  `1/2` to the length of the marker, which is zero.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid
open Filter Topology
open LimitStates

private local instance : Arena.Facts := Arena.Facts.holds
private local instance : StateLaws := StateLaws.holds
private local instance : FullBandLaws := FullBandLaws.holds

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule}

/-- Two live families on a batch are in order if their pointwise defects are eventually at most
`g_i + c`, for a family `g` of macroscopic value zero and a constant `c`: the defect of the two
objects is then at most zero (`Batch.eval_le_of_add_bound`, `FullBand.le_iff`). -/
theorem obj_le_of_D_le {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm} {I : Type}
    [Finite I] {y z : BandFamily B t I} (hy : y.Live) (hz : z.Live) {g : α → ℝ}
    (hg : B.eval g = 0) (c : ℝ) (h : ∀ᶠ i in B.U, ((y i).D (z i)).toReal ≤ g i + c) :
    y.obj ≤ z.obj := by
  refine FullBand.le_iff.2 (le_antisymm ?_ (FullBand.D_nonneg _ _))
  rw [← hy.shows.D hz.shows, ← hg]
  exact B.eval_le_of_add_bound c h

/-- On the batch of a thermal sequence, `log k_i / (n_i + 1)` has macroscopic value zero when
the depths `n_i` tend to infinity: its weighted value is `1 / (n_i + 1)`. -/
theorem eval_log_div_depth (Z : ThermalSequence ℕ) {n : ℕ → ℕ} (hn : Tendsto n Z.U atTop) :
    Z.B.eval (fun i => Real.log (Z.K.height i) / (n i + 1)) = 0 := by
  rw [Scale.eval_eq_zero_iff]
  have hup : Tendsto (fun i => ((n i : ℝ) + 1)⁻¹) Z.U (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds).inv_tendsto_atTop
  refine hup.congr fun i => ?_
  rw [← mul_div_assoc, Z.trace.weight_log, one_div]

/-- The upper halves `L_i` of the positive beacons `b_i = Theta.activation e_i` of the engines,
rebased to the cap (`Clip.leftFin`, so `L_i` is `Clip.stripe e_i true`), as one family on the
batch of the thermal input. -/
def Input.beaconHigh (Q : Input sch) : ComplexBandFamily Q.Z.B cap Unit :=
  fun i => Clip.leftFin (Tuning.beacon (Q.engine i) true)

/-- The lower halves `R_i` of the positive beacons `b_i = Theta.activation e_i` of the engines,
rebased to the cap (`Clip.rightFin`), as one family on the batch of the thermal input. -/
def Input.beaconLow (Q : Input sch) : ComplexBandFamily Q.Z.B cap Unit :=
  fun i => Clip.rightFin (Tuning.beacon (Q.engine i) true)

/-- The upper halves of the positive beacons are localized and Maxwell (`Clip.leftOK`). -/
theorem Input.beaconHigh_good (Q : Input sch) : Q.beaconHigh.Good :=
  ⟨.of_forall fun i => (Clip.leftOK _ (Clip.beaconOK (Q.engine i) true)).1,
    .of_forall fun i => (Clip.leftOK _ (Clip.beaconOK (Q.engine i) true)).2⟩

/-- The lower halves of the positive beacons are localized and Maxwell (`Clip.rightOK`). -/
theorem Input.beaconLow_good (Q : Input sch) : Q.beaconLow.Good :=
  ⟨.of_forall fun i => (Clip.rightOK _ (Clip.beaconOK (Q.engine i) true)).1,
    .of_forall fun i => (Clip.rightOK _ (Clip.beaconOK (Q.engine i) true)).2⟩

/-- `Proof-ProbeGrids` §3 ("The positive marked cell"), for the one Hodge grid of §23.8,
`trsync.tex` 112–116, and the common representatives of `trwindow.tex` 118–133: for certified
paths `x_i` at depths `n_i` tending to infinity, the clipped endpoints `clip x_i(1)` lie between
the objects of the upper and lower halves `L_i`, `R_i` of the positive beacons. By the endpoint
inequalities `Clip.sandwich`, `D(L_i, clip x_i(1))` and `D(clip x_i(1), R_i)` are at most the
shifted defects between `b_i` and `x_i(1)` plus a constant, and these are at most
`16 log k_i / (n_i + 1)` by `Ellipse.high`, which is `o(log k_i)`. -/
theorem Input.clip_one_mem_Icc (Q : Input sch) {n : ℕ → ℕ} (hn : Tendsto n Q.Z.U atTop)
    {x : ∀ i, Tuning.Path (Q.engine i)}
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) :
    BandFamily.obj (B := Q.Z.B) (t := cap) (fun i => Rig.clip (x i 1)) ∈
      Set.Icc Q.beaconHigh.obj Q.beaconLow.obj := by
  obtain ⟨c, hc⟩ := Clip.sandwich
  have hb (i : ℕ) := Clip.beaconOK (Q.engine i) true
  have ok (i : ℕ) (h : Tuning.Ellipse (Q.engine i) (n i) (x i)) : Clip.OK (x i 1) :=
    Tuning.ready_good (h.ready 1)
  have good (i : ℕ) (h : Tuning.Ellipse (Q.engine i) (n i) (x i)) :
      (Rig.clip (x i 1)).Localized ∧ (Rig.clip (x i 1)).Maxwell := by
    rw [← Tuning.tile_mid (x i) (show (1 : ℤ) + 0 = 1 by norm_num)]
    exact h.good 1 0
  have hy : BandFamily.Live (B := Q.Z.B) (t := cap) (fun i => Rig.clip (x i 1)) :=
    BandFamily.Good.live ⟨hx.mono fun i h => (good i h).1, hx.mono fun i h => (good i h).2⟩
  have hg : Q.Z.B.eval (fun i => 16 * (Tuning.rho (Q.engine i) / (n i + 1))) = 0 := by
    rw [Scale.eval_const_mul, show (Q.Z.B.eval fun i => Tuning.rho (Q.engine i) / (n i + 1)) = 0
      from eval_log_div_depth Q.Z hn, mul_zero]
  refine Set.mem_Icc.2 ⟨obj_le_of_D_le Q.beaconHigh_good.live hy hg c ?_,
    obj_le_of_D_le hy Q.beaconLow_good.live hg c ?_⟩
  · filter_upwards [hx] with i h
    have o := h.high
    rw [Tuning.off] at o
    refine (hc (Q.engine i) _ _ (hb i) (ok i h)).2.1.trans ?_
    linarith [ENNReal.toReal_nonneg (a := (x i 1).Ds (1 / 4) (Tuning.beacon (Q.engine i) true))]
  · filter_upwards [hx] with i h
    have o := h.high
    rw [Tuning.off] at o
    refine (hc (Q.engine i) _ _ (hb i) (ok i h)).2.2.trans ?_
    linarith [ENNReal.toReal_nonneg (a := (Tuning.beacon (Q.engine i) true).Ds (1 / 4) (x i 1))]

/-- `Proof-ProbeGrids` §3 ("The positive marked cell"), for the one Hodge grid of §23.8,
`trsync.tex` 112–116, and the common representatives of `trwindow.tex` 118–133: the clipped
positive beacons `clip b_i` lie between the objects of the upper and lower halves `L_i`, `R_i` of
the positive beacons. By the endpoint inequalities `Clip.sandwich`, `D(L_i, clip b_i)` and
`D(clip b_i, R_i)` are at most the shifted self-defect of `b_i` plus a constant; by monotonicity
in the shift (`StateSpace.Ds_anti`) this is at most the self-defect at zero, which has
macroscopic value zero. -/
theorem Input.clip_beacon_mem_Icc (Q : Input sch) :
    BandFamily.obj (B := Q.Z.B) (t := cap)
        (fun i => Rig.clip (Tuning.beacon (Q.engine i) true)) ∈
      Set.Icc Q.beaconHigh.obj Q.beaconLow.obj := by
  obtain ⟨c, hc⟩ := Clip.sandwich
  have ok (i : ℕ) := Clip.beaconOK (Q.engine i) true
  have hb : BandFamily.Good (B := Q.Z.B) (t := Therm.unit)
      (fun i => Tuning.beacon (Q.engine i) true) :=
    ⟨.of_forall fun i => (ok i).1, .of_forall fun i => (ok i).2⟩
  have hy := ((hb.shows.sliceHigh Rig.lower).sliceLow Rig.higher).live
  have self : Q.Z.B.eval (fun i => ((Tuning.beacon (Q.engine i) true).D
      (Tuning.beacon (Q.engine i) true)).toReal) = 0 := hb.live.self
  have anti (i : ℕ) : ((Tuning.beacon (Q.engine i) true).Ds (1 / 4)
      (Tuning.beacon (Q.engine i) true)).toReal ≤
      ((Tuning.beacon (Q.engine i) true).D (Tuning.beacon (Q.engine i) true)).toReal :=
    ENNReal.toReal_mono (StateSpace.Ds_lt_top le_rfl (ok i).1 (ok i).1).ne
      (StateSpace.Ds_anti le_rfl (by norm_num) _ _)
  refine Set.mem_Icc.2
    ⟨obj_le_of_D_le Q.beaconHigh_good.live hy self c (.of_forall fun i => ?_),
      obj_le_of_D_le hy Q.beaconLow_good.live self c (.of_forall fun i => ?_)⟩
  · exact (hc (Q.engine i) _ _ (ok i) (ok i)).2.1.trans (by linarith [anti i])
  · exact (hc (Q.engine i) _ _ (ok i) (ok i)).2.2.trans (by linarith [anti i])

/-- `Proof-ProbeGrids` §3 ("The positive marked cell"), for the one Hodge grid of §23.8,
`trsync.tex` 112–116, and the common representatives of `trwindow.tex` 118–133: if the positive
beacons represent the unit positive object `a.P [0, 1]` of an actual activation `a`, then their
upper and lower halves, rebased to the cap, have equal length. Rebasing preserves length
(`StateSpace.length_rebase`); by the slicing rules of the activation (`Clipping.plus`) the two
halves represent the activations on the half intervals, whose edges (`SeedGrid.plus_edge`) add
the width `1/2` to the length of the marker, which is zero (`SeedGrid.marker`). -/
theorem Input.length_beaconHigh_eq_length_beaconLow (Q : Input sch) {a : Activation Q.Z.B}
    (ha : Q.Z.Actual a) (hb : BandFamily.Shows (B := Q.Z.B) (t := Therm.unit)
      (fun i => Tuning.beacon (Q.engine i) true) (a.P Therm.unit)) :
    Q.beaconHigh.obj.length = Q.beaconLow.obj.length := by
  have sl := Clipping.plus (SeedGrid.projection Q.Z ha)
  have edge (t : Therm) (ht : 0 < t.width) : (a.P t).length = algebraMap ℝ _ t.width := by
    have e := (SeedGrid.plus_edge (SeedGrid.projection Q.Z ha) ht).length
    rw [(SeedGrid.marker Q.Z.B t).2.length] at e
    simpa using e
  have rebase {t : Therm} (X : FullBand Q.Z.B t (Unit × Bool)) (h : cap.width = t.width) :
      (X.rebase cap).length = X.length := by
    rw [← (X.shows.rebase h).length, ← X.shows.length]
    exact Q.Z.B.eval_congr (.of_forall fun i => StateSpace.length_rebase h.symm _)
  have wt : 0 < (Therm.unit.top Clip.half).width := by rw [← Clip.wh, rig_width]; norm_num
  have wb : 0 < (Therm.unit.bottom Clip.half).width := by rw [← Clip.wl, rig_width]; norm_num
  have hh : Q.beaconHigh.Shows ((a.P (Therm.unit.top Clip.half)).rebase cap) := by
    have h := (hb.sliceHigh Clip.half).rebase (t' := cap) Clip.wh
    rwa [sl.high _ _ wt] at h
  have hl : Q.beaconLow.Shows ((a.P (Therm.unit.bottom Clip.half)).rebase cap) := by
    have h := (hb.sliceLow Clip.half).rebase (t' := cap) Clip.wl
    rwa [sl.low _ _ wb] at h
  rw [hh.eq, hl.eq, rebase _ Clip.wh, rebase _ Clip.wl, edge _ wt, edge _ wb, ← Clip.wh,
    ← Clip.wl]

end GridInputs

end
end SectionConjecture.LogBound
