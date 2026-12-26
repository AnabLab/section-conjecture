import SectionConjecture.LogBound.JointPlan.Centres.BeaconHalves
import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids

/-!
# The certified waves and a marked layer

`Proof-ProbeGrids` §3 ("Equality on the required square", blueprint, #2349), for the one Hodge
grid of §23.8, `trsync.tex` 112–116, and the common representatives of `trwindow.tex` 118–133.

* `GridInputs.Input.waves`, `GridInputs.Input.beacon`: the certified waves at a site and the
  positive beacons of the engines, as families on the batch of the thermal input;
* `GridInputs.Input.beacon_optimum`, `GridInputs.Input.beacon_edge`: the beacons have the physical
  optimum and lie on a saturated edge over the complex marker;
* `GridInputs.Input.beacon_obj`: the beacons represent the unit positive object of every actual
  activation (`Proof-ProbeRate` §2);
* `GridInputs.Input.obj_clip_one`: the clipped endpoints `x_i(1)` of certified paths and the
  clipped beacons represent the same object;
* `GridInputs.Input.waves_one_zero`: hence the waves at `(1, 0)` represent the positive object of
  every actual activation on the cap;
* `GridInputs.Input.sweepable_waves`: consecutive waves on the antidiagonal meet the sweep
  hypotheses;
* `GridInputs.Layer.node_antidiagonal`, `GridInputs.Layer.node_square`: the nodes of a marked
  layer of radius `N` are the objects of the waves, on the antidiagonal and then on the square
  `[1 - N, N]²`;
* `GridInputs.tendsto_D_div_log`: two good families with the same object have both directional
  defects `o(log k_i)`.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid
open Filter Topology
open LimitStates SweepEstimates

private local instance : Arena.Facts := Arena.Facts.holds
private local instance : StateLaws := StateLaws.holds
private local instance : FullBandLaws := FullBandLaws.holds
private local instance : Compass := Compass.holds
private local instance : Vec.Meter := Vec.Meter.holds
private local instance (Z : ThermalSequence ℕ) (i : ℕ) : (Z.B.arena i).Spry :=
  inferInstanceAs (Z.fuel i).A.Spry

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule}

/-- The certified waves `W_i(j)` at one site `j`, as one family on the batch of the thermal
input. -/
def Input.waves (Q : Input sch) (x : ∀ i, Tuning.Path (Q.engine i)) (j : ℤ × ℤ) :
    ComplexBandFamily Q.Z.B cap Unit :=
  fun i => Tuning.wave (x i) j

/-- The positive beacons `b_i = Theta.activation e_i` of the engines on the unit interval, as one
family on the batch of the thermal input. -/
def Input.beacon (Q : Input sch) : ComplexBandFamily Q.Z.B Therm.unit Unit :=
  fun i => Tuning.beacon (Q.engine i) true

/-- The positive beacons are localized and Maxwell. -/
theorem Input.beacon_good (Q : Input sch) : Q.beacon.Good := by
  obtain ⟨b, hb⟩ := Tuning.beacon_close
  exact ⟨.of_forall fun _ => (hb _ true).localized,
    .of_forall fun _ => Tuning.beacon_maxwell _ true⟩

/-- `Proof-ProbeRate` §2, steps 1–2 (blueprint, #2349): the positive beacons have the physical
optimum at the heights `k_i` for the physical meter and the positive complex query. The
quietness in the intensity estimates `Theta.intensity` gives the radial test (`Season.pull`,
`Season.quiet`), and their distance bound `√(log k_i) + O(1)` to the step gives the optimum
(`optimum_rho`, with the physical complex round). -/
theorem Input.beacon_optimum (Q : Input sch) :
    CuspComparison.Optimum Q.Z.U Q.Z.K.height Q.Z.optic Therm.unit CuspComparison.plusQ
      (fun i n => (Q.beacon i).rho n) := by
  obtain ⟨D, b, h⟩ := Theta.intensity
  have hm := (SeedGrid.measurements Q.Z).season
  apply CuspComparison.optimum_rho (hm.duoRound Complex.I)
  · refine (hm.pull CuspComparison.outer).quiet fun d => ⟨b d, ?_⟩
    rw [CuspComparison.full, eventually_curry_iff]
    exact .of_forall fun i => ((h (Q.engine i)).2.2 d).mono fun _ hn => hn.1
  · refine ⟨D, .of_forall fun i => ?_⟩
    rw [Therm.width_unit, one_mul]
    exact (h (Q.engine i)).2.1

/-- `Proof-ProbeRate` §2, step 3 (blueprint, #2349, [A, §F.8]): the object of the positive
beacons lies on a saturated edge over the complex marker of the unit interval. The chord argument
`SeedGrid.edge` over the step marker `SeedGrid.marker` takes the high tail at zero
(`Theta.activation_close`), the step distance of the physical optimum (`SeedGrid.step_distance`)
and the length bound `log k_i + O(1)` of `Theta.intensity` (`SeedGrid.length_le`). -/
theorem Input.beacon_edge (Q : Input sch) :
    Activation.Edge (Q.Z.B.MC Therm.unit) Q.beacon.obj := by
  obtain ⟨D, _, h⟩ := Theta.intensity
  obtain ⟨c, hc⟩ := Theta.activation_close
  have hy := (SeedGrid.marker Q.Z.B Therm.unit).2
  have hb := Q.beacon_good
  refine SeedGrid.edge hy (by simp) ⟨Q.beacon, c, hb.shows, .of_forall fun i => (hc _).2⟩
    (SeedGrid.step_distance Q.Z.trace hb.live hy Q.beacon_optimum)
    (SeedGrid.length_le Q.Z.trace hb.live (C := D) (.of_forall fun i => ?_))
  rw [Therm.width_unit, one_mul]
  exact (h (Q.engine i)).1

/-- **The positive beacon** (`Proof-ProbeRate` §2, blueprint, #2349, with the uniqueness in order
of [A, §F.8]), for the one Hodge grid of §23.8, `trsync.tex` 112–116, and the common
representatives of `trwindow.tex` 118–133: the positive beacons `b_i = Theta.activation e_i` of
the engines represent the unit positive object `a.P [0, 1]` of every actual activation `a` of the
thermal input.

Why: `b` has the physical optimum at `k_i` for the physical meter. The intensity estimates
`Theta.intensity` give the length bound `log k_i + O(1)`, the distance bound `√(log k_i) + O(1)`
to the step and physical quietness, and `Season.pull`, `Season.quiet` and `optimum_rho` give the
radial test. The step marker (`SeedGrid.marker`) and the chord argument (`SeedGrid.edge`) give a
saturated edge over the marker of the actual unit activation (`SeedGrid.plus_edge`). Comparing
with `a` by `optimum_iff` and `Round.Wins.near`, as in `SeedGrid.complex_sq`, `SeedGrid.square`
and `SeedGrid.unique` give `b.obj = a.P [0, 1]`.

Proof: from `Input.beacon_optimum`, `Input.beacon_edge`, `SeedGrid.plus`, `SeedGrid.plus_edge`,
`SeedGrid.square` and `SeedGrid.unique`. -/
theorem Input.beacon_obj (Q : Input sch) {a : Activation Q.Z.B} (ha : Q.Z.Actual a) :
    Q.beacon.obj = a.P Therm.unit := by
  have hw : 0 < Therm.unit.width := by simp
  have hm := SeedGrid.measurements Q.Z
  have r := hm.season.duoRound Complex.I
  obtain ⟨la, oa⟩ := SeedGrid.plus hm ha hw
  refine SeedGrid.unique Q.beacon_edge (SeedGrid.plus_edge (SeedGrid.projection Q.Z ha) hw)
    (SeedGrid.square Q.Z.trace Q.beacon_good.live la.live ?_)
  exact ((CuspComparison.optimum_iff r _).mp Q.beacon_optimum).near
    ((CuspComparison.optimum_iff r _).mp oa)

/-- `Proof-ProbeGrids` §3 ("The positive marked cell"): the clipped positive beacons represent
the positive object `a.P cap` of every actual activation `a`, by `Input.beacon_obj` and the
slicing rules of the activation (`Clipping.plus`). -/
theorem Input.obj_clip_beacon (Q : Input sch) {a : Activation Q.Z.B} (ha : Q.Z.Actual a) :
    BandFamily.obj (B := Q.Z.B) (t := cap) (fun i => Rig.clip (Q.beacon i)) = a.P cap := by
  have hs : Q.beacon.Shows (a.P Therm.unit) := ⟨Q.beacon_good.live, Q.beacon_obj ha⟩
  have sl := Clipping.plus (SeedGrid.projection Q.Z ha)
  have h := (hs.sliceHigh Rig.lower).sliceLow Rig.higher
  rw [sl.high _ _ (by norm_num [Therm.width, Therm.top, Therm.unit, Rig.lower]),
    sl.low _ _ (by norm_num [Therm.width, Therm.top, Therm.bottom, Therm.unit, Rig.lower,
      Rig.higher])] at h
  exact h.eq

/-- **The positive marked cell** (`Proof-ProbeGrids` §3, blueprint, #2349), for the one Hodge
grid of §23.8, `trsync.tex` 112–116, and the common representatives of `trwindow.tex` 118–133:
for certified paths `x_i` at depths `n_i` tending to infinity, the clipped endpoints
`clip x_i(1)` and the clipped positive beacons `clip b_i` represent the same object.

Why: let `L_i` and `R_i` be the upper and lower halves of `b_i`, rebased to the cap
(`Clip.leftFin`, `Clip.rightFin`). By the endpoint inequalities `Clip.sandwich` and the bound
`Ellipse.high` on the shifted defect, `D(L_i, clip x_i(1))` and `D(clip x_i(1), R_i)` are at most
`16 log k_i / (n_i + 1) + O(1)`, which is `o(log k_i)`; for `b_i` in place of `x_i(1)` they are
`O(1)`, by the self-defect at zero and monotonicity in the shift. So both clipped objects lie
between the objects of `L` and `R`. These have equal length: rebasing preserves length, and by
`Input.beacon_obj` and the slicing rules the two halves represent the half-interval activations,
whose edges add the width `1/2` to the length of the marker, which is zero. Hence
`FullBand.eq_of_length_le` identifies the four objects.

Proof: from `Input.clip_one_mem_Icc`, `Input.clip_beacon_mem_Icc`,
`Input.length_beaconHigh_eq_length_beaconLow` with `Input.beacon_obj`, and
`FullBand.eq_of_length_le`. -/
theorem Input.obj_clip_one (Q : Input sch) {n : ℕ → ℕ} (hn : Tendsto n Q.Z.U atTop)
    {x : ∀ i, Tuning.Path (Q.engine i)}
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) :
    BandFamily.obj (B := Q.Z.B) (t := cap) (fun i => Rig.clip (x i 1)) =
      BandFamily.obj (B := Q.Z.B) (t := cap) (fun i => Rig.clip (Q.beacon i)) := by
  obtain ⟨a, ha⟩ := SeedGrid.actual Q.Z
  obtain ⟨l₁, r₁⟩ := Q.clip_one_mem_Icc hn hx
  obtain ⟨l₂, r₂⟩ := Q.clip_beacon_mem_Icc
  have e := FullBand.eq_of_length_le (l₁.trans r₁)
    (Q.length_beaconHigh_eq_length_beaconLow ha ⟨Q.beacon_good.live, Q.beacon_obj ha⟩).ge
  exact (le_antisymm (r₁.trans e.ge) l₁).trans (le_antisymm (r₂.trans e.ge) l₂).symm

variable {Q : Input sch} {n : ℕ → ℕ} {x : ∀ i, Tuning.Path (Q.engine i)}

/-- `Proof-ProbeGrids` §3 ("The positive marked cell"): for certified paths at depths tending to
infinity, the waves at `(1, 0)` represent the positive object `a.P cap` of every actual
activation `a`. -/
theorem Input.waves_one_zero (hn : Tendsto n Q.Z.U atTop)
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i))
    {a : Activation Q.Z.B} (ha : Q.Z.Actual a) :
    (Q.waves x (1, 0)).obj = a.P cap := by
  have e : Q.waves x (1, 0) = fun i => Rig.clip (x i 1) :=
    funext fun i => Tuning.tile_mid (x i) (by norm_num)
  exact (congrArg BandFamily.obj e).trans ((Q.obj_clip_one hn hx).trans (Q.obj_clip_beacon ha))

/-- The certified waves at every site are good. -/
theorem Input.waves_good
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) (j : ℤ × ℤ) :
    (Q.waves x j).Good :=
  ⟨hx.mono fun _ h => (h.good j.1 j.2).1, hx.mono fun _ h => (h.good j.1 j.2).2⟩

/-- One bond localizes the clips of all ready points, for every engine: the uniform bond of
`Tuning.ready_close` and the two slice bounds of `StateSpace.slice_rate`. -/
theorem clip_close : ∃ b : Bond, ∀ (e : Engine) (y : Tuning.Pod' e), Tuning.Ready e y →
    (Rig.clip y).Close b e.k := by
  obtain ⟨a, h⟩ := Tuning.ready_close
  obtain ⟨u, f⟩ := StateSpace.slice_rate (ι := Unit × Bool) Therm.unit.width a
  obtain ⟨v, g⟩ := StateSpace.slice_rate (ι := Unit × Bool) (Therm.unit.top Rig.lower).width u
  exact ⟨v, fun e y r => (g le_rfl Rig.higher (f le_rfl Rig.lower (h e y r)).2.1).1⟩

/-- `Proof-ProbeGrids` §3 ("From the antidiagonal to the square"): for certified paths at depths
tending to infinity, the waves at consecutive sites `(p, 1 - p)` and `(p + 1, -p)` of the
antidiagonal meet the sweep hypotheses: the uniform bond and the slice bounds, the Maxwell and
orbit estimates, and the depth-zero edge cost `0 ≤ k_i H / log k_i ≤ 1 / (n_i + 1)`. -/
theorem Input.sweepable_waves (hn : Tendsto n Q.Z.U atTop)
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) (p : ℤ) :
    Sweepable Vec.gauge Q.Z.B.U Q.Z.K.height (Q.waves x (p, 1 - p)) (Q.waves x (p + 1, -p)) := by
  obtain ⟨b, hb⟩ := clip_close
  have nest (r : ℤ) : Nest Q.Z.B.U Q.Z.K.height (Q.waves x (r, 1 - r)) := by
    refine ⟨b, hx.mono fun i h => ⟨(h.good r (1 - r)).2, ?_⟩⟩
    change (Tuning.tile (x i) r (1 - r)).Close b (Q.engine i).k
    rw [Tuning.tile_mid _ (by ring)]
    exact hb _ _ (h.ready r)
  refine ⟨nest p, ?_, hx.mono fun i h => (h.edge p (1 - p) (p + 1) (-p)).2.2, ?_⟩
  · have := nest (p + 1)
    rwa [show 1 - (p + 1) = -p by ring] at this
  · have hlog (i : ℕ) : 0 < Real.log (Q.Z.K.height i) :=
      Real.log_pos (one_lt_two.trans_le (Q.Z.large i))
    have hup : Tendsto (fun i => ((n i : ℝ) + 1)⁻¹) Q.Z.U (𝓝 0) :=
      ((tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds).inv_tendsto_atTop
    have e (i : ℕ) : Tuning.edgeCost (x i) p (1 - p) =
        Vec.gauge.H (Q.waves x (p, 1 - p) i) (Q.waves x (p + 1, -p) i) := by
      rw [Tuning.edgeCost, show 1 - p - 1 = -p by ring]
      rfl
    have hd : Tuning.depth p (1 - p) = 0 := by simp [Tuning.depth]
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [hx] with i h
      rw [← e]
      exact mul_nonneg (div_nonneg (by linarith [Q.Z.large i]) (hlog i).le)
        (h.edgeCost_nonneg p (1 - p))
    · filter_upwards [hx, hn.eventually_ge_atTop p.natAbs] with i h hp
      have d := h.diagonal p (1 - p) (by rw [hd]; exact hp)
      rw [hd, pow_zero, one_mul] at d
      rw [← e, div_mul_eq_mul_div, div_le_iff₀ (hlog i), inv_mul_eq_div]
      exact d

variable {N : ℕ} {vr : Grid.Rates}

/-- `Proof-ProbeGrids` §3 ("From the antidiagonal to the square"): for certified paths at depths
tending to infinity, the nodes of a marked layer of radius `N` on the antidiagonal
`(p, 1 - p)`, `1 - N ≤ p ≤ N`, are the objects of the waves. Conservation of defect
(`Sweepable.D`), applied in both orders to the consecutive pairs of the layer and of the waves,
carries both defects along the antidiagonal, and they vanish at the marked cell `(1, 0)`
(`Input.waves_one_zero`). -/
theorem Layer.node_antidiagonal (G : Layer Q N vr) (hn : Tendsto n Q.Z.U atTop)
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) {p : ℤ}
    (h₁ : 1 - (N : ℤ) ≤ p) (h₂ : p ≤ N) :
    G.W.node (p, 1 - p) = (Q.waves x (p, 1 - p)).obj := by
  have core := G.data.toCore
  have hP : Vec.Matches Vec.gauge := Vec.Meter.canonical
  have hk : Soil Q.Z.B Q.Z.K.height := Soil.of_trace Q.Z.trace
  have ht : 0 < cap.width := by rw [width]; norm_num
  let f (r : ℤ) := ((G.W.node (r, 1 - r)).D (Q.waves x (r, 1 - r)).obj,
    (Q.waves x (r, 1 - r)).obj.D (G.W.node (r, 1 - r)))
  have step (r : ℤ) (r₁ : 1 - (N : ℤ) ≤ r) (r₂ : r + 1 ≤ N) : f r = f (r + 1) := by
    have hd : Grid.Diag N (r, 1 - r) (r + 1, -r) :=
      ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨⟨by omega, by omega⟩, by omega, by omega⟩,
        Prod.ext rfl (by simp only [Prod.snd_add]; ring)⟩
    have hG := of_cheap (cheap Q.Z.trace core hd)
    have hW := Q.sweepable_waves hn hx r
    simp only [f, show 1 - (r + 1) = -r by ring]
    exact Prod.ext (Sweepable.D hP hk ht hG hW) (Sweepable.D hP hk ht hW hG)
  have const : ∀ r, 1 - (N : ℤ) ≤ r → r ≤ N → f r = f (1 - N) := by
    intro r hr
    induction r, hr using Int.leInduction with
    | base => exact fun _ => rfl
    | succ r hr ih => exact fun h => (step r hr h).symm.trans (ih (by omega))
  have h₀ : f 1 = (0, 0) := by
    obtain ⟨a, ha⟩ := SeedGrid.actual Q.Z
    have e : G.W.node (1, 0) = (Q.waves x (1, 0)).obj := by
      rw [(G.marks a (SeedGrid.projection Q.Z ha)).plus_eq, Q.waves_one_zero hn hx ha]
    simp only [f, sub_self, e, FullBand.D_self]
  have hf : f p = (0, 0) := by
    rw [const p h₁ h₂, ← const 1 (by omega) (by omega), h₀]
  exact le_antisymm (FullBand.le_iff.2 (congrArg Prod.fst hf))
    (FullBand.le_iff.2 (congrArg Prod.snd hf))

/-- `Proof-ProbeGrids` §3 ("From the antidiagonal to the square"): for certified paths at depths
tending to infinity, the nodes of a marked layer of radius `N` on the square `[1 - N, N]²` are
the objects of the waves. By induction on `|p + q - 1|` from `Layer.node_antidiagonal`, with the
meet and join laws of the layer and the normalized state laws of the waves. -/
theorem Layer.node_square (G : Layer Q N vr) (hn : Tendsto n Q.Z.U atTop)
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) {p q : ℤ}
    (hp : 1 - (N : ℤ) ≤ p) (hp' : p ≤ N) (hq : 1 - (N : ℤ) ≤ q) (hq' : q ≤ N) :
    G.W.node (p, q) = (Q.waves x (p, q)).obj := by
  have core := G.data.toCore
  have hw := Q.waves_good hx
  induction h : (p + q - 1).natAbs generalizing p q with
  | zero =>
    obtain rfl : q = 1 - p := by omega
    exact G.node_antidiagonal hn hx hp hp'
  | succ d ih =>
    rcases lt_or_gt_of_ne (show p + q ≠ 1 by omega) with lo | hi
    · have e₁ := ih (p := p) (q := q + 1) hp hp' (by omega) (by omega) (by omega)
      have e₂ := ih (p := p + 1) (q := q) (by omega) (by omega) hq hq' (by omega)
      have hm := core.meet (i := (p, q + 1)) (j := (p + 1, q))
        ⟨⟨by omega, hp'⟩, by omega, by omega⟩ ⟨⟨by omega, by omega⟩, by omega, hq'⟩
      rw [show ((p, q + 1) ⊓ (p + 1, q) : ℤ × ℤ) = (p, q) from
        Prod.ext (inf_of_le_left (by omega)) (inf_of_le_right (by omega))] at hm
      have hl : Q.waves x (p, q) =
          (Q.waves x (p, q + 1)).normalizedLow (Q.waves x (p + 1, q)) :=
        funext fun i => Tuning.tile_low (x i) lo
      rw [← hm, e₁, e₂, hl, ((hw _).shows_normalizedLow (hw _)).eq]
    · have e₁ := ih (p := p - 1) (q := q) (by omega) (by omega) hq hq' (by omega)
      have e₂ := ih (p := p) (q := q - 1) hp hp' (by omega) (by omega) (by omega)
      have hm := core.join (i := (p - 1, q)) (j := (p, q - 1))
        ⟨⟨by omega, by omega⟩, by omega, hq'⟩ ⟨⟨by omega, hp'⟩, by omega, by omega⟩
      rw [show ((p - 1, q) ⊔ (p, q - 1) : ℤ × ℤ) = (p, q) from
        Prod.ext (sup_of_le_right (by omega)) (sup_of_le_left (by omega))] at hm
      have hh : Q.waves x (p, q) =
          (Q.waves x (p - 1, q)).normalizedHigh (Q.waves x (p, q - 1)) :=
        funext fun i => Tuning.tile_high (x i) hi
      rw [← hm, e₁, e₂, hh, ((hw _).shows_normalizedHigh (hw _)).eq]

/-- Two good families on the batch of a thermal sequence that represent the same object have
both directional defects `o(log k_i)` (`Soil.eval`). -/
theorem tendsto_D_div_log {Z : ThermalSequence ℕ} {t : Therm}
    {y z : ComplexBandFamily Z.B t Unit} (hy : y.Good) (hz : z.Good) (h : y.obj = z.obj) :
    Tendsto (fun i => ((y i).D (z i)).toReal / Real.log (Z.K.height i)) Z.U (𝓝 0) := by
  have hk : Soil Z.B Z.K.height := Soil.of_trace Z.trace
  have d : y.D z = Z.B.eval fun _ => 0 := by
    rw [hy.shows.D hz.shows, h, FullBand.D_self, Scale.eval_zero]
  exact (hk.eval.1 d).congr fun i => by simp only [sub_zero]; rfl

end GridInputs

end
end SectionConjecture.LogBound
