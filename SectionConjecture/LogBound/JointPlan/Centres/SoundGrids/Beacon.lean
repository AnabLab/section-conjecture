import SectionConjecture.LogBound.SeedGrid.Edges
import SectionConjecture.LogBound.JointPlan.Centres.SoundGrids.ScaledMeter
import OAI.AlgebraicGeometry.ZilberPink.Grid.Truncate.Endpoints
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.LengthConservationProofs

/-!
# The clamped beacon has the same limiting object

`Proof-ProbeRate` §2 (blueprint, #2349), for the Hodge grids of §23.8, `trsync.tex` 112–116.
Let `b_i` be the positive beacon (`Grid.Theta.activation`) of the engine `E_i` of height
`k_i → ∞`, on one batch of weight `1 / log k_i`.

* `SoundGrids.Optimal`, `SoundGrids.Optimal.obj_eq`: two localized Maxwell families which attain
  the optimum of the phase test for the same meters have the same limiting object;
* `SoundGrids.beacons_optimal`: the positive beacons do so for the physical phase meters;
* `SoundGrids.exists_clamp_beacons`: for a clamp parameter `D` chosen before the constant `C`,
  clamping the beacons at the heights `max(1, k_i / C)` does not change their limiting object. An
  auxiliary activation for the scaled meters of `ScaledMeter.lean` is localized at these heights,
  so that the clamp fixes it in the limit, and it has the same limiting object as the beacons;
* `SoundGrids.length_halves`: the two halves of a pure object have equal length.
-/

namespace SectionConjecture.LogBound.GridInputs.SoundGrids

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags SweepEstimates
open Filter Topology

private local instance : FullBandLaws := FullBandLaws.holds
private local instance : FullBand.Core := FullBand.Core.holds
private local instance : Compass := Compass.holds

section Generic

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
  {m : ∀ i, Meter (B.arena i)}

/-- `Proof-ProbeRate` §2, the inputs of the comparison of two positive families on the unit
interval at the height `K` for the meters `m`: they are localized and Maxwell with the high tail
at zero, their lengths and distances from the marker are at most `log K + O(1)` and
`√(log K) + O(1)`, and they pass the phase tests with bounded fees. -/
structure Optimal (K : LogScale B.U) (m : ∀ i, Meter (B.arena i)) (x : Stick B) : Prop where
  good : x.Good
  tails : ∃ b : Bond, ∀ i, (x i).Tails b .high 0
  length : ∃ C : ℝ, ∀ᶠ i in B.U, (x i).length ≤ Real.log (K.height i) + C
  dist : ∃ C : ℝ, ∀ᶠ i in B.U,
    dist (x i).val (AmbientSpace.step (B.arena i) .unit (Unit × Bool) 0) ≤
      √(Real.log (K.height i)) + C
  quiet : ∀ d : ℝ, ∃ C : ℝ, ∀ᶠ i in B.U, ∀ᶠ n in atTop,
    (m i).Quiet 1 ((x i).rho n) (ask plusQ) d C

/-- `Proof-ProbeRate` §2: such a family passes the phase test `plusQ` on the unit interval with
cost attaining the phase lower bound (`Optimum`). -/
theorem Optimal.optimum (hm : AsymptoticMeasurements B.U K.height m) {x : Stick B}
    (hx : Optimal K m x) :
    Optimum B.U K.height m .unit plusQ (fun i n => (x i).rho n) := by
  refine optimum_rho (hm.season.duoRound Complex.I) ?_ ?_
  · refine (hm.season.pull outer).quiet fun d => ?_
    obtain ⟨C, hC⟩ := hx.quiet d
    exact ⟨C, eventually_curry_iff.mpr hC⟩
  · simpa only [Therm.width_unit, one_mul] using hx.dist

/-- `Proof-ProbeRate` §2: the marker `B.MC .unit` and the limiting object of such a family form
an `Activation.Edge` (by `SeedGrid.edge`). -/
theorem Optimal.edge (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m) {x : Stick B}
    (hx : Optimal K m x) : Activation.Edge (B.MC .unit) x.obj := by
  obtain ⟨b, hb⟩ := hx.tails
  obtain ⟨C, hC⟩ := hx.length
  exact SeedGrid.edge (SeedGrid.marker B .unit).2 (by simp)
    ⟨x, b, hx.good.shows, .of_forall hb⟩
    (SeedGrid.step_distance hK hx.good.live (SeedGrid.marker B .unit).2 (hx.optimum hm))
    (SeedGrid.length_le hK hx.good.live
      (C := C) (by simpa only [Therm.width_unit, one_mul] using hC))

/-- `Proof-ProbeRate` §2: two such families for the same meters have the same limiting object. -/
theorem Optimal.obj_eq (hK : B.Trace K) (hm : AsymptoticMeasurements B.U K.height m)
    {x y : Stick B} (hx : Optimal K m x) (hy : Optimal K m y) : x.obj = y.obj := by
  let r := hm.season.duoRound Complex.I
  exact SeedGrid.unique (hx.edge hK hm) (hy.edge hK hm)
    (SeedGrid.square hK hx.good.live hy.good.live
      (((optimum_iff r _).mp (hx.optimum hm)).near ((optimum_iff r _).mp (hy.optimum hm))))

/-- `Proof-ProbeGrids` §3, "The positive marked cell": the two halves of a pure object on the unit
interval have equal length. -/
theorem length_halves {x : ComplexBand B .unit Unit} (hx : x.Pure) :
    (x.sliceLow Grid.Clip.half).length = (x.sliceHigh Grid.Clip.half).length := by
  obtain ⟨m, step, -⟩ := FullBand.exists_stepAt (B := B) (t := .unit) (I := Unit × Bool) 0
  have hm : m.Pure := FullBand.StepAt.pure step
  have px := hx default
  have pm := hm default
  rw [FullBand.fullIn_default] at px pm
  have h0 : Therm.unit.l ≤ (Grid.Clip.half : Therm.unit.Span).val := Grid.Clip.half.2.1
  have h1 : (Grid.Clip.half : Therm.unit.Span).val ≤ Therm.unit.u := Grid.Clip.half.2.2
  have lx := px.length_inf_anchor h0 h1
  have lm := pm.length_inf_anchor h0 h1
  have vx := Obj.valuation x.full (Obj.anchor _ _ Grid.Clip.half.val)
  have vm := Obj.valuation m.full (Obj.anchor _ _ Grid.Clip.half.val)
  have r : (Grid.Clip.half.val - Therm.unit.l) / (Therm.unit.u - Therm.unit.l) = 1 / 2 := by
    norm_num [Grid.Clip.half, Therm.unit]
  rw [r] at lx lm
  have two : algebraMap ℝ (Ht B.deep.U) (1 / 2) + algebraMap ℝ (Ht B.deep.U) (1 / 2) = 1 := by
    rw [← map_add, add_halves, map_one]
  have zl : (m.sliceLow Grid.Clip.half).length = 0 := by
    simpa using (step.sliceLow Grid.Clip.half).length
  have zh : (m.sliceHigh Grid.Clip.half).length = 0 := by
    simpa using (step.sliceHigh Grid.Clip.half).length
  have el := FullBand.full_length_sub (x.sliceLow Grid.Clip.half) (m.sliceLow Grid.Clip.half)
  have eh := FullBand.full_length_sub (x.sliceHigh Grid.Clip.half) (m.sliceHigh Grid.Clip.half)
  rw [zl, sub_zero, FullBand.full_sliceLow, FullBand.full_sliceLow] at el
  rw [zh, sub_zero, FullBand.full_sliceHigh, FullBand.full_sliceHigh] at eh
  apply B.below_strictMono.injective
  rw [← el, ← eh]
  linear_combination 2 * lx - 2 * lm - vx + vm + (x.full.length - m.full.length) * two

/-- Rebasing an object to an interval of the same width does not change its length. -/
theorem length_rebase_obj {t t' : Therm} (h : t'.width = t.width) (a : ComplexBand B t Unit) :
    (a.rebase t').length = a.length := by
  rw [← (a.shows.rebase h).length, ← a.shows.length]
  simp only [BandFamily.length, BandFamily.rebase, StateSpace.length_rebase h.symm]

end Generic

section Engines

open Grid

variable {E : ℕ → Grid.Engine} {L : Ultrafilter ℕ}

private local instance : Beacons := Beacons.holds

/-- `Proof-ProbeRate` §1: the batch of the arenas of the engines, of weight `1 / log k_i`. -/
abbrev engineBatch (E : ℕ → Grid.Engine) (L : Ultrafilter ℕ) : Batch ℕ :=
  ⟨⟨L, fun i => (Real.log (E i).k)⁻¹, fun i => inv_nonneg.mpr (Real.log_nonneg (E i).fuel.k_one)⟩,
    fun i => (E i).arena⟩

/-- The weights `1 / log k_i` tend to zero when the heights `k_i` tend to infinity. -/
abbrev engineVanishing (hk : Tendsto (fun i => (E i).k) L atTop) :
    (engineBatch E L).VanishingBatch where
  flare i := inferInstanceAs (E i).arena.FlagInterpolation
  fold i := inferInstanceAs (E i).arena.Fold
  weight := (Real.tendsto_log_atTop.comp hk).inv_tendsto_atTop

/-- `Proof-ProbeRate` §2: the positive beacons as one family. -/
def beacons (E : ℕ → Grid.Engine) (L : Ultrafilter ℕ) : Stick (engineBatch E L) :=
  fun i => Grid.Theta.activation (E i)

/-- `Proof-ProbeRate` §1: the physical meters obey the laws at the physical heights. -/
theorem glass_measurements (hk : Tendsto (fun i => (E i).k) L atTop) :
    AsymptoticMeasurements L (fun i => (E i).k) (fun i => Grid.Theta.glass (E i)) :=
  ⟨hk, Grid.Theta.toll, fun i => Grid.Theta.law (E i)⟩

/-- `Proof-ProbeRate` §2, step 1 for the positive beacons. -/
theorem beacons_optimal (hk : Tendsto (fun i => (E i).k) L atTop) :
    letI := engineVanishing hk
    Optimal (B := engineBatch E L) ⟨fun i => (E i).k, hk⟩ (fun i => Grid.Theta.glass (E i))
      (beacons E L) := by
  let := engineVanishing hk
  obtain ⟨b, hb⟩ := Grid.Theta.activation_close
  obtain ⟨D, q, h⟩ := Grid.Theta.intensity
  refine ⟨⟨.of_forall fun i => tame (hb (E i)).1, .of_forall fun i =>
    Grid.Theta.activation_maxwell (E i)⟩, ⟨b, fun i => (hb (E i)).2⟩, ⟨D, .of_forall fun i =>
    (h (E i)).1⟩, ⟨D, .of_forall fun i => (h (E i)).2.1⟩, fun d => ⟨q d, .of_forall fun i => ?_⟩⟩
  exact ((h (E i)).2.2 d).mono fun n hn => hn.1

/-- `Proof-ProbeRate` §2: for a suitable clamp parameter `D` and every constant `C ≥ 1`, clamping
the positive beacons at the heights `max(1, k_i / C)` does not change their limiting object. -/
theorem exists_clamp_beacons : ∃ D : ℝ, ∀ C : ℝ, 1 ≤ C →
    ∀ (E : ℕ → Grid.Engine) (L : Ultrafilter ℕ) (hk : Tendsto (fun i => (E i).k) L atTop),
      (∀ i, 2 ≤ (E i).k) → letI := engineVanishing hk
      BandFamily.obj (B := engineBatch E L)
        (fun i => clamp (max 1 ((E i).k / C)) D (beacons E L i)) = (beacons E L).obj := by
  obtain ⟨b, hb⟩ := Glow.holds.bounds .unit
  obtain ⟨p, hp⟩ := Oven.pole_budget (-(1 / 2))
  obtain ⟨g, bg, pg⟩ := exists_ge_ge b p
  refine ⟨girth g, fun C hC E L hk h2 => ?_⟩
  let := engineVanishing hk
  have C0 : 0 < C := zero_lt_one.trans_le hC
  have k0 (i) : 0 < (E i).k := zero_lt_two.trans_le (h2 i)
  let h : ℕ → ℝ := fun i => max 1 ((E i).k / C)
  let c : ℕ → ℝ := fun i => h i / (E i).k
  have h1 (i) : 1 ≤ h i := le_max_left _ _
  have hle (i) : h i ≤ (E i).k :=
    max_le (one_le_two.trans (h2 i)) (div_le_self (k0 i).le hC)
  have hc (i) : (E i).k * c i = h i := mul_div_cancel₀ _ (k0 i).ne'
  have c1 (i) : c i ≤ 1 := div_le_one_of_le₀ (hle i) (k0 i).le
  have cC (i) : C⁻¹ ≤ c i := by
    rw [le_div_iff₀ (k0 i), inv_mul_eq_div]
    exact le_max_right _ _
  have c0 (i) : 0 < c i := (inv_pos.mpr C0).trans_le (cC i)
  have hgrows : Tendsto h L atTop :=
    tendsto_atTop_mono (fun i => le_max_right _ _) (hk.atTop_div_const C0)
  obtain ⟨toll, laws⟩ := glass_scaled_laws (inv_pos.mpr C0)
  have hm' : AsymptoticMeasurements L h (fun i => scaled (Grid.Theta.glass (E i)) (c i)) :=
    ⟨hgrows, toll, fun i => hc i ▸ laws (E i).fuel (cC i) (c1 i)⟩
  obtain ⟨v, hv⟩ := Beacons.soak (engineBatch E L).arena h h1 .unit plusQ
  have s := hv hm'
  have bright := ((Glow.holds.applies hm' .unit).complex s).1.1
  let w : Stick (engineBatch E L) := fun i => StateSpace.complexMaxwell .unit (v i)
  have hw : Corral g h w := .of_forall fun i =>
    ⟨StateSpace.complexMaxwell_isMaxwell _, relax (hb.pair (h1 i) (s.heats i)).1 bg⟩
  have logle (i) : Real.log (h i) ≤ Real.log (E i).k :=
    Real.log_le_log (zero_lt_one.trans_le (h1 i)) (hle i)
  have ow : Optimal (B := engineBatch E L) ⟨fun i => (E i).k, hk⟩
      (fun i => Grid.Theta.glass (E i)) w := by
    obtain ⟨M, hM⟩ := bright.bounds
    simp only [Therm.width_unit, one_mul] at hM
    refine ⟨hw.good, ⟨b, fun i => (hb.pair (h1 i) (s.heats i)).2⟩,
      ⟨M, hM.mono fun i hi => hi.1.trans (add_le_add (logle i) le_rfl)⟩,
      ⟨M, hM.mono fun i hi => hi.2.trans (add_le_add (Real.sqrt_le_sqrt (logle i)) le_rfl)⟩,
      fun d => ?_⟩
    obtain ⟨M', hM'⟩ := bright.quiet (C * max d 0)
    refine ⟨M', hM'.mono fun i hi => hi.mono fun n hn => ?_⟩
    intro Q _ ω ⟨e, he⟩ hω
    have q := hn Q (fun q => ω q / c i) ⟨e, fun q => by simp only [he, neg_div]⟩ fun q => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (c0 i).le, div_le_iff₀ (c0 i)]
      calc ‖ω q‖ ≤ max d 0 := (hω q).trans (le_max_left _ _)
        _ = C * max d 0 * C⁻¹ := by field_simp
        _ ≤ C * max d 0 * c i :=
          mul_le_mul_of_nonneg_left (cC i) (mul_nonneg C0.le (le_max_right _ _))
    have hci : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (c0 i).ne'
    refine le_of_eq_of_le ?_ q
    refine congrArg (Meter.fee _ _ _) (funext fun x => funext fun q => ?_)
    simp only [tone]
    field_simp
  have hK : (engineBatch E L).Trace ⟨fun i => (E i).k, hk⟩ := ⟨h2, fun i => rfl⟩
  have hb' := beacons_optimal hk
  have eq := ow.obj_eq hK (glass_measurements hk) hb'
  let o : Oven (engineBatch E L) := ⟨⟨h, hgrows⟩, girth g⟩
  have br := o.brackets ((hp o).weaken pg) hw le_rfl
  exact o.repeatable.fixed hb'.good (by rw [Oven.Brackets, ← eq]; exact br)

end Engines

end

end SectionConjecture.LogBound.GridInputs.SoundGrids
