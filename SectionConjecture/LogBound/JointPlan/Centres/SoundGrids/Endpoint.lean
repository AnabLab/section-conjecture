import SectionConjecture.LogBound.JointPlan.Centres.SoundGrids.Beacon
import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.Walk

/-!
# The endpoint of the clamped path

`Proof-ProbeRate` §3 (blueprint, #2349), for the Hodge grids of §23.8, `trsync.tex` 112–116.
Let `b_i` be the positive beacon of the engine `E_i` of height `k_i → ∞` and `x_i` a path with
certificate `Tuning.Ellipse` at the depth `n_i → ∞`.

* `SoundGrids.clip_obj`: a family whose two defects against the beacon at the shift `1/4` vanish in
  the limit has the same clipped object as the upper half of the beacon;
* `SoundGrids.exists_tendsto_clip_clamp`: the clipped endpoints `x_i(1)` and
  `clamp(max(1, k_i / C), D, x_i(1))` have the same limiting object.
-/

namespace SectionConjecture.LogBound.GridInputs.SoundGrids

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates SweepEstimates
open Grid
open Filter Topology

private local instance : FullBandLaws := FullBandLaws.holds
private local instance : FullBand.Core := FullBand.Core.holds
private local instance : Compass := Compass.holds
private local instance : StateLaws := StateLaws.holds

variable {E : ℕ → Grid.Engine} {L : Ultrafilter ℕ}

/-- `Proof-ProbeRate` §3 and `Proof-ProbeGrids` §3, "The positive marked cell": a good family `y`
on the unit interval whose two defects at the shift `1/4` against the beacons vanish in the limit
lies, after the clip, between the two rebased halves of the beacons. These have equal length, so
the clipped object is the upper half of the beacon. -/
theorem clip_obj (hk : Tendsto (fun i => (E i).k) L atTop) (h2 : ∀ i, 2 ≤ (E i).k) :
    letI := engineVanishing hk
    ∀ {y : Stick (engineBatch E L)}, y.Good →
      (beacons E L).obj.Dshift (1 / 4) y.obj = 0 → y.obj.Dshift (1 / 4) (beacons E L).obj = 0 →
      BandFamily.Good (B := engineBatch E L) (fun i => Rig.clip (y i)) ∧
      BandFamily.obj (B := engineBatch E L) (fun i => Rig.clip (y i)) =
        ((beacons E L).obj.sliceHigh Grid.Clip.half).rebase ScaleCap := by
  let := engineVanishing hk
  intro y hy d₁ d₂
  have q : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have ob := beacons_optimal hk
  have hb := ob.good
  have hK : (engineBatch E L).Trace ⟨fun i => (E i).k, hk⟩ := ⟨h2, fun i => rfl⟩
  have pure := (ob.edge hK (glass_measurements hk)).pure
  have gc : BandFamily.Good (B := engineBatch E L) (fun i => Rig.clip (y i)) :=
    ⟨hy.localized.mono fun i h =>
      StateSpace.localized_sliceLow _ (StateSpace.localized_sliceHigh _ h),
      hy.maxwell.mono fun i h =>
        StateSpace.Maxwell_sliceLow (StateSpace.Maxwell_sliceHigh h _) _⟩
  refine ⟨gc, ?_⟩
  have sl := (hb.shows.sliceHigh Grid.Clip.half).rebase Grid.Clip.wh
  have sr := (hb.shows.sliceLow Grid.Clip.half).rebase Grid.Clip.wl
  obtain ⟨c, hc⟩ := Grid.Clip.sandwich
  have le₁ : ((beacons E L).obj.sliceHigh Grid.Clip.half).rebase ScaleCap ≤
      BandFamily.obj (B := engineBatch E L) (fun i => Rig.clip (y i)) := by
    rw [FullBand.le_iff]
    refine le_antisymm ?_ (FullBand.D_nonneg _ _)
    rw [← sl.D gc.shows, ← d₁, ← hb.shows.Dshift hy.shows q]
    refine (engineBatch E L).eval_le_of_add_bound (c : ℝ) ?_
    filter_upwards [hb.localized, hb.maxwell, hy.localized, hy.maxwell] with i a b a' b'
    exact (hc (E i) _ _ ⟨a, b⟩ ⟨a', b'⟩).2.1
  have le₂ : BandFamily.obj (B := engineBatch E L) (fun i => Rig.clip (y i)) ≤
      ((beacons E L).obj.sliceLow Grid.Clip.half).rebase ScaleCap := by
    rw [FullBand.le_iff]
    refine le_antisymm ?_ (FullBand.D_nonneg _ _)
    rw [← gc.shows.D sr, ← d₂, ← hy.shows.Dshift hb.shows q]
    refine (engineBatch E L).eval_le_of_add_bound (c : ℝ) ?_
    filter_upwards [hb.localized, hb.maxwell, hy.localized, hy.maxwell] with i a b a' b'
    exact (hc (E i) _ _ ⟨a, b⟩ ⟨a', b'⟩).2.2
  refine (FullBand.eq_of_length_le le₁ ?_).symm
  refine (FullBand.length_mono le₂).trans_eq ?_
  rw [length_rebase_obj Grid.Clip.wl, length_rebase_obj Grid.Clip.wh]
  exact length_halves pure

/-- The case of `exists_tendsto_clip_clamp` in which all the heights are at least two. -/
private theorem tendsto_of_large {D C : ℝ}
    (hD : ∀ (E : ℕ → Grid.Engine) (L : Ultrafilter ℕ) (hk : Tendsto (fun i => (E i).k) L atTop),
      (∀ i, 2 ≤ (E i).k) → letI := engineVanishing hk
      BandFamily.obj (B := engineBatch E L)
        (fun i => clamp (max 1 ((E i).k / C)) D (beacons E L i)) = (beacons E L).obj)
    (hC : 0 < C) {n : ℕ → ℕ} {x : ∀ i, Tuning.Path (E i)}
    (hk : Tendsto (fun i => (E i).k) L atTop) (h2 : ∀ i, 2 ≤ (E i).k) (hn : Tendsto n L atTop)
    (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i)) :
    Tendsto (fun i => ((Rig.clip (x i 1)).D
        (Rig.clip (clamp (max 1 ((E i).k / C)) D (x i 1)))).toReal / Real.log (E i).k) L (𝓝 0) ∧
      Tendsto (fun i => ((Rig.clip (clamp (max 1 ((E i).k / C)) D (x i 1))).D
        (Rig.clip (x i 1))).toReal / Real.log (E i).k) L (𝓝 0) := by
  let := engineVanishing hk
  have q : (0 : ℝ) ≤ 1 / 4 := by norm_num
  let y : Stick (engineBatch E L) := fun i => x i 1
  have hy : y.Good := ⟨hx.mono fun i h => (Tuning.ready_good (h.ready 1)).1,
    hx.mono fun i h => (Tuning.ready_good (h.ready 1)).2⟩
  have hb := (beacons_optimal hk).good
  have lim : Tendsto (fun i => 16 / ((n i : ℝ) + 1)) L (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_add tendsto_const_nhds).const_div_atTop 16
  have small (f : ℕ → ℝ) (h0 : ∀ i, 0 ≤ f i)
      (hf : ∀ᶠ i in (L : Filter ℕ), f i ≤ 16 * (Tuning.rho (E i) / (n i + 1))) :
      (engineBatch E L).eval f = 0 := by
    rw [Scale.eval_eq_zero_iff]
    refine squeeze_zero' (.of_forall fun i => mul_nonneg
      ((engineBatch E L).nonneg i) (h0 i)) (hf.mono fun i hi => ?_) lim
    have hr : 0 < Real.log (E i).k := Real.log_pos (one_lt_two.trans_le (h2 i))
    refine (mul_le_mul_of_nonneg_left hi ((engineBatch E L).nonneg i)).trans_eq ?_
    change (Real.log (E i).k)⁻¹ * (16 * (Real.log (E i).k / (n i + 1))) = _
    field_simp
  have d₁ : (beacons E L).obj.Dshift (1 / 4) y.obj = 0 := by
    rw [← hb.shows.Dshift hy.shows q]
    exact small _ (fun _ => ENNReal.toReal_nonneg) (hx.mono fun i h =>
      (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans h.high)
  have d₂ : y.obj.Dshift (1 / 4) (beacons E L).obj = 0 := by
    rw [← hy.shows.Dshift hb.shows q]
    exact small _ (fun _ => ENNReal.toReal_nonneg) (hx.mono fun i h =>
      (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans h.high)
  let o : Oven (engineBatch E L) := ⟨⟨fun i => max 1 ((E i).k / C),
    tendsto_atTop_mono (fun i => le_max_right _ _) (hk.atTop_div_const hC)⟩, D⟩
  have hy' := o.pinch_good hy
  have hb' := o.pinch_good hb
  have eb : (o.pinch (beacons E L)).obj = (beacons E L).obj := hD E L hk h2
  have shrink {u v : Stick (engineBatch E L)} (hu : u.Good) (hv : v.Good)
      (h : u.obj.Dshift (1 / 4) v.obj = 0) :
      (o.pinch u).obj.Dshift (1 / 4) (o.pinch v).obj = 0 := by
    refine le_antisymm ?_ (FullBand.Dshift_nonneg _ _ _ q)
    rw [← (o.pinch_good hu).shows.Dshift (o.pinch_good hv).shows q, ← h,
      ← hu.shows.Dshift hv.shows q]
    refine (engineBatch E L).eval_le_of_add_bound 2 ?_
    filter_upwards [hu.localized, hv.localized] with i a b
    have fin := (StateSpace.Ds_lt_top q a b).ne
    refine (ENNReal.toReal_mono (by finiteness)
      (defect_clamp (le_max_left _ _) q (u i) (v i))).trans_eq ?_
    rw [ENNReal.toReal_add fin (by finiteness), ENNReal.toReal_ofNat]
  have c₁ := clip_obj hk h2 hy d₁ d₂
  have c₂ := clip_obj hk h2 hy' (by rw [← eb]; exact shrink hb hy d₁)
    (by rw [← eb]; exact shrink hy hb d₂)
  have e := c₁.2.trans c₂.2.symm
  have fin {u v : ComplexBandFamily (engineBatch E L) ScaleCap Unit} (hu : u.Good) (hv : v.Good)
      (h : u.obj = v.obj) :
      Tendsto (fun i => ((u i).D (v i)).toReal / Real.log (E i).k) L (𝓝 0) := by
    have z : (engineBatch E L).eval (fun i => ((u i).D (v i)).toReal) = 0 :=
      (hu.shows.D hv.shows).trans (by rw [h, FullBand.D_self])
    exact ((Scale.eval_eq_zero_iff _).mp z).congr fun i => (div_eq_inv_mul _ _).symm
  exact ⟨fin c₁.1 c₂.1 e, fin c₂.1 c₁.1 e.symm⟩

/-- `Proof-ProbeRate` §§1–3, the endpoint: there is a clamp parameter `D` such that for every
`C ≥ 1` and all certified paths `x_i` at depths tending to infinity on engines whose heights `k_i`
tend to infinity, clamping the state `x_i(1)` at the height `max(1, k_i / C)` with parameter `D`
does not change the limiting object of its clip: both directional defects, divided by `log k_i`,
tend to zero. -/
theorem exists_tendsto_clip_clamp : ∃ D : ℝ, ∀ C : ℝ, 1 ≤ C →
    ∀ {E : ℕ → Grid.Engine} {L : Ultrafilter ℕ} {n : ℕ → ℕ} {x : ∀ i, Tuning.Path (E i)},
      Tendsto (fun i => (E i).k) L atTop → Tendsto n L atTop →
      (∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i)) →
      Tendsto (fun i => ((Rig.clip (x i 1)).D
          (Rig.clip (clamp (max 1 ((E i).k / C)) D (x i 1)))).toReal / Real.log (E i).k)
          L (𝓝 0) ∧
        Tendsto (fun i => ((Rig.clip (clamp (max 1 ((E i).k / C)) D (x i 1))).D
          (Rig.clip (x i 1))).toReal / Real.log (E i).k) L (𝓝 0) := by
  classical
  obtain ⟨D, hD⟩ := exists_clamp_beacons
  refine ⟨D, fun C hC E L n x hk hn hx => ?_⟩
  have large : ∀ᶠ i in (L : Filter ℕ), 2 ≤ (E i).k := hk.eventually (eventually_ge_atTop 2)
  obtain ⟨j, hj⟩ := large.exists
  let f : ℕ → ℕ := fun i => if 2 ≤ (E i).k then i else j
  have hf : ∀ᶠ i in (L : Filter ℕ), f i = i := large.mono fun i hi => ite_eq_left hi
  have hf2 (i) : 2 ≤ (E (f i)).k := by
    by_cases hi : 2 ≤ (E i).k
    · simpa only [f, ite_eq_left hi] using hi
    · simpa only [f, ite_eq_right hi] using hj
  obtain ⟨h₁, h₂⟩ := tendsto_of_large (E := fun i => E (f i)) (n := fun i => n (f i))
    (x := fun i => x (f i)) (hD C hC) (zero_lt_one.trans_le hC)
    (hk.congr' (hf.mono fun i hi => by simp only [hi])) hf2
    (hn.congr' (hf.mono fun i hi => by simp only [hi]))
    ((hf.and hx).mono fun i hi => by rw [hi.1]; exact hi.2)
  exact ⟨h₁.congr' (hf.mono fun i hi => by rw [hi]),
    h₂.congr' (hf.mono fun i hi => by rw [hi])⟩

end

end SectionConjecture.LogBound.GridInputs.SoundGrids
