import SectionConjecture.LogBound.GridInputs.PathSweep
import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.EdgeCost
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
# Propagating agreement of two waves

In §3 of `Proof-ProbeRate`, conservation of the defect compares the two paths along
the antidiagonal. On the other sites the normalized low and high operations compute
the meet and join of the objects already identified at smaller depth.
-/

namespace SectionConjecture.LogBound.GridInputs.SoundGrids

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Filter Topology LimitStates SweepEstimates

private local instance : Arena.Facts := Arena.Facts.holds
private local instance : StateLaws := StateLaws.holds
private local instance : FullBandLaws := FullBandLaws.holds
private local instance : Compass := Compass.holds
private local instance : Vec.Meter := Vec.Meter.holds

section Batch

variable {B : Batch ℕ} [B.VanishingBatch] {k : ℕ → ℝ} {t : Therm}

/-- The order on limiting objects detects exactly the vanishing of one normalized defect. -/
private theorem le_iff_tendsto (hk : Soil B k) {a b : ComplexBandFamily B t Unit}
    (ha : a.Good) (hb : b.Good) :
    a.obj ≤ b.obj ↔
      Tendsto (fun i => ((a i).D (b i)).toReal / Real.log (k i)) B.U (𝓝 0) := by
  rw [FullBand.le_iff, ← ha.shows.D hb.shows, ← Scale.eval_zero B.toScale]
  exact hk.eval.trans (by simp only [sub_zero]; rfl)

/-- An equality at position one propagates along the entire pair of paths. -/
private theorem obj_eq_along [∀ i, (B.arena i).Spry] (hk : Soil B k)
    {a b : ℤ → ComplexBandFamily B t Unit}
    (ha : ∀ p, Sweepable Vec.gauge B.U k (a p) (a (p + 1)))
    (hb : ∀ p, Sweepable Vec.gauge B.U k (b p) (b (p + 1)))
    (h : (a 1).obj = (b 1).obj) (p : ℤ) :
    (a p).obj = (b p).obj := by
  have hp : Vec.Matches Vec.gauge := Vec.Meter.canonical
  apply le_antisymm
  · apply FullBand.le_iff.mpr
    exact (Dshift_along hp hk ha hb le_rfl p).trans
      ((Dshift_along hp hk ha hb le_rfl 1).symm.trans (by rw [h]; exact FullBand.D_self _))
  · apply FullBand.le_iff.mpr
    exact (Dshift_along hp hk hb ha le_rfl p).trans
      ((Dshift_along hp hk hb ha le_rfl 1).symm.trans (by rw [h]; exact FullBand.D_self _))

end Batch

variable {E : ℕ → Engine} {L : Ultrafilter ℕ}

private abbrev batch (E : ℕ → Engine) (L : Ultrafilter ℕ) : Batch ℕ :=
  ground L (fun i => (E i).arena) (fun i => (E i).k)

private abbrev cells (L : Ultrafilter ℕ) (x : ∀ i, Tuning.Path (E i)) (p q : ℤ) :
    ComplexBandFamily (batch E L) ScaleCap Unit :=
  fun i => Tuning.wave (x i) (p, q)

private theorem obj_eq_of_diagonal [(batch E L).VanishingBatch]
    {x y : ∀ i, Tuning.Path (E i)}
    (hx : ∀ p q, (cells L x p q).Good) (hy : ∀ p q, (cells L y p q).Good)
    (h : ∀ p, (cells L x p (1 - p)).obj = (cells L y p (1 - p)).obj) (p q : ℤ) :
    (cells L x p q).obj = (cells L y p q).obj := by
  induction p, q using Tuning.tile.induct with
  | case1 p q lo a b =>
    have low (z : ∀ i, Tuning.Path (E i)) :
        cells L z p q = (cells L z p (q + 1)).normalizedLow (cells L z (p + 1) q) :=
      funext fun i => Tuning.tile_low (z i) lo
    rw [low x, low y, ((hx _ _).shows_normalizedLow (hx _ _)).eq,
      ((hy _ _).shows_normalizedLow (hy _ _)).eq, a, b]
  | case2 p q _ hi a b =>
    have high (z : ∀ i, Tuning.Path (E i)) :
        cells L z p q = (cells L z (p - 1) q).normalizedHigh (cells L z p (q - 1)) :=
      funext fun i => Tuning.tile_high (z i) hi
    rw [high x, high y, ((hx _ _).shows_normalizedHigh (hx _ _)).eq,
      ((hy _ _).shows_normalizedHigh (hy _ _)).eq, a, b]
  | case3 p q _ _ =>
    obtain rfl : q = 1 - p := by omega
    exact h p

/-- Consecutive cells of the wave on the antidiagonal are sweepable at the engine height. -/
def SweepableWave (L : Ultrafilter ℕ) (x : ∀ i, Tuning.Path (E i)) : Prop :=
  ∀ p : ℤ, Sweepable (A := fun i => (E i).arena) (t := ScaleCap) Vec.gauge L
    (fun i => (E i).k) (fun i => Tuning.wave (x i) (p, 1 - p))
    (fun i => Tuning.wave (x i) (p + 1, 1 - (p + 1)))

/-- A common localization bound on the path, orbit control on the edges and the diagonal
cost estimate suffice. A fixed additive error `K` disappears upon division by `log k`. -/
theorem sweepableWave_of_bounds {x : ∀ i, Tuning.Path (E i)} {n : ℕ → ℕ} {K : ℝ}
    (hk : Tendsto (fun i => (E i).k) L atTop) (hn : Tendsto n L atTop)
    (hc : ∃ b : Bond, ∀ᶠ i in (L : Filter ℕ), ∀ p, (x i p).Close b (E i).k)
    (he : ∀ᶠ i in (L : Filter ℕ), ∀ p q u v,
      Vec.Edge (Tuning.tile (x i) p q) (Tuning.tile (x i) u v))
    (hd : ∀ᶠ i in (L : Filter ℕ), ∀ p : ℤ, p.natAbs ≤ n i →
      0 ≤ Tuning.edgeCost (x i) p (1 - p) ∧
      (E i).k * Tuning.edgeCost (x i) p (1 - p) ≤ Tuning.rho (E i) / (n i + 1) + K) :
    SweepableWave L x := by
  obtain ⟨b, hb⟩ := hc
  obtain ⟨u, f⟩ := StateSpace.slice_rate (ι := Unit × Bool) Therm.unit.width b
  obtain ⟨v, g⟩ := StateSpace.slice_rate (ι := Unit × Bool) (Therm.unit.top Rig.lower).width u
  have nest (r : ℤ) : ∀ᶠ i in (L : Filter ℕ),
      (Tuning.tile (x i) r (1 - r)).Maxwell ∧ (Tuning.tile (x i) r (1 - r)).Close v (E i).k := by
    filter_upwards [hb, he] with i h e
    refine ⟨(e r (1 - r) r (1 - r)).1, ?_⟩
    rw [Tuning.tile_mid _ (by ring)]
    exact (g le_rfl Rig.higher (f le_rfl Rig.lower (h r)).2.1).1
  intro p
  refine ⟨⟨v, nest p⟩, ⟨v, nest (p + 1)⟩, he.mono fun i h => (h _ _ _ _).2.2, ?_⟩
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hn).atTop_add
    (tendsto_const_nhds (x := (1 : ℝ)))).const_div_atTop 1
  have hu := ht.add ((Real.tendsto_log_atTop.comp hk).const_div_atTop K)
  rw [zero_add] at hu
  have eq (i : ℕ) : Tuning.edgeCost (x i) p (1 - p) =
      Vec.gauge.H (Tuning.wave (x i) (p, 1 - p)) (Tuning.wave (x i) (p + 1, 1 - (p + 1))) := by
    rw [Tuning.edgeCost, show 1 - p - 1 = 1 - (p + 1) by ring]
    rfl
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hd, hn.eventually_ge_atTop p.natAbs, hk.eventually_ge_atTop 1] with i h a b
    rw [← eq]
    exact mul_nonneg (div_nonneg (zero_le_one.trans b) (Real.log_nonneg b)) (h p a).1
  · filter_upwards [hd, hn.eventually_ge_atTop p.natAbs, hk.eventually_gt_atTop 1] with i h a b
    have hl := Real.log_pos b
    rw [← eq, div_mul_eq_mul_div]
    apply (div_le_div_of_nonneg_right (h p a).2 hl.le).trans
    unfold Tuning.rho
    rw [add_div, div_right_comm, div_self hl.ne']
    exact le_rfl

/-- At any fixed site both directional defects are negligible compared to the log height
if this holds at position one and both waves are sweepable on the antidiagonal. -/
theorem tendsto_wave_of_endpoint {x y : ∀ i, Tuning.Path (E i)}
    (hk : Tendsto (fun i => (E i).k) L atTop)
    (hx : ∀ᶠ i in (L : Filter ℕ), ∀ p q,
      (Tuning.tile (x i) p q).Localized ∧ (Tuning.tile (x i) p q).Maxwell)
    (hy : ∀ᶠ i in (L : Filter ℕ), ∀ p q,
      (Tuning.tile (y i) p q).Localized ∧ (Tuning.tile (y i) p q).Maxwell)
    (sx : SweepableWave L x) (sy : SweepableWave L y)
    (h₁ : Tendsto (fun i => ((Tuning.wave (x i) (1, 0)).D (Tuning.wave (y i) (1, 0))).toReal /
      Real.log (E i).k) L (𝓝 0))
    (h₂ : Tendsto (fun i => ((Tuning.wave (y i) (1, 0)).D (Tuning.wave (x i) (1, 0))).toReal /
      Real.log (E i).k) L (𝓝 0)) (j : ℤ × ℤ) :
    Tendsto (fun i => ((Tuning.wave (x i) j).D (Tuning.wave (y i) j)).toReal /
      Real.log (E i).k) L (𝓝 0) ∧
    Tendsto (fun i => ((Tuning.wave (y i) j).D (Tuning.wave (x i) j)).toReal /
      Real.log (E i).k) L (𝓝 0) := by
  let : (batch E L).VanishingBatch := ground_fervent (fun i => (E i).arena) hk
  let : ∀ i, ((batch E L).arena i).Spry := fun i => inferInstanceAs (E i).arena.Spry
  have hs : Soil (batch E L) (fun i => (E i).k) := ground_soil _ hk
  have gx (p q : ℤ) : (cells L x p q).Good :=
    ⟨hx.mono fun _ h => (h p q).1, hx.mono fun _ h => (h p q).2⟩
  have gy (p q : ℤ) : (cells L y p q).Good :=
    ⟨hy.mono fun _ h => (h p q).1, hy.mono fun _ h => (h p q).2⟩
  have h : (cells L x 1 0).obj = (cells L y 1 0).obj :=
    le_antisymm ((le_iff_tendsto hs (gx 1 0) (gy 1 0)).mpr h₁)
      ((le_iff_tendsto hs (gy 1 0) (gx 1 0)).mpr h₂)
  have mid := obj_eq_along (a := fun p => cells L x p (1 - p))
    (b := fun p => cells L y p (1 - p)) hs sx sy (by simpa using h)
  have eq := obj_eq_of_diagonal gx gy mid j.1 j.2
  exact ⟨(le_iff_tendsto hs (gx _ _) (gy _ _)).mp eq.le,
    (le_iff_tendsto hs (gy _ _) (gx _ _)).mp eq.ge⟩

end
end SectionConjecture.LogBound.GridInputs.SoundGrids
