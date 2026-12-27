import SectionConjecture.LogBound.JointPlan.Centres.OnGrid
import SectionConjecture.LogBound.SeedEstimates.IssuedGrid
import OAI.AlgebraicGeometry.ZilberPink.Availability.Input
import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.SmoothAssignment
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch

/-!
# The common sampling and cusp depths of the issued grid

Carry the ordinary branch and the depth bounds through the index filter.
The thermal layer and the raw representatives remain on the same grid.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates
open Nonstandard Grid Filter Topology
open Active Active.Stage

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ}

/-- Two rational comparisons suffice for each of the fixed endpoints. -/
private theorem fixed_bounds {a x b : ℝ} (ha : a < x) (hb : x < b) :
    ∀ᵂ M, Limited (☆x : ★ℝ) ∧ a < st (☆x : ★ℝ) ∧ st (☆x : ★ℝ) < b := by
  obtain ⟨p, hap, hpx⟩ := exists_rat_btwn ha
  obtain ⟨r, hxr, hrb⟩ := exists_rat_btwn hb
  eventually M =>
  have hx := ‡(limited_fixed x)
  have hl : (p : ★ℝ) ≤ ☆x := by
    rw [‡(Active.Stage.cast_rat p)]
    transfer
    exact hpx.le
  have hu : (☆x : ★ℝ) ≤ (r : ★ℝ) := by
    rw [‡(Active.Stage.cast_rat r)]
    transfer
    exact hxr.le
  have lo := (Limited.ratCast p).st_mono hx hl
  have hi := hx.st_mono (Limited.ratCast r) hu
  rw [st_ratCast] at lo hi
  exact ⟨hx, hap.trans_le lo, hi.trans_lt hrb⟩

private theorem issued_interval (B : Scales.Band) :
    ∀ᵂ M, ∀ k : ★ℝ, Huge k →
      Availability.IntervalOK k ☆(B.α) ☆(1 - B.δ) ☆(1 - B.δ / 2) := by
  obtain ⟨z, hz, hz'⟩ := B.beta
  rw [max_lt_iff] at hz
  have hα : 0 < B.α := by unfold Scales.Band.α; linarith only [B.gamma.2]
  have ha : B.α < 2 * z - 1 := by linarith only [hz.2]
  have hd : 0 < B.δ := div_pos B.positive (by norm_num)
  obtain ⟨y, hy, hy'⟩ := exists_between (show 1 - B.δ < 1 - B.δ / 2 by linarith only [hd])
  have hu : 1 - B.δ / 2 < 1 := by linarith only [hd]
  eventually M =>
  intro k hk
  obtain ⟨la, za, az⟩ := ‡(fixed_bounds hα ha)
  obtain ⟨ll, zl, ly⟩ := ‡(fixed_bounds hz' hy)
  obtain ⟨lr, yr, ru⟩ := ‡(fixed_bounds hy' hu)
  exact ⟨hk, la, ll, lr, za, by linarith only [az, zl], hz.1.trans zl, ly.trans yr, ru⟩

private theorem pitch_at (Q : Input sch) (hu : ∀ i, u i = sch.scale i ^ 2)
    (B : Scales.Band) (c : ℕ) (σ C C' : ℕ → ℝ) (D : ℝ) (ℓ : ℕ → PrescribedBranch ℂ) :
    ∀ᵂ M, ∀ i : ★ℕ, test {j | σ j ∈ Active.interval B ∧
      (ℓ j).S = Transport.GridEstimates.pitch (u j) (C j) (σ j) ∧
      2 * ((c + 3 : ℕ) : ℝ) ≤ C j ∧ C j ≤ D ∧ ((c + 3 : ℕ) : ℝ) ≤ C' j} i →
    let k := Active.value u i
    let β := Active.Stage.sample σ i
    let depth := Active.Stage.sample C i
    k = ☆((sch.scale i ^ 2 : ℕ) : ℝ) ∧
    β ∈ Set.Icc ☆(1 - B.δ) ☆(1 - B.δ / 2) ∧
    Limited depth ∧ 1 ≤ depth ∧ 2 * ((c + 3 : ℕ) : ★ℝ) ≤ depth ∧
    ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) ∧
    ☆((ℓ i).S true) = k ^ β ∧ ☆((ℓ i).S false) = depth * k ∧
    Availability.OrientationData.ComesFromEngine (Q.arenaAt i) := by
  eventually M =>
  intro i hi k β depth
  unfold test at hi
  have bounds : 2 * ((c + 3 : ℕ) : ★ℝ) ≤ depth ∧ depth ≤ ☆D ∧
      ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) := by
    rw [‡(Active.Stage.cast_nat (c + 3))]
    unfold depth Active.Stage.sample
    transfer +merge [hi]
    exact hi.2.2
  have one : 1 ≤ depth := by
    refine le_trans ?_ bounds.1
    push_cast
    linarith only [Nat.cast_nonneg (α := ★ℝ) c]
  refine ⟨?_, ?_, Limited.one.between (‡(limited_fixed D)) one bounds.2.1,
    one, bounds.1, bounds.2.2, ?_, ?_, ?_⟩
  · unfold k Active.value
    transfer +merge
    rw [hu]
  · rw [Set.mem_Icc]
    unfold β Active.Stage.sample
    transfer +merge [hi]
    exact ⟨hi.1.1.le, hi.1.2.le⟩
  · unfold k β Active.value Active.Stage.sample
    transfer +merge [hi]
    exact congrFun hi.2.1 true
  · unfold k depth Active.value Active.Stage.sample
    transfer +merge [hi]
    exact congrFun hi.2.1 false
  · unfold Input.arenaAt
    transfer +merge
    exact ⟨Q.engine i, rfl⟩

/-- At a specified exponent sequence, carry the very same grid into
the test. Its witness precedes the choice of radius and stage. -/
theorem Layer.OnGrid.pitch {Q : Input sch} {N : ℕ} {vr : Grid.Rates} {G : Layer Q N vr}
    {B : Scales.Band} {σ : ℕ → ℝ} {W : ∀ i, LocalScale (Q.engine i).arena}
    (grid : G.OnGrid u v B σ W) (hu : ∀ i, u i = sch.scale i ^ 2)
    (hs : ∀ᶠ i in Q.Z.U.toFilter, σ i ∈ Active.interval B) {P : ℕ} (hP : P + 1 ≤ N) :
      ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Stage u v c))
        (hU : Tendsto Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
      ∀ (ℓ : ℕ → PrescribedBranch ℂ) (C C' : ℕ → ℝ) (D : ℝ) (retained : Set ℕ),
        retained ∈ Q.Z.U.toFilter →
        (∀ᶠ i in Q.Z.U.toFilter,
          (ℓ i).S = Transport.GridEstimates.pitch (u i) (C i) (σ i) ∧
          2 * ((c + 3 : ℕ) : ℝ) ≤ C i ∧ C i ≤ D ∧ ((c + 3 : ℕ) : ℝ) ≤ C' i) →
        ∀ᶠ q in U.toFilter, let : World := q.world
          let i := q.i
          let k := Active.value u i
          let β := Active.Stage.sample σ i
          let depth := Active.Stage.sample C i
          test retained i ∧ q.read σ ∈ Active.interval B ∧
          Availability.IntervalOK k ☆(B.α) ☆(1 - B.δ) ☆(1 - B.δ / 2) ∧
          k = ☆((sch.scale i ^ 2 : ℕ) : ℝ) ∧
          β ∈ Set.Icc ☆(1 - B.δ) ☆(1 - B.δ / 2) ∧
          Limited depth ∧ 1 ≤ depth ∧ 2 * ((c + 3 : ℕ) : ★ℝ) ≤ depth ∧
          ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) ∧
          ☆((ℓ i).S true) = k ^ β ∧ ☆((ℓ i).S false) = depth * k ∧
          Availability.OrientationData.ComesFromEngine (Q.arenaAt i) ∧
          ∃ m : GridSystem k (Q.arenaAt i) c,
            m.W = Q.sheetAt W i ∧ m.Generic β ∧
            ∀ j, Grid.In P j →
              m.Sound (I := Unit) (cellAt (Q.sheetAt G.sheet i) j) (m.node j) := by
  intro c hc U hU hl hz ℓ C C' D retained hr hℓ
  have htest : {j | σ j ∈ Active.interval B ∧
      (ℓ j).S = Transport.GridEstimates.pitch (u j) (C j) (σ j) ∧
      2 * ((c + 3 : ℕ) : ℝ) ≤ C j ∧ C j ≤ D ∧ ((c + 3 : ℕ) : ℝ) ≤ C' j} ∈ indices hU := by
    rw [hl]
    exact hs.and hℓ
  have hr' : retained ∈ indices hU := by rw [hl]; exact hr
  filter_upwards [grid hP c hc U hU hl hz, (Active.Stage.mem hU).mp hr',
    (Active.Stage.mem hU).mp htest, hU.eventually (issued_interval B),
    hU.eventually (pitch_at Q hu B c σ C C' D ℓ)] with q hg hret ht hi hp
  let : World := q.world
  obtain ⟨hk, hb, lim, one, deep, inner, sample, cusp, warm⟩ := hp q.i ht
  exact ⟨hret, hg.1, hi _ q.scale, hk, hb, lim, one, deep, inner, sample, cusp, warm, hg.2⟩

/-- Fix the raw representatives and generic limit before receiving the
ordinary branches. The same retained index supplies the interval, pitch,
grid and marked probe. The bound on the inner radius is independent of
the coefficient of the cusp depth. -/
theorem Input.exists_issued_pitch (Q : Input sch) (hu : ∀ i, u i = sch.scale i ^ 2)
    (B : Scales.Band) {E : Set ℝ} (hE : E.Countable) :
    ∃ (W : ∀ i, LocalScale (Q.engine i).arena) (s : ℝ), s ∈ Active.interval B ∧ s ∉ E ∧ Q.Represents W ∧
      ∀ σ : ℕ → ℝ, Tendsto σ Q.Z.U (𝓝 s) →
      ∀ {N P : ℕ} {vr : Grid.Rates} (G : Layer Q N vr), P + 1 ≤ N →
      ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Stage u v c))
        (hU : Tendsto Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
      ∀ (ℓ : ℕ → PrescribedBranch ℂ) (C C' : ℕ → ℝ) (D : ℝ) (retained : Set ℕ),
        retained ∈ Q.Z.U.toFilter →
        (∀ᶠ i in Q.Z.U.toFilter,
          (ℓ i).S = Transport.GridEstimates.pitch (u i) (C i) (σ i) ∧
          2 * ((c + 3 : ℕ) : ℝ) ≤ C i ∧ C i ≤ D ∧ ((c + 3 : ℕ) : ℝ) ≤ C' i) →
        ∀ᶠ q in U.toFilter, let : World := q.world
          let i := q.i
          let k := Active.value u i
          let β := Active.Stage.sample σ i
          let depth := Active.Stage.sample C i
          test retained i ∧ q.read σ ∈ Active.interval B ∧
          Availability.IntervalOK k ☆(B.α) ☆(1 - B.δ) ☆(1 - B.δ / 2) ∧
          k = ☆((sch.scale i ^ 2 : ℕ) : ℝ) ∧
          β ∈ Set.Icc ☆(1 - B.δ) ☆(1 - B.δ / 2) ∧
          Limited depth ∧ 1 ≤ depth ∧ 2 * ((c + 3 : ℕ) : ★ℝ) ≤ depth ∧
          ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) ∧
          ☆((ℓ i).S true) = k ^ β ∧ ☆((ℓ i).S false) = depth * k ∧
          Availability.OrientationData.ComesFromEngine (Q.arenaAt i) ∧
          ∃ m : GridSystem k (Q.arenaAt i) c,
            m.W = Q.sheetAt W i ∧ m.Generic β ∧
            ∀ j, Grid.In P j →
              m.Sound (I := Unit) (cellAt (Q.sheetAt G.sheet i) j) (m.node j) := by
  obtain ⟨W, s, hs, hsE, rep, grid⟩ := Q.exists_issued_grid (v := v) hu B hE
  refine ⟨W, s, hs, hsE, rep, ?_⟩
  intro σ hσ N P vr G hP
  have hg : G.OnGrid u v B σ W := fun {_} => grid σ hσ G
  exact hg.pitch hu (hσ.eventually (isOpen_Ioo.mem_nhds hs)) hP

end GridInputs
end SectionConjecture.LogBound
