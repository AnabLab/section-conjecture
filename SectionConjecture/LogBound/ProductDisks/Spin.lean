import SectionConjecture.LogBound.ProductDisks.Panels

/-!
# Continuity for the chosen rotating arrays

Section 23.8, lines 148–157 of `trsync.tex` and the
sampled-array identity of Lemma 21.3. Vary the initial angle
and the private phases together over a compact space.
-/

namespace SectionConjecture.LogBound.ProductDisks

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests

local instance : InterpolationSystem := recovery.sky

variable {P d n m : ℕ}

open Schanuel.Window

variable {ι : Type} {F : Pod ι} {c : Pitch F} {s : c.Stock} {X : Safe F.C.mood}
  {w : Board ι} {τ : ι → Circle}

/-- Pull an arbitrary rotation in front of the compact limit.
The starting phases τ at individual cloud indices are unrestricted. -/
theorem turn (U : Ultrafilter ι) (w : Board ι) (τ : ι → Circle)
    (a : Circle) (j : Batch.Index w.all) :
    (U.map fun i => a * τ i * sample (j i)).lim =
      a * (U.map fun i => τ i * sample (j i)).lim := by
  let f (i : ι) := τ i * sample (j i)
  have h : Tendsto f U (𝓝 (U.map f).lim) := (U.map f).le_nhds_lim
  have h' : Tendsto (fun i => a * τ i * sample (j i)) U
      (𝓝 (a * (U.map f).lim)) := by
    simp only [mul_assoc]
    exact tendsto_const_nhds.mul h
  exact tendsto_nhds_unique (U.map _).le_nhds_lim h'

/-- A common angular translation, even one depending on the
other private phases, preserves continuity of the realized array. -/
theorem continuous_array {D : Type} [MetricSpace D] [CompactSpace D]
    (hc : Batch.Cheap F.W.toPace w.all)
    {α : D → Circle} (hα : Continuous α)
    {f : D → Circle → s.P X} (hf : Continuous (Function.uncurry f))
    {g : D → s.P (w.Belt F ◇ X)}
    (hg : ∀ x, ArrayOf (w.Belt F)
      (pick F.b.U w.all (fun i j => α x * τ i * sample j) (f x)) (g x)) :
    Continuous g := by
  have h : Continuous (fun p : D × Circle => f p.1 (α p.1 * p.2)) :=
    hf.comp (continuous_fst.prodMk ((hα.comp continuous_fst).mul continuous_snd))
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  obtain ⟨δ,hd,hm⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h) _ (half_pos hε)
  refine ⟨δ, hd, fun y hy => lt_of_le_of_lt
    ((arrayLaws _ _ _ hc).dist_le (hg y) (hg x) (fun j => ?_)) (half_lt_self hε)⟩
  unfold pick
  rw [turn, turn]
  let q := (F.b.U.map fun i => τ i * sample (j i)).lim
  have he : dist (y, q) (x, q) < δ := by
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hy, hd⟩
  exact (hm he).le

/-- Continuity of the combined actual family, both factors varying. -/
theorem continuous_attach {D : Type*} [TopologicalSpace D]
    {A Y : Safe F.C.mood} {v u : c.Stock} (h : Couple s v u)
    {f : D → s.P (A ◇ X)} {g : D → v.P Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => h.attach (f x) (g x)) :=
  ((table F.C c.l).continuous_gate assocG).comp
    (((table F.C c.l).continuous_tensor h.h).comp (hf.prodMk hg))

/-- Continuity of the combined error at all angles in one replica. -/
theorem continuous_total {D : Type*} [TopologicalSpace D]
    {Y : Safe F.C.mood} {v u : c.Stock} (h : Couple s v u) {f g : D → s.P X}
    {z : D → v.P Y} (y : v.P Y) (R : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hz : Continuous z) :
    Continuous (fun x => dist (h.tensor (f x) (z x)) (h.tensor (g x) y) / R) :=
  ((((table F.C c.l).continuous_tensor h.h).comp (hf.prodMk hz)).dist
    ((fixed h y).continuous.comp hg)).div_const R


end
end SectionConjecture.LogBound.ProductDisks
