import SectionConjecture.LogBound.JointPlan.Centres.Profiles
import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids

/-!
# The two exact readings on measured points

`Proof-ProbeGrids` §§5–6 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, with the
readings of `trwindow.tex` 118–133. The distances of the frame are the normalized distances of
ordinary paired products built from the cells of a supplied marked layer, fixed before the stage
ultrafilter and the sample. The probes are given only for points measured on that layer: no
independence of arbitrary witnesses of `OnProfile` is claimed (`Frame.Probed`).

* `Frame.withDistances`: the frame with prescribed distances;
* `Frame.Ranged`, `Frame.ArcOrders`: the ranges of the displays, and the order of the `H` subgroup
  of the arc register;
* `ScalarCopy.Labels.Full.OnSheet`, `Centres.MeasuredPoints`: grids and points measured on a sheet;
* `Frame.probes_of_measured`: the distances, and the probes for measured points.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags ScalarCopy ScalarCopy.Labels
open FlagInterpolation (Fits)

namespace JointPlan

open Centres

attribute [local instance] Frame.finite Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ}
  {h d t c : ℕ} {width ε : ℝ}

/-- `Proof-ProbeGrids` §6: the frame with the same registers, lifts and displays, whose distance
at every reference is a prescribed number. The metric data are real numbers, the base and arc
points are `0`, and the ray at a reference is the prescribed number. -/
abbrev Frame.withDistances (f : Frame S h d) (D : ∀ i, f.Γ i → Reference h d → ℝ) :
    Frame S h d :=
  { f with
    space := fun _ _ => ℝ
    metric := fun _ _ => inferInstance
    base := fun _ _ => 0
    alongArc := fun _ _ => 0
    ray := fun i a j => D i a j }

/-- The distances of `Frame.withDistances` are the absolute values of the prescribed numbers. -/
theorem Frame.withDistances_distance (f : Frame S h d) (D : ∀ i, f.Γ i → Reference h d → ℝ)
    (i : ℕ) (a : f.Γ i) (j : Reference h d) :
    (f.withDistances D).distance i a j = |D i a j| := by
  unfold Frame.distance
  cases j <;> simp [Real.dist_eq]

/-- `Proof-ProbeGrids` §5, with the table after (14.6), `trperiod.tex` 1160–1210: at almost every
index, the markers and the ranges of both flags of both displays of every good lift are at most
`P`. -/
structure Frame.Ranged (f : Frame S h d) (P : ℕ) (l : Filter ℕ) : Prop where
  marker : ∀ᶠ i in l, ∀ a ∈ f.good i, ∀ x,
    |(f.mainFlags i a).marker x| ≤ P ∧ |(f.arcFlags i a).marker x| ≤ P
  flags : ∀ᶠ i in l, ∀ a ∈ f.good i,
    Fits P (f.mainFlags i a).active ∧ Fits P (f.mainFlags i a).dormant ∧
      Fits P (f.arcFlags i a).active ∧ Fits P (f.arcFlags i a).dormant

/-- `Proof-ProbeGrids` §6 (the arc ingress), for the arc `H` comparison of `eq:comparisons`,
`trrank.tex` 432–440: at almost every index the `H` subgroups of the arc register and of the
common presentation have the same order, so that the `H` probe on the arc register reads the
recorded anchor. `Frame.energy_diagram` gives this for an arc diagram whose band length, number of
digit intervals and allowed subgroup match those of the common presentation. -/
def Frame.ArcOrders (f : Frame S h d) (w : ℕ → ℕ) (width ε : ℝ) (l : Filter ℕ) : Prop :=
  ∀ᶠ i in l, Nat.card ((f.wires w width ε).a (w i)).H =
    Nat.card (f.presentation w width ε i).registers.H

section OnSheet

variable {A' B' : ℕ → Type} [∀ j, AddCommGroup (A' j)] [∀ j, AddCommGroup (B' j)]
  {f' : ∀ j, B' j →+ A' j} {I J : Groups.FI} [M : World] [Arith M] [BandRules M]
  [Finite (columns I).E] [Finite (columns J).E] {i : ★ ℕ}

/-- `Proof-ProbeGrids` §§3–5: a grid of a profile at an internal index is measured on the sheet
`W` over the arena `A` up to radius `r`, at the exponent `β`: its exponent is `β`, its arena is
`A`, and the cells of `W` are sound for its nodes on the square of radius `r`. -/
def _root_.SectionConjecture.LogBound.ScalarCopy.Labels.Full.OnSheet {p : Labels f' I J}
    (g : p.Full u i c) {A : ★ Arena} (W : Sheet A) (r : ℕ) (β : ★ ℝ) : Prop :=
  g.β = β ∧
    ∃ e : A = g.a, ∀ j, Grid.In r j → g.m.Sound (I := Unit) (cellAt (e ▸ W) j) (g.m.node j)

end OnSheet

namespace Centres

/-- `Proof-ProbeGrids` §§5–6, for Lemma 17.1, `trrank.tex` 293–360: at almost every stage, the
point in every slot of the sample is the point of a grid that reads the display of the slot's lift
(`OnGrid`) and is measured on the transferred sheet `W` up to radius `rad`, at the transferred
exponent `σ^*`. -/
def MeasuredPoints {r : ℕ → Flags.Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
    {w : ℕ → ℕ} (p : Labels (fun j => (r (w j)).f) S.extra S.shared)
    (Q : GridInputs.Input sch) {Γ : ℕ → Type} {n : ℕ} (a : ∀ i, Γ i → Display S)
    (z : ∀ i, WeightedSample (Γ i) n) (W : ∀ i, LocalScale (Q.engine i).arena) (rad : ℕ)
    (σ : ℕ → ℝ) (U : Ultrafilter (Active.Stage u v c)) (X : Points r w u v c) : Prop :=
  ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
    ∃ _ : Finite (columns S.extra).E, ∃ _ : Finite (columns S.shared).E, ∀ j : Fin n,
      ∃ (g : p.Full u q.i c) (y : RankProfiles.Data),
        OnGrid (fun i => a i ((z i).index j)) g y ∧
          g.OnSheet (Q.sheetAt W q.i) rad (Active.Stage.sample σ q.i) ∧
          X j q = g.point

end Centres

/-- `Proof-ProbeGrids` §§5–6 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, with the
readings of `trwindow.tex` 118–133 and the reference rays of `pometric.tex` 176–218: let `G` be a
marked layer of radius `N > P` on the thermal input, the active size be the height, the displays of
the good lifts have markers and flag ranges at most `P`, both bands hold the margin of `P`, the
arc register have the order of the common `H`, and both registers satisfy the order bounds of
`Frame.Samples`. For every exponent sequence `σ` there are nonnegative distances `D_i (a, j)`,
eventually bounded and fixed before the stage ultrafilter and the sample (on paper
`dist (x, R) / (T √(log k_i))` for the ordinary paired product `x` of a good lift `a`, built from
the cells of the layer with `exp (-k_i ^ σ_i)`, and its reference ray `R` at `j`; bounded by the
cap and the order bounds), such that: for every stage ultrafilter with good worlds, index filter
the ultrafilter of the thermal input and `PreservesZero`, every good sample, and all points of the
two registers measured on the layer at `σ^*` up to radius `N - 1`, there are probes with the
anchors of the presentation and with these distances, in every slot including the slots of weight
zero.

This needs further decomposition. -/
theorem Frame.probes_of_measured (f : Frame S h d) (Q : GridInputs.Input sch)
    (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr)
    {P : ℕ} (hP : P + 1 ≤ N) (hr : f.Ranged P Q.Z.U) (hc : f.common.Room sch.scale u P Q.Z.U)
    (ha : f.arc.Room sch.scale u P Q.Z.U) (hH : f.ArcOrders sch.scale width ε Q.Z.U)
    (σ : ℕ → ℝ) :
    let F : Bands := ⟨S.format width, S.format width⟩
    let K := f.wires sch.scale width ε
    MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U F.exponent →
    MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
      F.exponent →
    ∃ D : ∀ i, f.Γ i → Reference h d → ℝ, (∀ i a j, 0 ≤ D i a j) ∧
      (∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, D i a j ≤ C) ∧
      ∀ {c : ℕ} (U : Ultrafilter (Active.Stage u v c))
        (hU : Tendsto Active.Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
        ∀ z : ((f.withDistances D).lifts sch.scale width ε t).Sample,
          ((f.withDistances D).lifts sch.scale width ε t).Good z Q.Z.U →
          ∀ (X : Points (F.diagram ε K.P).r sch.scale u v c) (Y : Points K.a sch.scale u v c),
            MeasuredPoints K.b Q f.mainFlags z G.sheet (N - 1) σ U X →
            MeasuredPoints K.e Q f.arcFlags z G.sheet (N - 1) σ U Y →
            Nonempty (Probes (F.diagram ε K.P) z X Y U t
              (slots z ((f.withDistances D).lifts sch.scale width ε t).x)) := by
  sorry

end JointPlan

end
end SectionConjecture.LogBound
