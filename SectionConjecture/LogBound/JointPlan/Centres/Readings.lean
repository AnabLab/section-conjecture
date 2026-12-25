import SectionConjecture.LogBound.JointPlan.Centres.Profiles
import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids

/-!
# The two exact readings on measured points

`Proof-ProbeGrids` §§5–6 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, with the
readings of `trwindow.tex` 118–133. The distances of the frame are the normalized distances of
ordinary paired products built from the cells of a supplied marked layer, fixed before the stage
ultrafilter and the sample. The probes are given only for points measured on that layer: no
independence of arbitrary witnesses of `OnProfile` is claimed (`Frame.Probed`).

* `GridInputs.Input.pointAt`: ordinary points on the arenas of the engines, at an internal index;
* `Frame.withDistances`: the frame with prescribed distances;
* `Frame.Ranged`, `Frame.ArcOrders`: the ranges of the displays, and the order of the `H` subgroup
  of the arc register;
* `ScalarCopy.Labels.Full.OnSheet`, `Centres.MeasuredPoints`: grids and points measured on a sheet;
* `Centres.registerAt`, `Frame.CommonAt`, `Frame.ArcAt`: the ordinary doubled registers;
* `Frame.LayerDistances`: the ordinary products and references, pinned by their transfers, and
  their distance array `Frame.LayerDistances.distance`;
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

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule}

/-- `Proof-ProbeGrids` §5: ordinary points of a register on the arenas of the engines, transferred
to an internal index, as registers of the arena of the transferred engine. -/
def Input.pointAt [M : World] (Q : Input sch) {A : ℕ → Type} [∀ j, AddCommGroup (A j)]
    [∀ j, Alphabet (A j)] (x : ∀ i, (Q.engine i).arena (DigitWindows.PairedData.ofW (A i)).X)
    (i : ★ ℕ) : (Register.wire A i).Register (Q.arenaAt i) :=
  ☆(x i)

end GridInputs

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

/-- `Proof-ProbeGrids` §5, item 4: the doubled register of the registers `r` at the index `i` of
the labels `w`, as an ordinary wire. Its transfer is the wire of the product states
(`Shear.Two.combined`) and of the restriction charts (`Register.both`). -/
abbrev registerAt (r : ℕ → Flags.Registers) [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
    (w : ℕ → ℕ) (i : ℕ) : DigitWindows.PairedData :=
  DigitWindows.PairedData.ofW (Shear.whole (fun j => (r (w j)).A) (fun j => (r (w j)).B) i)

end Centres

/-- The diagram of the common register of a frame (`Frame.Samples`). -/
abbrev Frame.commonDiagram (f : Frame S h d) (w : ℕ → ℕ) (width ε : ℝ) :
    DigitBlocks.Diagram h d :=
  (⟨S.format width, S.format width⟩ : Bands).diagram ε (f.wires w width ε).P

/-- `Proof-ProbeGrids` §§5–6: the ordinary common register of a frame at the index `i`, on the
arena of the engine of the thermal input. -/
abbrev Frame.CommonAt (f : Frame S h d) (Q : GridInputs.Input sch) (width ε : ℝ) (i : ℕ) :
    Type 1 :=
  (Q.engine i).arena (registerAt (f.commonDiagram sch.scale width ε).r sch.scale i).X

/-- `Proof-ProbeGrids` §§5–6: the ordinary arc register of a frame at the index `i`, on the arena
of the engine of the thermal input. -/
abbrev Frame.ArcAt (f : Frame S h d) (Q : GridInputs.Input sch) (width ε : ℝ) (i : ℕ) :
    Type 1 :=
  (Q.engine i).arena (registerAt (f.wires sch.scale width ε).a sch.scale i).X

/-- `Proof-ProbeGrids` §§5–6 (blueprint, #2349), the ordinary choices behind the distances, for the
frame `f` on the marked layer `G` of radius `N`, at the exponent sequence `σ` and the time `t`. At
each index `i` and lift `a` there are ordinary paired products of the common and of the arc
register (§5, items 1–4: the nearest dyadic markers, bases of the two flags, the cells of `G` with
`exp (-k_i ^ σ_i)`, products with the actual labels), and at each index one reference for each of
`F`, `E`, the graph, every `V ν` and `H` (§5, item 5: the rays at the time `t` of prescribed
successive restriction charts, the same for every lift). They are pinned by their transfers: at
almost every stage of every stage ultrafilter with good worlds, index filter the ultrafilter of the
thermal input and `PreservesZero`,
* for every eventually good lift sequence, the transferred products represent the measured product
  objects (`Shear.Two.combined`) of every grid that reads the displays of the lifts (`OnGrid`) and
  is measured on `G` up to radius `N - 1` at `σ^*` (`OnSheet`), the arc one with the arc list;
* the transferred references are the rays at the time `t` of restriction charts of the five
  references, in the arena of the engine.

`Frame.LayerDistances.distance` reads the products against the references. -/
structure Frame.LayerDistances (f : Frame S h d) (Q : GridInputs.Input sch) {N : ℕ}
    {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) (width ε : ℝ) (σ : ℕ → ℝ) (t : ℕ) where
  /-- The ordinary common product at each lift. -/
  common : ∀ i, f.Γ i → f.CommonAt Q width ε i
  /-- The ordinary arc product at each lift. -/
  arc : ∀ i, f.Γ i → f.ArcAt Q width ε i
  /-- The reference of `F` at the time `t`. -/
  rayF : ∀ i, f.CommonAt Q width ε i
  /-- The reference of `E` at the time `t`. -/
  rayE : ∀ i, f.CommonAt Q width ε i
  /-- The reference of the graph at the time `t`. -/
  rayGraph : ∀ i, f.CommonAt Q width ε i
  /-- The reference of `V ν` at the time `t`. -/
  rayV : ∀ i, Request h d → f.CommonAt Q width ε i
  /-- The reference of `H` at the time `t`, on the arc register. -/
  rayH : ∀ i, f.ArcAt Q width ε i
  /-- The transferred common products represent the measured common products. -/
  common_rep : ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
    (U : Ultrafilter (Active.Stage u v c)) (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U → ∀ l : ∀ i, f.Γ i,
    (∀ᶠ i in (Q.Z.U : Filter ℕ), l i ∈ f.good i) →
    ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      ∀ [Finite (columns S.extra).E] [Finite (columns S.shared).E]
        (g : Labels.Full (I := S.extra) (J := S.shared) (f.wires sch.scale width ε).b u q.i c)
        (y : RankProfiles.Data),
        OnGrid (fun i => f.mainFlags i (l i)) g y →
        g.OnSheet (Q.sheetAt G.sheet q.i) (N - 1) (Active.Stage.sample σ q.i) →
        ∀ e : Q.arenaAt q.i = g.a, g.point.b.Rep
          (cast (congrArg (fun a => (Register.wire _ q.i).Register a) e)
            (Q.pointAt (fun i => common i (l i)) q.i)) g.point.combined.point
  /-- The transferred arc products represent the measured arc products. -/
  arc_rep : ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
    (U : Ultrafilter (Active.Stage u v c)) (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U → ∀ l : ∀ i, f.Γ i,
    (∀ᶠ i in (Q.Z.U : Filter ℕ), l i ∈ f.good i) →
    ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      ∀ [Finite (columns S.extra).E] [Finite (columns S.shared).E]
        (g : Labels.Full (I := S.extra) (J := S.shared) (f.wires sch.scale width ε).e u q.i c)
        (y : RankProfiles.Data),
        OnGrid (fun i => f.arcFlags i (l i)) g y →
        g.OnSheet (Q.sheetAt G.sheet q.i) (N - 1) (Active.Stage.sample σ q.i) →
        ∀ e : Q.arenaAt q.i = g.a, g.point.b.Rep
          (cast (congrArg (fun a => (Register.wire _ q.i).Register a) e)
            (Q.pointAt (fun i => arc i (l i)) q.i)) g.point.combined.point
  /-- The transferred references are rays of restriction charts at the time `t`. -/
  rays : ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
    (U : Ultrafilter (Active.Stage u v c)) (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U →
    ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      (∃ F : FlagLimits.Charts
          (fun k => Register.both sch.scale ((Steps.F (f.commonDiagram sch.scale width ε)).Y k))
          (Steps.F (f.commonDiagram sch.scale width ε)).n q,
        F.chain.ray (Q.arenaAt q.i) rig (FlagMetric.tick rig t) = Q.pointAt rayF q.i) ∧
      (∃ F : FlagLimits.Charts
          (fun k => Register.both sch.scale ((Steps.E (f.commonDiagram sch.scale width ε).r).Y k))
          (Steps.E (f.commonDiagram sch.scale width ε).r).n q,
        F.chain.ray (Q.arenaAt q.i) rig (FlagMetric.tick rig t) = Q.pointAt rayE q.i) ∧
      (∃ F : FlagLimits.Charts (fun k => Register.both sch.scale
            ((Steps.graph (f.commonDiagram sch.scale width ε).r).Y k))
          (Steps.graph (f.commonDiagram sch.scale width ε).r).n q,
        F.chain.ray (Q.arenaAt q.i) rig (FlagMetric.tick rig t) = Q.pointAt rayGraph q.i) ∧
      (∀ ν : Request h d, ∃ F : FlagLimits.Charts
          (fun k => Register.both sch.scale ((Steps.V (f.commonDiagram sch.scale width ε) ν).Y k))
          (Steps.V (f.commonDiagram sch.scale width ε) ν).n q,
        F.chain.ray (Q.arenaAt q.i) rig (FlagMetric.tick rig t) =
          Q.pointAt (fun i => rayV i ν) q.i) ∧
      ∃ F : FlagLimits.Charts
          (fun k => Register.both sch.scale ((Steps.H (f.wires sch.scale width ε).a).Y k))
          (Steps.H (f.wires sch.scale width ε).a).n q,
        F.chain.ray (Q.arenaAt q.i) rig (FlagMetric.tick rig t) = Q.pointAt rayH q.i

namespace Frame.LayerDistances

variable {f : Frame S h d} {Q : GridInputs.Input sch} {N : ℕ} {vr : Grid.Rates}
  {G : GridInputs.Layer Q N vr} {σ : ℕ → ℝ}

open scoped Classical in
/-- `Proof-ProbeGrids` §6: at a good lift the distance reads the ordinary product against the
reference, divided by the cap width times the square root of the logarithm of the height; `H`
uses the arc product. Off the good lifts it is zero. -/
def distance (L : f.LayerDistances Q G width ε σ t) (i : ℕ) (a : f.Γ i) (j : Reference h d) :
    ℝ :=
  if a ∈ f.good i then
    (match j with
      | .H => dist (L.arc i a) (L.rayH i)
      | .F => dist (L.common i a) (L.rayF i)
      | .E => dist (L.common i a) (L.rayE i)
      | .graph => dist (L.common i a) (L.rayGraph i)
      | .V ν => dist (L.common i a) (L.rayV i ν)) /
      (ScaleCap.width * Real.sqrt (Real.log (Q.Z.K.height i)))
  else 0

/-- The distances are nonnegative. -/
theorem distance_nonneg (L : f.LayerDistances Q G width ε σ t) (i : ℕ) (a : f.Γ i)
    (j : Reference h d) : 0 ≤ L.distance i a j := by
  unfold distance
  split_ifs
  · refine div_nonneg ?_ (mul_nonneg (by norm_num [rig_width]) (Real.sqrt_nonneg _))
    cases j <;> exact dist_nonneg
  · exact le_rfl

/-- The frame with these distances has exactly these distances. -/
theorem withDistances_distance (L : f.LayerDistances Q G width ε σ t) (i : ℕ) (a : f.Γ i)
    (j : Reference h d) : (f.withDistances L.distance).distance i a j = L.distance i a j := by
  rw [Frame.withDistances_distance, abs_of_nonneg (L.distance_nonneg i a j)]

end Frame.LayerDistances

/-- `Proof-ProbeGrids` §§5–6 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, with the
readings of `trwindow.tex` 118–133 and the reference rays of `pometric.tex` 176–218: let `G` be a
marked layer of radius `N > P` on the thermal input, the active size be the height, the displays of
the good lifts have markers and flag ranges at most `P`, both bands hold the margin of `P`, the
arc register have the order of the common `H`, and both registers satisfy the order bounds of
`Frame.Samples`. For every exponent sequence `σ` there are ordinary products and references
(`Frame.LayerDistances`), fixed before the stage ultrafilter and the sample, whose distance array is
eventually bounded (the cap and the order bounds) and such that: for every stage ultrafilter with
good worlds, index filter the ultrafilter of the thermal input and `PreservesZero`, every good
sample, and all points of the two registers measured on the layer at `σ^*` up to radius `N - 1`,
there are probes with the anchors of the presentation and with these distances, in every slot
including the slots of weight zero.

On paper (`Proof-ProbeGrids` §§5–6): `OnGrid.marker` and `Full.markers` prescribe levels, so the
gauge of a measured grid and the nearest dyadic gauge differ by ratios of level zero; regauge
both lists (`BandSelector.regauge`, openai/math `Availability/Width.lean` 75–82), then read only
the square of radius `P` (`weigh_eq`, `Availability/Measurement/Assignment.lean` 80–88), without
bounding the range `g.P` of the grid. Choose one restriction chart per reference for all slots,
including those of weight zero.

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
    ∃ L : f.LayerDistances Q G width ε σ t,
      (∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ≤ C) ∧
      ∀ {c : ℕ} (U : Ultrafilter (Active.Stage u v c))
        (hU : Tendsto Active.Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
        ∀ z : ((f.withDistances L.distance).lifts sch.scale width ε t).Sample,
          ((f.withDistances L.distance).lifts sch.scale width ε t).Good z Q.Z.U →
          ∀ (X : Points (F.diagram ε K.P).r sch.scale u v c) (Y : Points K.a sch.scale u v c),
            MeasuredPoints K.b Q f.mainFlags z G.sheet (N - 1) σ U X →
            MeasuredPoints K.e Q f.arcFlags z G.sheet (N - 1) σ U Y →
            Nonempty (Probes (F.diagram ε K.P) z X Y U t
              (slots z ((f.withDistances L.distance).lifts sch.scale width ε t).x)) := by
  sorry

end JointPlan

end
end SectionConjecture.LogBound
