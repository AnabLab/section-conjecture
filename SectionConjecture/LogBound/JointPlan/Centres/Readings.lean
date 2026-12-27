import SectionConjecture.LogBound.JointPlan.Centres.ProbeProducts
import SectionConjecture.LogBound.JointPlan.Centres.Profiles
import SectionConjecture.LogBound.JointPlan.Centres.ProbeRays
import SectionConjecture.LogBound.JointPlan.Centres.ProbeReadings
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

/-- A speed bound for every reference ray of the two registers. It depends only on
the format, the margin and the reading time (Proof-ProbeGrids §§5–6). -/
def raySpeed (S : MarkedWires.Shape) (width ε : ℝ) (t : ℕ) : ℝ :=
  let F : Bands := ⟨S.format width, S.format width⟩
  (F.common.levels ε + 4 : ℕ) * ((t : ℝ) * ScaleCap.width) * √(F.exponent : ℝ)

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

namespace ProbeReadings

/-! ### Transfer lemmas -/

/-- The internal distance of two transferred ordinary points is the transferred distance. -/
theorem rd_pointAt (Q : GridInputs.Input sch) {A : ℕ → Type} [∀ j, AddCommGroup (A j)]
    [∀ j, Alphabet (A j)] (x y : ∀ i, (Q.engine i).arena (DigitWindows.PairedData.ofW (A i)).X) :
    ∀ᵂ M, ∀ i : ★ ℕ, Wire.Register.rd (Q.pointAt x i) (Q.pointAt y i) =
      Active.Stage.sample (fun i => dist (x i) (y i)) i := by
  eventually M =>
  intro i
  unfold GridInputs.Input.pointAt Active.Stage.sample Wire.Register.rd
  transfer +merge
  rfl

/-- Squared transferred numbers in the units of the cap and of the logarithmic scale. -/
theorem sample_sq_div (f : ℕ → ℝ) (u : ℕ → ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, Active.Stage.sample f i ^ 2 /
        (rig.width * (rig.width * sLog (Active.value u i))) =
      Active.Stage.sample (fun i => f i ^ 2 /
        (ScaleCap.width * (ScaleCap.width * Real.log (u i)))) i := by
  eventually M =>
  intro i
  unfold Active.Stage.sample Active.value sLog Temp.width rig
  transfer +merge
  rfl

/-! ### Measured representatives -/

section Measured

variable {r : ℕ → Flags.Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B] {w : ℕ → ℕ}
  {Γ : ℕ → Type} {n : ℕ}

/-- `Proof-ProbeGrids` §6: a point of a register with a representative, for the measured product
of a grid. -/
def pointOf [M : World] [Arith M] [BandRules M]
    {p : Labels (fun j => (r (w j)).f) S.extra S.shared}
    [Finite (columns S.extra).E] [Finite (columns S.shared).E] {i : ★ ℕ} (g : p.Full u i c)
    {T : Register.State u (Shear.whole (fun j => (r (w j)).A) (fun j => (r (w j)).B)) i}
    (x : (Register.wire (Shear.whole (fun j => (r (w j)).A) (fun j => (r (w j)).B)) i).Register
      g.point.a)
    (hx : g.point.b.Rep x g.point.combined.point) (hT : g.point.combined = T) :
    FlagLimits.Point T :=
  ⟨g.point.a, g.point.t, g.point.b, g.point.combined.point, x, hx, hT⟩


/-- `Proof-ProbeGrids` §6: points measured on a sheet, whose measured products are represented by
transferred ordinary products, have one sampling whose representatives are these transfers. -/
theorem exists_sampling (p : Labels (fun j => (r (w j)).f) S.extra S.shared)
    (Q : GridInputs.Input sch) (a : ∀ i, Γ i → Display S) (z : ∀ i, WeightedSample (Γ i) n)
    (W : ∀ i, LocalScale (Q.engine i).arena) (rad : ℕ) (σ : ℕ → ℝ)
    (U : Ultrafilter (Active.Stage u v c)) (X : Points r w u v c)
    (prod : ∀ i, Γ i → (Q.engine i).arena (registerAt r w i).X)
    (hrep : ∀ j : Fin n, ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      ∀ [Finite (columns S.extra).E] [Finite (columns S.shared).E] (g : p.Full u q.i c)
        (y : RankProfiles.Data),
        OnGrid (fun i => a i ((z i).index j)) g y →
        g.OnSheet (Q.sheetAt W q.i) rad (Active.Stage.sample σ q.i) →
        ∀ e : Q.arenaAt q.i = g.a, g.point.b.Rep
          (cast (congrArg (fun a => (Register.wire _ q.i).Register a) e)
            (Q.pointAt (fun i => prod i ((z i).index j)) q.i)) g.point.combined.point)
    (hX : MeasuredPoints p Q a z W rad σ U X) :
    ∃ P : FlagLimits.Sampling (paired r z X).both U, ∀ q (hq : q ∈ P.domain) (j : Fin n),
      let : World := q.world
      ∃ e : Q.arenaAt q.i = (P.points q hq j).a, (P.points q hq j).t = rig ∧
        (P.points q hq j).x = cast (congrArg (fun a => (Register.wire _ q.i).Register a) e)
          (Q.pointAt (fun i => prod i ((z i).index j)) q.i) := by
  classical
  have hrep' := (Filter.eventually_all.2 hrep)
  refine ⟨⟨_, hX.and hrep', fun q hq j => ?_⟩, ?_⟩
  · let : World := q.world
    have h₁ := hq.1
    have fi : Finite (columns S.extra).E := h₁.choose
    have fj : Finite (columns S.shared).E := h₁.choose_spec.choose
    have h₂ := h₁.choose_spec.choose_spec j
    exact pointOf h₂.choose
      (cast (congrArg (fun a => (Register.wire _ q.i).Register a)
        h₂.choose_spec.choose_spec.2.1.2.choose)
        (Q.pointAt (fun i => prod i ((z i).index j)) q.i))
      (hq.2 j h₂.choose h₂.choose_spec.choose h₂.choose_spec.choose_spec.1
        h₂.choose_spec.choose_spec.2.1 h₂.choose_spec.choose_spec.2.1.2.choose)
      (by rw [← h₂.choose_spec.choose_spec.2.2]; rfl)
  · intro q hq j
    exact ⟨(hq.1.choose_spec.choose_spec j).choose_spec.choose_spec.2.1.2.choose, rfl, rfl⟩

omit [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B] in
/-- The real numbers `D` with `D = d / (T √(log u))` have squares `d ^ 2 / (T (T log u))`. -/
private theorem sq_div_sqrt (x T : ℝ) (k : ℕ) :
    (x / (T * √(Real.log k))) ^ 2 = x ^ 2 / (T * (T * Real.log k)) := by
  rw [div_pow, mul_pow, Real.sq_sqrt (Real.log_natCast_nonneg k)]
  ring

/-- `Proof-ProbeGrids` §6, for one reference: on a sampling whose representatives are transferred
ordinary products, a chart whose ray at the time `t` is a transferred ordinary reference reads the
anchor and the normalized squared distances from the products to the reference in every slot,
provided every chart of these steps has the anchor `anc` (`anchor_of_charts`). -/
theorem sees_of_rays (Q : GridInputs.Input sch) (z : ∀ i, WeightedSample (Γ i) n)
    (X : Points r w u v c) {U : Ultrafilter (Active.Stage u v c)}
    (hU : Tendsto Active.Stage.world U.toFilter World.good)
    (prod : ∀ i, Γ i → (Q.engine i).arena (registerAt r w i).X)
    (P : FlagLimits.Sampling (paired r z X).both U)
    (hP : ∀ q (hq : q ∈ P.domain) (j : Fin n), let : World := q.world
      ∃ e : Q.arenaAt q.i = (P.points q hq j).a, (P.points q hq j).t = rig ∧
        (P.points q hq j).x = cast (congrArg (fun a => (Register.wire _ q.i).Register a) e)
          (Q.pointAt (fun i => prod i ((z i).index j)) q.i))
    (e : Steps r) (R : ∀ i, (Q.engine i).arena (registerAt r w i).X) (anc : ℕ → ℝ)
    (hR : ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      ∃ F : FlagLimits.Charts (fun k => Register.both w (e.Y k)) e.n q,
        F.chain.ray (Q.arenaAt q.i) rig (FlagMetric.tick rig t) = Q.pointAt R q.i)
    (hA : ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      ∀ {a : ★ Arena} {tt : Temp} (_ : RegisterModel (sLog (Active.value u q.i)) a tt)
        (F : FlagLimits.Charts (fun k => Register.both w (e.Y k)) e.n q),
        (t : ℝ) ^ 2 * st (zoom (sLog (Active.value u q.i)) F.chain.speed) = q.read anc)
    {N : ℝ} (hfit : ∀ᶠ (q : Active.Stage u v c) in U.toFilter, Register.Fits (M := q.world) u
      (Shear.whole (fun j => (r (w j)).A) (fun j => (r (w j)).B)) q.i N)
    (D : ∀ i, Γ i → ℝ) {C : ℝ} (hC : ∀ᶠ i in indices hU, ∀ a, |D i a| ≤ C)
    (hD : ∀ j : Fin n, ∀ᶠ i in indices hU, D i ((z i).index j) =
      dist (prod i ((z i).index j)) (R i) / (ScaleCap.width * √(Real.log (u i))))
    (x : Active.Stage u v c → Fin n → FlagLimits.Part → ℝ)
    (hxa : ∀ q j, x q j .anchor = q.read anc)
    (hxd : ∀ q j, x q j .distance = q.read (fun i => D i ((z i).index j) ^ 2)) :
    Sees e P t x := by
  have hj (j : Fin n) : ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      Wire.Register.rd (Q.pointAt (fun i => prod i ((z i).index j)) q.i) (Q.pointAt R q.i) =
        Active.Stage.sample (fun i => dist (prod i ((z i).index j)) (R i)) q.i ∧
      Active.Stage.sample (fun i => dist (prod i ((z i).index j)) (R i)) q.i ^ 2 /
          (rig.width * (rig.width * sLog (Active.value u q.i))) =
        Active.Stage.sample (fun i => dist (prod i ((z i).index j)) (R i) ^ 2 /
          (ScaleCap.width * (ScaleCap.width * Real.log (u i)))) q.i ∧
      Limited (Active.Stage.sample (fun i => D i ((z i).index j) ^ 2) q.i) ∧
      Active.Stage.sample (fun i => dist (prod i ((z i).index j)) (R i) ^ 2 /
          (ScaleCap.width * (ScaleCap.width * Real.log (u i)))) q.i =
        Active.Stage.sample (fun i => D i ((z i).index j) ^ 2) q.i := by
    have hb : ∀ᶠ i in indices hU, |D i ((z i).index j) ^ 2| ≤ C ^ 2 := by
      filter_upwards [hC] with i hi
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi _) 2
    have hs : {i | dist (prod i ((z i).index j)) (R i) ^ 2 /
        (ScaleCap.width * (ScaleCap.width * Real.log (u i))) = D i ((z i).index j) ^ 2} ∈
        indices hU := by
      filter_upwards [hD j] with i hi
      rw [hi, sq_div_sqrt]
    filter_upwards [Stage.Evaluates.of_bound hU hb, (mem hU).mp hs,
      hU.eventually (sample_congr _ _), hU.eventually (rd_pointAt Q _ R),
      hU.eventually (sample_sq_div _ u)] with q h₁ h₂ h₃ h₄ h₅
    exact ⟨h₄ q.i, h₅ q.i, h₁.1, h₃ q.i h₂⟩
  unfold Sees FlagLimits.Sampling.Observes
  filter_upwards [P.large, hR, hA, hfit, hU.eventually FlagMetric.Rules.event,
    hU.eventually FlagMetric.Discard.event,
    Filter.eventually_all.2 hj] with q hq hRq hAq hf hr hk hjq
  let : World := q.world
  let : FlagMetric.Rules q.world := hr
  let : FlagMetric.Discard q.world := hk
  obtain ⟨F, hray⟩ := hRq
  refine ⟨hq, F, fun (j : Fin n) => ?_⟩
  have hcap := F.chain.cap_of_mass (P.points q hq j).b.huge.nonneg hf.1 hf.2 (le_of_eq F.count)
  funext k
  cases k
  · rw [ProbeReadings.square_anchor _ F hcap, hAq (P.points q hq j).b F]
    exact (hxa q j).symm
  · obtain ⟨e', ht, hx⟩ := hP q hq j
    apply (show Function.Injective (realEmbed : ℝ → ★ ℝ) from fun a b hab => by
      simpa only [st_map_real] using congrArg st hab)
    rw [ProbeReadings.realEmbed_square_distance _ F hcap t, ht, hx,
      ProbeReadings.ray_cast e' F.chain rig, hray, ProbeReadings.rd_cast e', (hjq j).1, zoom_apply,
      FlagMetric.area, Temp.unit]
    rw [(hjq j).2.1, (hjq j).2.2.2, trim_of_limited (hjq j).2.2.1]
    exact congrArg realEmbed (hxd q j).symm

end Measured

/-! ### The ordinary choices -/

/-- The cold anchor of the ordinary common register of a frame at the index `i`. -/
abbrev commonCold (f : Frame S h d) (Q : GridInputs.Input sch) (width ε : ℝ) (i : ℕ) :
    f.CommonAt Q width ε i :=
  Wire.Register.baseAnchor (Q.engine i).arena
    (registerAt (f.commonDiagram sch.scale width ε).r sch.scale i) ScaleCap.l

/-- The cold anchor of the ordinary arc register of a frame at the index `i`. -/
abbrev arcCold (f : Frame S h d) (Q : GridInputs.Input sch) (width ε : ℝ) (i : ℕ) :
    f.ArcAt Q width ε i :=
  Wire.Register.baseAnchor (Q.engine i).arena
    (registerAt (f.wires sch.scale width ε).a sch.scale i) ScaleCap.l

/-- The anchor recorded by the frame for the test `a` at the index `i`
(`SignalReadings.lifts`). -/
abbrev anchorAt (f : Frame S h d) (w : ℕ → ℕ) (width ε : ℝ) (t : ℕ) (a : Test) (i : ℕ) :
    ℝ :=
  RaySizes.cost ((f.presentation w width ε i).registers.reference a)
    (2 * ((f.presentation w width ε i).s + 4)) (w i) t

/-- `Proof-ProbeGrids` §5, items 1–4: the transferred common products represent the measured
common products (the field `Frame.LayerDistances.common_rep`). -/
def CommonReps (f : Frame S h d) (Q : GridInputs.Input sch) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) (width ε : ℝ) (σ : ℕ → ℝ)
    (common : ∀ i, f.Γ i → f.CommonAt Q width ε i) : Prop :=
  ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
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

/-- `Proof-ProbeGrids` §5, items 1–4: the transferred arc products represent the measured arc
products (the field `Frame.LayerDistances.arc_rep`). -/
def ArcReps (f : Frame S h d) (Q : GridInputs.Input sch) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) (width ε : ℝ) (σ : ℕ → ℝ)
    (arc : ∀ i, f.Γ i → f.ArcAt Q width ε i) : Prop :=
  ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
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

/-- `Proof-ProbeGrids` §5, item 5: at almost every stage, each of the five references is the ray at
the time `t` of restriction charts of its steps (the field `Frame.LayerDistances.rays`). -/
def RaysAt (f : Frame S h d) (Q : GridInputs.Input sch) (width ε : ℝ) (t : ℕ)
    (rayF rayE rayGraph : ∀ i, f.CommonAt Q width ε i)
    (rayV : ∀ i, Request h d → f.CommonAt Q width ε i) (rayH : ∀ i, f.ArcAt Q width ε i) :
    Prop :=
  ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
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

/-- The normalized log orders of the doubled restrictions of a flag are bounded by the order
exponent (`MeasuredFlags.Orders.total`). -/
theorem steps_bound {r : ℕ → Flags.Registers} [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
    (e : Steps r) {w : ℕ → ℕ} {l : Filter ℕ} {M : ℕ}
    (hO : MeasuredFlags.Orders (fun k => (r k).A) (fun k => (r k).B) w l M)
    (hu : ∀ᶠ j in l, u j = w j ^ 2) :
    ∀ᶠ j in l, ∀ m < e.n, |Real.log (Nat.card (Register.both w (e.Y m) j) : ℝ) /
      Real.log (u j)| ≤ M := by
  filter_upwards [hO.total hu] with j hj m _
  rw [abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))]
  refine le_trans (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective))
    (Real.log_natCast_nonneg _)) hj

/-- `Proof-ProbeGrids` §6 (around l. 124–130), for one reference of a frame: if the orders of its
steps match the levels of the recorded reference chain (and the chain is trivial beyond the steps),
then at almost every stage every chart of these steps has the recorded anchor. -/
theorem eventually_anchor (f : Frame S h d) (Q : GridInputs.Input sch)
    (hu : ∀ i, u i = sch.scale i ^ 2) {r : ℕ → Flags.Registers} [∀ k, Alphabet (r k).A]
    [∀ k, Alphabet (r k).B] (e : Steps r) (a : Test) {M : ℕ}
    (hO : MeasuredFlags.Orders (fun k => (r k).A) (fun k => (r k).B) sch.scale Q.Z.U M)
    (hstep : ∀ᶠ j in (Q.Z.U : Filter ℕ),
      e.n ≤ 2 * ((f.presentation sch.scale width ε j).s + 4) ∧
      (∀ l < e.n, Nat.card ((f.presentation sch.scale width ε j).registers.reference a (l + 1)) =
        Nat.card (e.Y l (sch.scale j))) ∧
      ∀ l, e.n ≤ l → l < 2 * ((f.presentation sch.scale width ε j).s + 4) →
        Nat.card ((f.presentation sch.scale width ε j).registers.reference a (l + 1)) = 1)
    {c : ℕ} (U : Ultrafilter (Active.Stage u v c))
    (hU : Tendsto Active.Stage.world U.toFilter World.good) (hl : indices hU = Q.Z.U) :
    ∀ᶠ q in U.toFilter, let : World := q.world
      ∀ {a' : ★ Arena} {tt : Temp} (_ : RegisterModel (sLog (Active.value u q.i)) a' tt)
        (F : FlagLimits.Charts (fun k => Register.both sch.scale (e.Y k)) e.n q),
        (t : ℝ) ^ 2 * st (zoom (sLog (Active.value u q.i)) F.chain.speed) =
          q.read (anchorAt f sch.scale width ε t a) := by
  refine anchor_of_charts hU _ e.n t _ (B := M) ?_ ?_
  · rw [hl]
    filter_upwards [hstep] with j hj
    rw [anchorAt, cost_steps _ hj.1 _ hj.2.1 hj.2.2, hu j]
    rfl
  · rw [hl]
    exact steps_bound e hO (.of_forall hu)

/-- `Proof-ProbeGrids` §6 (around l. 124–130, "the speed recursion on the doubled groups", with
the energy identity of `FrameEnergy` for `V ν` and the arc ingress for `H`): at almost every stage,
every chart of the steps of each of the five references has the anchor recorded by the frame. The
orders of the steps of `V ν` do not depend on `ν` (`sameOrders_atRequest`), and the `H` steps of
the arc register have the order of the common `H` by `Frame.ArcOrders`. -/
theorem eventually_anchors (f : Frame S h d) (Q : GridInputs.Input sch)
    (hu : ∀ i, u i = sch.scale i ^ 2) (hH : f.ArcOrders sch.scale width ε Q.Z.U) :
    let F : Bands := ⟨S.format width, S.format width⟩
    let K := f.wires sch.scale width ε
    MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U F.exponent →
    MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
      F.exponent →
    ∀ {c : ℕ} (U : Ultrafilter (Active.Stage u v c))
      (hU : Tendsto Active.Stage.world U.toFilter World.good), indices hU = Q.Z.U →
    ∀ᶠ q in U.toFilter, let : World := q.world
      ∀ {a' : ★ Arena} {tt : Temp} (_ : RegisterModel (sLog (Active.value u q.i)) a' tt),
      (∀ F : FlagLimits.Charts
          (fun k => Register.both sch.scale ((Steps.F (f.commonDiagram sch.scale width ε)).Y k))
          (Steps.F (f.commonDiagram sch.scale width ε)).n q,
        (t : ℝ) ^ 2 * st (zoom (sLog (Active.value u q.i)) F.chain.speed) =
          q.read (anchorAt f sch.scale width ε t .F)) ∧
      (∀ F : FlagLimits.Charts
          (fun k => Register.both sch.scale ((Steps.E (f.commonDiagram sch.scale width ε).r).Y k))
          (Steps.E (f.commonDiagram sch.scale width ε).r).n q,
        (t : ℝ) ^ 2 * st (zoom (sLog (Active.value u q.i)) F.chain.speed) =
          q.read (anchorAt f sch.scale width ε t .E)) ∧
      (∀ F : FlagLimits.Charts (fun k => Register.both sch.scale
            ((Steps.graph (f.commonDiagram sch.scale width ε).r).Y k))
          (Steps.graph (f.commonDiagram sch.scale width ε).r).n q,
        (t : ℝ) ^ 2 * st (zoom (sLog (Active.value u q.i)) F.chain.speed) =
          q.read (anchorAt f sch.scale width ε t .graph)) ∧
      (∀ ν : Request h d, ∀ F : FlagLimits.Charts
          (fun k => Register.both sch.scale ((Steps.V (f.commonDiagram sch.scale width ε) ν).Y k))
          (Steps.V (f.commonDiagram sch.scale width ε) ν).n q,
        (t : ℝ) ^ 2 * st (zoom (sLog (Active.value u q.i)) F.chain.speed) =
          q.read (anchorAt f sch.scale width ε t .V)) ∧
      ∀ F : FlagLimits.Charts
          (fun k => Register.both sch.scale ((Steps.H (f.wires sch.scale width ε).a).Y k))
          (Steps.H (f.wires sch.scale width ε).a).n q,
        (t : ℝ) ^ 2 * st (zoom (sLog (Active.value u q.i)) F.chain.speed) =
          q.read (anchorAt f sch.scale width ε t .H) := by
  intro F K hOm hOa c U hU hl
  have hs (j : ℕ) :
      (f.presentation sch.scale width ε j).s = (f.commonDiagram sch.scale width ε).s := rfl
  have hr (j : ℕ) : (f.presentation sch.scale width ε j).registers =
      (f.commonDiagram sch.scale width ε).r (sch.scale j) := rfl
  have hrs (j : ℕ) : ((f.commonDiagram sch.scale width ε).r (sch.scale j)).s =
      (f.commonDiagram sch.scale width ε).s := (f.commonDiagram sch.scale width ε).count _
  have hF := eventually_anchor (t := t) f Q hu (Steps.F (f.commonDiagram sch.scale width ε)) .F hOm
    (.of_forall fun j => by
      rw [hs, hr]
      refine ⟨by simp only [Steps.F]; omega, fun l _ => rfl, fun l hl _ => ?_⟩
      rw [Flags.Registers.reference, F_bot _ (by rw [hrs]; exact hl), AddSubgroup.card_bot])
    U hU hl
  have hone {S' : Ranks.Restrictions (fun k => ((f.commonDiagram sch.scale width ε).r k).AB)}
      (a : Test) (ha : ∀ j, Nat.card ((f.presentation sch.scale width ε j).registers.reference a
        1) = Nat.card (S' (sch.scale j)))
      (hb : ∀ j l, 1 ≤ l →
        (f.presentation sch.scale width ε j).registers.reference a (l + 1) = ⊥) :=
    eventually_anchor (t := t) f Q hu (Steps.one S') a hOm
      (.of_forall fun j => ⟨by simp only [Steps.one]; omega, fun l hl' => by
        obtain rfl : l = 0 := by simpa [Steps.one] using hl'
        exact ha j, fun l hl _ => by
        rw [hb j l (by simpa [Steps.one] using hl), AddSubgroup.card_bot]⟩) U hU hl
  have hE := hone (S' := fun k => ((f.commonDiagram sch.scale width ε).r k).E) .E (fun j => rfl)
    (fun j l hl => single_bot _ hl)
  have hG := hone (S' := fun k => ((f.commonDiagram sch.scale width ε).r k).graph) .graph
    (fun j => rfl) (fun j l hl => single_bot _ hl)
  have hV (ν : Request h d) := eventually_anchor (t := t) f Q hu
    (Steps.V (f.commonDiagram sch.scale width ε) ν) .V hOm
    (.of_forall fun j => by
      rw [hs, hr]
      refine ⟨by simp only [Steps.V]; omega, fun l _ => ?_, fun l hl _ => ?_⟩
      · exact diagram_card_V _ _ _ ν (l + 1)
      · rw [Flags.Registers.reference, V_bot _ (by rw [hrs]; exact hl), AddSubgroup.card_bot])
    U hU hl
  have hH' := eventually_anchor (t := t) f Q hu (Steps.H (f.wires sch.scale width ε).a) .H hOa
    (hH.mono fun j hj => ⟨by simp only [Steps.H, Steps.one]; omega, fun l hl' => by
      obtain rfl : l = 0 := by simpa [Steps.H, Steps.one] using hl'
      exact hj.symm, fun l hl _ => by
      rw [Flags.Registers.reference, single_bot _ (by simpa [Steps.H, Steps.one] using hl),
        AddSubgroup.card_bot]⟩) U hU hl
  filter_upwards [hF, hE, hG, Filter.eventually_all.2 hV, hH'] with q h₁ h₂ h₃ h₄ h₅
  intro _ _ _ b
  exact ⟨h₁ b, h₂ b, h₃ b, fun ν => h₄ ν b, h₅ b⟩


/-- A finite group and its characters have the same order. -/
theorem card_chars (W : Type) [AddCommGroup W] [Alphabet W] :
    Nat.card (DigitWindows.PairedData.ofW W).X = Nat.card W := by
  have : Finite W := Nat.finite_of_card_ne_zero (by
    obtain ⟨n, hn⟩ := Alphabet.card (X := W)
    rw [hn]; exact pow_ne_zero _ Digit.prime.ne_zero)
  exact Nat.card_congr (DigitWindows.finite_chars W).some.toEquiv

/-- `Proof-ProbeGrids` §6 (the size bound): under the order bounds, a point of the doubled register
between the caps of `ScaleCap` is within `ScaleCap.width √(M log (w_i ^ 2))` of the cold anchor
(`dist_anchor_sq_le`: the squared distance is at most `ScaleCap.width ^ 2` times the log order of
the register, and that log order is at most `M log (w_i ^ 2)` by `MeasuredFlags.Orders`). -/
theorem dist_cold_le_of_caps {r : ℕ → Flags.Registers} [∀ k, Alphabet (r k).A]
    [∀ k, Alphabet (r k).B] {w : ℕ → ℕ} {l : Filter ℕ} {M : ℕ} (A : ℕ → Arena)
    (hO : MeasuredFlags.Orders (fun k => (r k).A) (fun k => (r k).B) w l M) :
    ∀ᶠ i in l, ∀ x : A i (registerAt r w i).X, Arena.Caps ScaleCap.l ScaleCap.u x →
      dist x (Wire.Register.baseAnchor (A i) (registerAt r w i) ScaleCap.l) ≤
        ScaleCap.width * √M * √(Real.log ((w i ^ 2 : ℕ) : ℝ)) := by
  filter_upwards [hO] with i hi x hx
  have h₁ := dist_anchor_sq_le hx
  have hc : Nat.card (registerAt r w i).X =
      (Nat.card (r (w i)).A * Nat.card (r (w i)).B) ^ 2 := by
    rw [registerAt, card_chars, Shear.whole, Nat.card_prod, Nat.card_prod, sq]
  have hpos : 0 < Nat.card (registerAt r w i).X := by
    rw [card_chars]
    have : Finite (Shear.whole (fun j => (r (w j)).A) (fun j => (r (w j)).B) i) :=
      Nat.finite_of_card_ne_zero (by
        obtain ⟨n, hn⟩ := Alphabet.card
          (X := Shear.whole (fun j => (r (w j)).A) (fun j => (r (w j)).B) i)
        rw [hn]; exact pow_ne_zero _ Digit.prime.ne_zero)
    exact Nat.card_pos
  have hw : width (registerAt r w i).X ≤ M * Real.log ((w i ^ 2 : ℕ) : ℝ) := by
    unfold width
    rw [← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast hpos) ?_
    rw [hc]
    have : (Nat.card (r (w i)).A * Nat.card (r (w i)).B) ^ 2 ≤ (w i ^ 2) ^ M := by
      rw [← pow_mul, mul_comm 2 M, pow_mul]
      exact Nat.pow_le_pow_left hi 2
    exact_mod_cast this
  have hT : (0 : ℝ) ≤ ScaleCap.width := by
    rw [show ScaleCap.width = 1 / 2 by norm_num [ScaleCap,
      Therm.width]]
    norm_num
  rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg M), ← Real.sqrt_sq hT,
    ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.le_sqrt_of_sq_le (h₁.trans ?_)
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)

/-- `Proof-ProbeGrids` §5, items 1–4 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, and
the two-flag operation of §14, `trperiod.tex` 1173–1232. Assume that the active size is the height
(`hu`), that `G` is a marked layer of radius `N > P` (`hP`), that the displays of the good lifts
have markers and flag ranges at most `P` (`hr`), and that both bands hold the margin of `P` (`hc`,
`ha`).
Then there are ordinary paired products of the common and of the arc register at every lift, built
from the cells of the marked layer `G` (nearest dyadic markers, bases of the two flags, the cells of
`G` with `exp (-k_i ^ σ_i)`, products with the actual labels), such that
* their transfers represent the measured products of every grid measured on `G` up to radius
  `N - 1` at `σ^*` that reads the displays of an eventually good lift sequence (`CommonReps`,
  `ArcReps`, the fields `common_rep` and `arc_rep` of `Frame.LayerDistances`);
* eventually, at every good lift, they lie between the caps of `ScaleCap`.

The gauge of a measured grid and the nearest dyadic gauge differ by ratios of level zero
(`OnGrid.marker`, `Full.markers`, `BandSelector.regauge`, openai/math `Availability/Width.lean`
75–82), and the measurement reads only the square of radius `P` (`weigh_eq`,
`Availability/Measurement/Assignment.lean` 80–88).

The caps cost nothing: a representative is live, hence between the caps of its temperature
(`Wire.Register.Rep.caps`, the transfer of `Arena.Caps` at `ScaleCap`), and where no measured grid
is read the product may be replaced by the cold anchor, which lies between the caps
(`Arena.caps_anchor`). They give the size bound of §6 (`dist_cold_le_of_caps`).

This needs further decomposition. -/
theorem exists_products (f : Frame S h d) (Q : GridInputs.Input sch)
    (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) {P : ℕ} (hP : P + 1 ≤ N) (hr : f.Ranged P Q.Z.U)
    (hc : f.common.Room sch.scale u P Q.Z.U) (ha : f.arc.Room sch.scale u P Q.Z.U)
    (σ : ℕ → ℝ) :
    ∃ (common : ∀ i, f.Γ i → f.CommonAt Q width ε i) (arc : ∀ i, f.Γ i → f.ArcAt Q width ε i),
      CommonReps f Q G width ε σ common ∧ ArcReps f Q G width ε σ arc ∧
      ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a ∈ f.good i,
        Arena.Caps ScaleCap.l ScaleCap.u (common i a) ∧
        Arena.Caps ScaleCap.l ScaleCap.u (arc i a) := by
  obtain ⟨pc, hpc⟩ := ProbeProducts.exists_reps f.common width ε Q hu G hP f.good f.mainFlags
    (hr.marker.mono fun i hi a ha x => (hi a ha x).1)
    (hr.flags.mono fun i hi a ha => ⟨(hi a ha).1, (hi a ha).2.1⟩) hc σ
  obtain ⟨pa, hpa⟩ := ProbeProducts.exists_reps f.arc width ε Q hu G hP f.good f.arcFlags
    (hr.marker.mono fun i hi a ha x => (hi a ha x).2)
    (hr.flags.mono fun i hi a ha => ⟨(hi a ha).2.2.1, (hi a ha).2.2.2⟩) ha σ
  exact ⟨ProbeProducts.capped _ _ Q pc, ProbeProducts.capped _ _ Q pa,
    ProbeProducts.reps_capped _ _ Q G σ _ _ pc hpc, ProbeProducts.reps_capped _ _ Q G σ _ _ pa hpa,
    .of_forall fun i a _ => ⟨ProbeProducts.caps_capped _ _ Q pc i a,
      ProbeProducts.caps_capped _ _ Q pa i a⟩⟩

/-- The ordinary point comes from a restriction chart at the prescribed
depth and time, before passing to an ultrafilter. -/
def AtDepth {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X] (n t : ℕ) (x : A X) : Prop :=
  ∃ q : FlagMetric.RayCharts X, q.depth = n ∧
    q.ray A ScaleCap.l (t * ScaleCap.width) = x

/-- The expression for this particular reference has the same form
for every choice of the successive quotient charts at this depth. -/
theorem AtDepth.realize {A : Arena} {X : Type} [Alphabet X] [AddCommGroup X] {n : ℕ} {x : A X}
    (hx : AtDepth n t x) (G : Glow A) {J : ℝ} (hJ : 0 ≤ ScaleCap.l + J) :
    ∃ b : SeedExpr X,
      b.form = FlagMetric.RayCharts.form (ScaleCap.l + J) (t * ScaleCap.width) n ∧
      b.eval G = HodgeBounds.thaw G J x ∧ ∃ u, Arena.Caps ScaleCap.l u x := by
  obtain ⟨q, rfl, rfl⟩ := hx
  have hs : 0 ≤ (t : ℝ) * ScaleCap.width := by rw [rig_width]; positivity
  exact ⟨_, q.expr_form _ _, q.eval_thaw G hJ hs, q.caps_ray G _ hs⟩

/-- Retain the actual ordinary rays for the distance comparison of
the finite complex sources, including all the requests `V ν`. -/
def OrdinaryRays (f : Frame S h d) (Q : GridInputs.Input sch) (width ε : ℝ) (t : ℕ)
    (rayF rayE rayGraph : ∀ i, f.CommonAt Q width ε i)
    (rayV : ∀ i, Request h d → f.CommonAt Q width ε i) (rayH : ∀ i, f.ArcAt Q width ε i) :
    Prop :=
  let D := f.commonDiagram sch.scale width ε
  let K := f.wires sch.scale width ε
  ∀ i, AtDepth (Steps.F D).n t (rayF i) ∧ AtDepth (Steps.E D.r).n t (rayE i) ∧
    AtDepth (Steps.graph D.r).n t (rayGraph i) ∧
    (∀ ν, AtDepth (Steps.V D ν).n t (rayV i ν)) ∧ AtDepth (Steps.H K.a).n t (rayH i)

/-- `Proof-ProbeGrids` §5, item 5 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, with
the reference rays of `pometric.tex` 176–218. Assume the order bounds of `Frame.Samples` for both
registers. Then there are ordinary references for `F`, `E`, the graph, every `V ν` and `H`, the rays
at the time `t` of ordinary successive restriction charts on the doubled groups (cold anchor,
increments `T t`, the complementary cold factor at every step), such that
* their transfers are the rays of transferred charts of the steps (`RaysAt`, the field `rays` of
  `Frame.LayerDistances`: the finite induction of `FlagLimits.cuts`, with these charts in place of
  the existential choices);
* eventually they are within `C √(log height)` of the cold anchor.

The bound is that of a ray: its squared distance to the cold anchor is `(T t) ^ 2` times the speed
of its chart (`FlagMetric.Chain.distance`, `Chain.start`), and the speed normalized by the
logarithmic scale is `∑ (2 l + 1) log |Y_l| / log u` (`zoom_speed`), at most `n ^ 2` times the order
exponent by `MeasuredFlags.Orders` (`steps_bound`), with `log u = log height`. Rays leave the
caps for `t > 1`, so this bound does not follow from `dist_cold_le_of_caps`.

The proof (`ProbeRays.lean`) takes ordinary kernel charts at every index (`frame_rays`) and bounds
the distance step by step instead of through the speed: every step moves the ray by at most
`t * ScaleCap.width` times the square root of a width (`dist_attach_shift_le`, `width_both_le`). -/
theorem exists_rays_at_speed (f : Frame S h d) (Q : GridInputs.Input sch) :
    let F : Bands := ⟨S.format width, S.format width⟩
    let K := f.wires sch.scale width ε
    MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U F.exponent →
    MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
      F.exponent →
    ∃ (rayF rayE rayGraph : ∀ i, f.CommonAt Q width ε i)
      (rayV : ∀ i, Request h d → f.CommonAt Q width ε i) (rayH : ∀ i, f.ArcAt Q width ε i),
      OrdinaryRays f Q width ε t rayF rayE rayGraph rayV rayH ∧
      RaysAt f Q width ε t rayF rayE rayGraph rayV rayH ∧
      let C := raySpeed S width ε t
      ∀ᶠ i in (Q.Z.U : Filter ℕ),
        dist (rayF i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        dist (rayE i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        dist (rayGraph i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        (∀ ν, dist (rayV i ν) (commonCold f Q width ε i) ≤
          C * √(Real.log (Q.Z.K.height i))) ∧
        dist (rayH i) (arcCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) := by
  intro F K hOm hOa
  let D := f.commonDiagram sch.scale width ε
  have hr (e : Steps D.r) := frame_rays_with_charts _ (both_antitone e sch.scale) e.pos Q.engine t
  obtain ⟨rF, hF, cF, hF'⟩ := hr (Steps.F D)
  obtain ⟨rE, hE, cE, hE'⟩ := hr (Steps.E D.r)
  obtain ⟨rG, hG, cG, hG'⟩ := hr (Steps.graph D.r)
  choose rV hV cV hV' using fun ν : Request h d => hr (Steps.V D ν)
  obtain ⟨rH, hH, cH, hH'⟩ := frame_rays_with_charts _ (both_antitone (Steps.H K.a) sch.scale)
    (Steps.H K.a).pos Q.engine t
  refine ⟨rF, rE, rG, fun i ν => rV ν i, rH, ?_, ?_, ?_⟩
  · exact fun i => ⟨cF i, cE i, cG i, fun ν => cV ν i, cH i⟩
  · intro u v hu c U hU hl _
    filter_upwards [hF' hU, hE' hU, hG' hU, Filter.eventually_all.2 fun ν => hV' ν hU, hH' hU]
      with q h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  · have hσ : 0 ≤ (t : ℝ) * ScaleCap.width :=
      mul_nonneg (Nat.cast_nonneg t) (by rw [rig_width]; norm_num)
    dsimp only [raySpeed]
    filter_upwards [width_both_le hOm, width_both_le hOa] with i hm ha
    have hh : (Q.Z.fuel i).k = ((sch.scale i ^ 2 : ℕ) : ℝ) := Q.height i
    rw [hh]
    have hM : (0 : ℝ) ≤ F.exponent := Nat.cast_nonneg _
    have hle (n : ℕ) (hn : n ≤ D.s + 4) : (n : ℝ) ≤ (D.s + 4 : ℕ) := by exact_mod_cast hn
    refine ⟨dist_le_of_width (hF i) (Nat.cast_nonneg _) (hle _ (by simp [Steps.F])) hσ hm hM,
      dist_le_of_width (hE i) (Nat.cast_nonneg _) (hle _ (by simp [Steps.E, Steps.one])) hσ hm hM,
      dist_le_of_width (hG i) (Nat.cast_nonneg _)
        (hle _ (by simp [Steps.graph, Steps.one])) hσ hm hM,
      fun ν => dist_le_of_width (hV ν i) (Nat.cast_nonneg _) (hle _ (by simp [Steps.V])) hσ hm hM,
      dist_le_of_width (hH i) (Nat.cast_nonneg _)
        (hle _ (by simp [Steps.H, Steps.one])) hσ ha hM⟩

/-- The ordinary rays with their charts, transfer and a common size bound. -/
theorem exists_rays_with_charts (f : Frame S h d) (Q : GridInputs.Input sch) :
    let F : Bands := ⟨S.format width, S.format width⟩
    let K := f.wires sch.scale width ε
    MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U F.exponent →
    MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
      F.exponent →
    ∃ (rayF rayE rayGraph : ∀ i, f.CommonAt Q width ε i)
      (rayV : ∀ i, Request h d → f.CommonAt Q width ε i) (rayH : ∀ i, f.ArcAt Q width ε i),
      OrdinaryRays f Q width ε t rayF rayE rayGraph rayV rayH ∧
      RaysAt f Q width ε t rayF rayE rayGraph rayV rayH ∧
      ∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ),
        dist (rayF i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        dist (rayE i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        dist (rayGraph i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        (∀ ν, dist (rayV i ν) (commonCold f Q width ε i) ≤
          C * √(Real.log (Q.Z.K.height i))) ∧
        dist (rayH i) (arcCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) := by
  intro F K hOm hOa
  obtain ⟨rF, rE, rG, rV, rH, ho, hr, hb⟩ := exists_rays_at_speed (t := t) f Q hOm hOa
  exact ⟨rF, rE, rG, rV, rH, ho, hr, raySpeed S width ε t, hb⟩

/-- The ordinary choices with their transferred rays and size bounds. -/
theorem exists_rays (f : Frame S h d) (Q : GridInputs.Input sch) :
    let F : Bands := ⟨S.format width, S.format width⟩
    let K := f.wires sch.scale width ε
    MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U F.exponent →
    MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
      F.exponent →
    ∃ (rayF rayE rayGraph : ∀ i, f.CommonAt Q width ε i)
      (rayV : ∀ i, Request h d → f.CommonAt Q width ε i) (rayH : ∀ i, f.ArcAt Q width ε i),
      RaysAt f Q width ε t rayF rayE rayGraph rayV rayH ∧
      ∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ),
        dist (rayF i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        dist (rayE i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        dist (rayGraph i) (commonCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) ∧
        (∀ ν, dist (rayV i ν) (commonCold f Q width ε i) ≤
          C * √(Real.log (Q.Z.K.height i))) ∧
        dist (rayH i) (arcCold f Q width ε i) ≤ C * √(Real.log (Q.Z.K.height i)) := by
  intro F K hOm hOa
  obtain ⟨rF, rE, rG, rV, rH, _, hR, hC⟩ := exists_rays_with_charts (t := t) f Q hOm hOa
  exact ⟨rF, rE, rG, rV, rH, hR, hC⟩

/-- At a good lift, a distance of the layer is the distance of the ordinary products to the
reference, in units of the cap width times `√(log u)`. -/
private theorem distance_eq (f : Frame S h d) (Q : GridInputs.Input sch)
    (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates} {G : GridInputs.Layer Q N vr}
    {σ : ℕ → ℝ} (L : f.LayerDistances Q G width ε σ t) {i : ℕ} {a : f.Γ i} (ha : a ∈ f.good i)
    (j : Reference h d) :
    L.distance i a j = (match j with
      | .H => dist (L.arc i a) (L.rayH i)
      | .F => dist (L.common i a) (L.rayF i)
      | .E => dist (L.common i a) (L.rayE i)
      | .graph => dist (L.common i a) (L.rayGraph i)
      | .V ν => dist (L.common i a) (L.rayV i ν)) /
      (ScaleCap.width * √(Real.log (u i))) := by
  unfold Frame.LayerDistances.distance
  rw [Q.height i, hu i]
  simp only [ha, ↓reduceIte, Nat.cast_pow]

/-- `Proof-ProbeGrids` §6 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, with the
readings of `trwindow.tex` 118–133: if the arc register has the order of the common `H` and the
distances of the layer are eventually bounded, the frame with these distances has probes for all
points measured on the layer, in every slot including the slots of weight zero. One sampling of
each register uses the transferred products as representatives (`Frame.LayerDistances.common_rep`,
`Frame.LayerDistances.arc_rep`), one chart per reference (`Frame.LayerDistances.rays`) serves all
slots, and its anchor is the recorded one (`eventually_anchors`). -/
theorem probes_of_rays (f : Frame S h d) (Q : GridInputs.Input sch)
    (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr)
    (σ : ℕ → ℝ) (L : f.LayerDistances Q G width ε σ t)
    (hH : f.ArcOrders sch.scale width ε Q.Z.U) {C : ℝ}
    (hC : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ≤ C) :
    let F : Bands := ⟨S.format width, S.format width⟩
    let K := f.wires sch.scale width ε
    MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U F.exponent →
    MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
      F.exponent →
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
  intro F K hOm hOa c U hU hl hz z hgood X Y hX hY
  have hu' : ∀ᶠ j in (Q.Z.U : Filter ℕ), u j = sch.scale j ^ 2 := .of_forall hu
  obtain ⟨Nm, hNm⟩ := Register.fits hU (C := F.exponent) (by rw [hl]; exact hOm.total hu')
  obtain ⟨Na, hNa⟩ := Register.fits hU (C := F.exponent) (by rw [hl]; exact hOa.total hu')
  have hgood' (j : Fin (Fintype.card (MeasuredFlags.Coordinates h d) + 1)) :
      ∀ᶠ i in (Q.Z.U : Filter ℕ), (z i).index j ∈ f.good i :=
    hgood.mono fun i hi => hi j
  obtain ⟨Pm, hPm⟩ := exists_sampling K.b Q f.mainFlags z G.sheet (N - 1) σ U X L.common
    (fun j => L.common_rep hu U hU hl hz (fun i => (z i).index j) (hgood' j)) hX
  obtain ⟨Pa, hPa⟩ := exists_sampling K.e Q f.arcFlags z G.sheet (N - 1) σ U Y L.arc
    (fun j => L.arc_rep hu U hU hl hz (fun i => (z i).index j) (hgood' j)) hY
  have hR := L.rays hu U hU hl hz
  have hA := eventually_anchors (t := t) f Q hu hH hOm hOa U hU hl
  have hCd (j : Reference h d) : ∀ᶠ i in indices hU, ∀ a, |L.distance i a j| ≤ C := by
    rw [hl]
    filter_upwards [hC] with i hi a
    rw [abs_of_nonneg (L.distance_nonneg i a j)]
    exact hi a j
  have hxd (j : Reference h d) (q : Active.Stage u v c) k :
      slots z ((f.withDistances L.distance).lifts sch.scale width ε t).x q k (j, .distance) =
        q.read (fun i => L.distance i ((z i).index k) j ^ 2) := by
    unfold slots
    congr 1
    funext i
    exact congrArg (· ^ 2) (L.withDistances_distance i ((z i).index k) j)
  refine ⟨⟨Pm, Pa, ?_, ?_, ?_, ?_, fun ν => ?_⟩⟩
  · exact sees_of_rays Q z Y hU L.arc Pa hPa _ L.rayH _
      ((hR.mono fun q hq => hq.2.2.2.2))
      (hA.mono fun q hq {_ _} b => (hq b).2.2.2.2) hNa _ (hCd .H) (fun k => by
        rw [hl]
        filter_upwards [hgood' k] with i hi
        exact distance_eq f Q hu L hi .H) _ (fun _ _ => rfl) (hxd .H)
  · exact sees_of_rays Q z X hU L.common Pm hPm _ L.rayF _
      ((hR.mono fun q hq => hq.1))
      (hA.mono fun q hq {_ _} b => (hq b).1) hNm _ (hCd .F) (fun k => by
        rw [hl]
        filter_upwards [hgood' k] with i hi
        exact distance_eq f Q hu L hi .F) _ (fun _ _ => rfl) (hxd .F)
  · exact sees_of_rays Q z X hU L.common Pm hPm _ L.rayE _
      ((hR.mono fun q hq => hq.2.1))
      (hA.mono fun q hq {_ _} b => (hq b).2.1) hNm _ (hCd .E) (fun k => by
        rw [hl]
        filter_upwards [hgood' k] with i hi
        exact distance_eq f Q hu L hi .E) _ (fun _ _ => rfl) (hxd .E)
  · exact sees_of_rays Q z X hU L.common Pm hPm _ L.rayGraph _
      ((hR.mono fun q hq => hq.2.2.1))
      (hA.mono fun q hq {_ _} b => (hq b).2.2.1) hNm _ (hCd .graph) (fun k => by
        rw [hl]
        filter_upwards [hgood' k] with i hi
        exact distance_eq f Q hu L hi .graph) _ (fun _ _ => rfl)
      (hxd .graph)
  · exact sees_of_rays Q z X hU L.common Pm hPm _ (fun i => L.rayV i ν) _
      ((hR.mono fun q hq => hq.2.2.2.1 ν))
      (hA.mono fun q hq {_ _} b => (hq b).2.2.2.1 ν) hNm _ (hCd (.V ν)) (fun k => by
        rw [hl]
        filter_upwards [hgood' k] with i hi
        exact distance_eq f Q hu L hi (.V ν)) _ (fun _ _ => rfl)
      (hxd (.V ν))

/-- A quantity at most `K s` divided by `T s` is at most `max 0 (K / T)`, for `T > 0`, `s ≥ 0`. -/
theorem div_le_max {y K T s : ℝ} (hT : 0 < T) (hs : 0 ≤ s) (h : y ≤ K * s) :
    y / (T * s) ≤ max 0 (K / T) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  · refine le_max_of_le_right ?_
    calc y / (T * s) ≤ K * s / (T * s) := div_le_div_of_nonneg_right h (by positivity)
      _ = K / T := by rw [mul_div_mul_right _ _ hs.ne']

end ProbeReadings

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

The proof builds `L` from `ProbeReadings.exists_products` (§5, items 1–4: products between the
caps) and `ProbeReadings.exists_rays` (§5, item 5: rays with the size bound), bounds its distances
by the triangle inequality through the cold anchors (`ProbeReadings.dist_cold_le_of_caps` for the
products), and reads the probes by `ProbeReadings.probes_of_rays`, whose anchors are computed from
the steps (`ProbeReadings.eventually_anchors`). -/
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
  intro F K hOm hOa
  obtain ⟨common, arc, hcom, harc, hcaps⟩ :=
    ProbeReadings.exists_products (width := width) (ε := ε) f Q hu G hP hr hc ha σ
  obtain ⟨rF, rE, rG, rV, rH, hR, C₂, hC₂⟩ := ProbeReadings.exists_rays (t := t) f Q hOm hOa
  let L : f.LayerDistances Q G width ε σ t :=
    { common := common
      arc := arc
      rayF := rF
      rayE := rE
      rayGraph := rG
      rayV := rV
      rayH := rH
      common_rep := hcom
      arc_rep := harc
      rays := hR }
  let C₁ := ScaleCap.width * √(F.exponent : ℝ)
  have hC₁ : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a ∈ f.good i,
      dist (common i a) (ProbeReadings.commonCold f Q width ε i) ≤
        C₁ * √(Real.log (Q.Z.K.height i)) ∧
      dist (arc i a) (ProbeReadings.arcCold f Q width ε i) ≤
        C₁ * √(Real.log (Q.Z.K.height i)) := by
    refine (hcaps.and ((ProbeReadings.dist_cold_le_of_caps (fun i => (Q.engine i).arena) hOm).and
      (ProbeReadings.dist_cold_le_of_caps (fun i => (Q.engine i).arena) hOa))).mono
      fun i ⟨hi, hm, ha'⟩ a hg => ?_
    rw [Q.height i]
    exact ⟨hm _ (hi a hg).1, ha' _ (hi a hg).2⟩
  have hT : (0 : ℝ) < ScaleCap.width := by rw [rig_width]; norm_num
  have hbound : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j,
      L.distance i a j ≤ max 0 ((C₁ + C₂) / ScaleCap.width) := by
    filter_upwards [hC₁, hC₂] with i h₁ h₂ a j
    unfold Frame.LayerDistances.distance
    split_ifs with hg
    · have hs := Real.sqrt_nonneg (Real.log (Q.Z.K.height i))
      have hc₁ := (h₁ a hg).1
      have ha₁ := (h₁ a hg).2
      refine ProbeReadings.div_le_max hT hs ?_
      cases j with
      | H =>
        linarith [dist_triangle_right (L.arc i a) (L.rayH i) (ProbeReadings.arcCold f Q width ε i),
          h₂.2.2.2.2]
      | F =>
        linarith [dist_triangle_right (L.common i a) (L.rayF i)
          (ProbeReadings.commonCold f Q width ε i), h₂.1]
      | E =>
        linarith [dist_triangle_right (L.common i a) (L.rayE i)
          (ProbeReadings.commonCold f Q width ε i), h₂.2.1]
      | graph =>
        linarith [dist_triangle_right (L.common i a) (L.rayGraph i)
          (ProbeReadings.commonCold f Q width ε i), h₂.2.2.1]
      | V ν =>
        linarith [dist_triangle_right (L.common i a) (L.rayV i ν)
          (ProbeReadings.commonCold f Q width ε i), h₂.2.2.2.1 ν]
    · exact le_max_left _ _
  exact ⟨L, ⟨_, hbound⟩, ProbeReadings.probes_of_rays f Q hu G σ L hH hbound hOm hOa⟩

end JointPlan

end
end SectionConjecture.LogBound
