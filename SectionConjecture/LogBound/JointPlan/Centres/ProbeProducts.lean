import SectionConjecture.LogBound.JointPlan.Centres.Profiles
import SectionConjecture.LogBound.JointPlan.Centres.ProbePairing
import SectionConjecture.LogBound.JointPlan.Centres.ProbeReadings
import SectionConjecture.LogBound.JointPlan.Centres.ProbeState
import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids

/-!
# The ordinary paired products of one marked family

`Proof-ProbeGrids` §5, items 1–4 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, and the
two-flag operation of §14, `trperiod.tex` 1173–1232. The construction of §5 is the same for the
common and for the arc register: "at each ordinary lift do the following for the appropriate common
or arc register". This file states it once, for one marked family `a` and one family of displays,
and enforces the caps of `ScaleCap` on any system of representing products.

The statements spell out `GridInputs.Input.pointAt` and `ScalarCopy.Labels.Full.OnSheet` of
`Readings.lean`, which imports this file.

* `ProbeProducts.Reps`: the transfers of ordinary products represent the measured products of the
  grids that read the displays of an eventually good lift sequence and are measured on the layer;
* `ProbeProducts.capped`, `ProbeProducts.reps_capped`, `ProbeProducts.caps_capped`: replacing
  every value outside the caps by the cold anchor keeps the representation and gives the caps;
* `ProbeProducts.LongReps`, `ProbeProducts.ShortReps`: the transfers of ordinary band points
  represent the measurements of the full list and of the scalar sublist of these grids;
* `ProbeProducts.longPoint`, `ProbeProducts.shortPoint`, `ProbeProducts.rep_long`,
  `ProbeProducts.rep_short`: the ordinary band points (`ProbeState.probe`) and what their transfers
  represent;
* `ProbeProducts.exists_long`, `ProbeProducts.exists_short`: §5, items 1–3, for the two lists;
* `ProbeProducts.exists_reps`: §5, items 1–4, for one family, from items 1–3 for the two lists and
  the relabeled product of item 4 (`ProbePairing.rep_product_cast`).
-/

namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags ScalarCopy ScalarCopy.Labels
open FlagInterpolation (Fits)
open Centres

attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {S : MarkedWires.Shape} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}

/-- The doubled register of the family `a` with `s` cuts at the index `i` of the schedule, as an
ordinary wire (`Centres.registerAt` of `(a.diagram s).r`). -/
abbrev wireAt (a : MarkedWires.Family S h d) (s : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    DigitWindows.PairedData :=
  DigitWindows.PairedData.ofW
    (Shear.whole (fun j => ((a.diagram s).r (w j)).A) (fun j => ((a.diagram s).r (w j)).B) i)

/-- The transfer of an ordinary point of the doubled register, at an internal index
(`GridInputs.Input.pointAt`). -/
def pointAt [M : World] (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch)
    (x : ∀ i, (Q.engine i).arena (wireAt a s sch.scale i).X) (i : ★ ℕ) :
    (Register.wire (Shear.whole (fun j => ((a.diagram s).r (sch.scale j)).A)
      (fun j => ((a.diagram s).r (sch.scale j)).B)) i).Register (Q.arenaAt i) :=
  ☆(x i)

/-- `Proof-ProbeGrids` §5, items 1–4: the transfers of the ordinary products `prod` represent the
measured products (`Shear.Two.combined`) of every grid of the labels of `a` that reads the displays
`disp` of an eventually good lift sequence (`OnGrid`) and is measured on the sheet of the layer `G`
up to radius `N - 1` at `σ^*` (`ScalarCopy.Labels.Full.OnSheet`). For the common family with the
main displays this is `ProbeReadings.CommonReps`, for the arc family with the arc displays
`ProbeReadings.ArcReps`. -/
def Reps (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) {N : ℕ}
    {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) (σ : ℕ → ℝ) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (prod : ∀ i, Γ i → (Q.engine i).arena (wireAt a s sch.scale i).X) : Prop :=
  ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
    (U : Ultrafilter (Active.Stage u v c)) (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U → ∀ l : ∀ i, Γ i,
    (∀ᶠ i in (Q.Z.U : Filter ℕ), l i ∈ good i) →
    ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      ∀ [Finite (columns S.extra).E] [Finite (columns S.shared).E]
        (g : Labels.Full (I := S.extra) (J := S.shared) (a.labels s sch.scale) u q.i c)
        (y : RankProfiles.Data),
        OnGrid (fun i => disp i (l i)) g y →
        (g.β = Active.Stage.sample σ q.i ∧ ∃ e : Q.arenaAt q.i = g.a, ∀ j, Grid.In (N - 1) j →
          g.m.Sound (I := Unit) (cellAt (e ▸ Q.sheetAt G.sheet q.i) j) (g.m.node j)) →
        ∀ e : Q.arenaAt q.i = g.a, g.point.b.Rep
          (cast (congrArg (fun a => (Register.wire _ q.i).Register a) e)
            (pointAt a s Q (fun i => prod i (l i)) q.i)) g.point.combined.point

/-! ### The caps -/

section Caps

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Classical in
/-- The products with every value outside the caps of `ScaleCap` replaced by the cold anchor. -/
def capped (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) {Γ : ℕ → Type}
    (prod : ∀ i, Γ i → (Q.engine i).arena (wireAt a s sch.scale i).X) :
    ∀ i, Γ i → (Q.engine i).arena (wireAt a s sch.scale i).X := fun i x =>
  if Arena.Caps ScaleCap.l ScaleCap.u (prod i x) then prod i x
  else Wire.Register.baseAnchor (Q.engine i).arena (wireAt a s sch.scale i) ScaleCap.l

/-- The capped products lie between the caps. -/
theorem caps_capped (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch)
    {Γ : ℕ → Type} (prod : ∀ i, Γ i → (Q.engine i).arena (wireAt a s sch.scale i).X) (i : ℕ)
    (x : Γ i) : Arena.Caps ScaleCap.l ScaleCap.u (capped a s Q prod i x) := by
  unfold capped
  split_ifs with hx
  · exact hx
  · exact Arena.caps_anchor _ le_rfl (by norm_num [ScaleCap])

/-- Two ordinary points agree at an internal index that tests their agreement. -/
theorem pointAt_congr (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch)
    (x y : ∀ i, (Q.engine i).arena (wireAt a s sch.scale i).X) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {j | x j = y j} i → pointAt a s Q x i = pointAt a s Q y i := by
  eventually M =>
  intro i hi
  unfold test at hi
  unfold pointAt
  transfer +merge [hi]
  exact hi

/-- An ordinary point outside the caps at every tested index has a transfer outside the caps of
`rig`. -/
theorem not_caps (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch)
    (x : ∀ i, (Q.engine i).arena (wireAt a s sch.scale i).X) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {j | ¬ Arena.Caps ScaleCap.l ScaleCap.u (x j)} i →
      ¬ (pointAt a s Q x i).Caps rig := by
  eventually M =>
  intro i hi
  unfold test at hi
  unfold pointAt Wire.Register.Caps rig
  transfer +merge [hi]
  exact hi

/-- A cast along an equality of arenas keeps the caps. -/
theorem caps_cast [M : World] {B : Wire} {a a' : ★ Arena} (e : a = a') (x : B.Register a)
    (t : Temp) : (cast (congrArg (fun a => B.Register a) e) x).Caps t ↔ x.Caps t := by
  subst e
  rfl

/-- `Proof-ProbeGrids` §5, the caps: replacing the values outside the caps by the cold anchor keeps
the representation. At a stage where a representation is required the transfer is live, hence
between the caps of `rig` (`RegisterModel.Rep.caps`), so the ordinary value was between the caps
and was not replaced. -/
theorem reps_capped (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) {N : ℕ}
    {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) (σ : ℕ → ℝ) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (prod : ∀ i, Γ i → (Q.engine i).arena (wireAt a s sch.scale i).X)
    (h : Reps a s Q G σ good disp prod) : Reps a s Q G σ good disp (capped a s Q prod) := by
  intro u v hu c U hU hl hz l hgood
  have hS := Ultrafilter.em (Q.Z.U) {j | Arena.Caps ScaleCap.l ScaleCap.u (prod j (l j))}
  rcases hS with hS | hS
  · have hS' : {j | capped a s Q prod j (l j) = prod j (l j)} ∈ indices hU := by
      rw [hl]
      filter_upwards [hS] with j hj
      have hj' : Arena.Caps ScaleCap.l ScaleCap.u (prod j (l j)) := hj
      show capped a s Q prod j (l j) = prod j (l j)
      simp [capped, hj']
    filter_upwards [h hu U hU hl hz l hgood, (mem hU).mp hS',
      hU.eventually (pointAt_congr a s Q (fun j => capped a s Q prod j (l j))
        (fun j => prod j (l j)))] with q hq ht hc
    intro _ _ _ g y hg hs e
    rw [hc q.i ht]
    exact hq g y hg hs e
  · have hS' : {j | ¬ Arena.Caps ScaleCap.l ScaleCap.u (prod j (l j))} ∈ indices hU := by
      rw [hl]
      exact hS
    filter_upwards [(mem hU).mp hS', hU.eventually (not_caps a s Q (fun j => prod j (l j))),
      h hu U hU hl hz l hgood] with q ht hn hq
    intro _ _ _ g y hg hs e
    exfalso
    have hr := hq g y hg hs e
    exact hn q.i ht ((caps_cast e _ rig).1 hr.caps)

end Caps

/-! ### The two measured lists -/

/-- The ordinary band wire of the labels of the family `a` with `s` cuts at the index `i` of the
schedule, on the coordinates `K` (`Grid.Band.wire` of `ScalarCopy.Labels.band`). -/
abbrev bandWireAt (a : MarkedWires.Family S h d) (s : ℕ) (K : Groups.FI) (i : ℕ) :
    DigitWindows.PairedData :=
  Band.regionWire ((a.labels s sch.scale).region i) K

/-- The transfer of an ordinary band point of the full list, at an internal index. -/
def longAt [M : World] (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch)
    (x : ∀ i, (Q.engine i).arena
      (bandWireAt (sch := sch) a s (Groups.FI.of (S.extra.α ⊕ S.shared.α)) i).X) (i : ★ ℕ) :
    (((a.labels s sch.scale).band i).wire
      ((columns S.extra).sum (columns S.shared))).Register (Q.arenaAt i) :=
  ☆(x i)

/-- The transfer of an ordinary band point of the scalar sublist, at an internal index. -/
def shortAt [M : World] (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch)
    (x : ∀ i, (Q.engine i).arena (bandWireAt (sch := sch) a s S.shared i).X) (i : ★ ℕ) :
    (((a.labels s sch.scale).band i).wire (columns S.shared)).Register (Q.arenaAt i) :=
  ☆(x i)

/-- The transfers of the ordinary band points `x` represent the measurement of the full list
(`ScalarCopy.Labels.Full.Y`) of every grid as in `Reps`. -/
def LongReps (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) {N : ℕ}
    {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) (σ : ℕ → ℝ) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (x : ∀ i, Γ i → (Q.engine i).arena
      (bandWireAt (sch := sch) a s (Groups.FI.of (S.extra.α ⊕ S.shared.α)) i).X) : Prop :=
  ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
    (U : Ultrafilter (Active.Stage u v c)) (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U → ∀ l : ∀ i, Γ i,
    (∀ᶠ i in (Q.Z.U : Filter ℕ), l i ∈ good i) →
    ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      ∀ [Finite (columns S.extra).E] [Finite (columns S.shared).E]
        (g : Labels.Full (I := S.extra) (J := S.shared) (a.labels s sch.scale) u q.i c)
        (y : RankProfiles.Data),
        OnGrid (fun i => disp i (l i)) g y →
        (g.β = Active.Stage.sample σ q.i ∧ ∃ e : Q.arenaAt q.i = g.a, ∀ j, Grid.In (N - 1) j →
          g.m.Sound (I := Unit) (cellAt (e ▸ Q.sheetAt G.sheet q.i) j) (g.m.node j)) →
        ∀ e : Q.arenaAt q.i = g.a, g.m.toRegisterModel.Rep
          (cast (congrArg (fun ar => (((a.labels s sch.scale).band q.i).wire
            ((columns S.extra).sum (columns S.shared))).Register ar) e)
            (longAt a s Q (fun i => x i (l i)) q.i))
          ((measure g.m g.generic).run ((a.labels s sch.scale).band q.i) g.Y)

/-- The transfers of the ordinary band points `x` represent the measurement of the scalar sublist
(`ScalarCopy.Labels.Full.X`) of every grid as in `Reps`. -/
def ShortReps (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) {N : ℕ}
    {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) (σ : ℕ → ℝ) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (x : ∀ i, Γ i → (Q.engine i).arena (bandWireAt (sch := sch) a s S.shared i).X) : Prop :=
  ∀ {u v : ℕ → ℕ}, (∀ i, u i = sch.scale i ^ 2) → ∀ {c : ℕ}
    (U : Ultrafilter (Active.Stage u v c)) (hU : Tendsto Active.Stage.world U.toFilter World.good),
    indices hU = Q.Z.U → PreservesZero U Q.Z.U → ∀ l : ∀ i, Γ i,
    (∀ᶠ i in (Q.Z.U : Filter ℕ), l i ∈ good i) →
    ∀ᶠ (q : Active.Stage u v c) in U.toFilter, let : World := q.world
      ∀ [Finite (columns S.extra).E] [Finite (columns S.shared).E]
        (g : Labels.Full (I := S.extra) (J := S.shared) (a.labels s sch.scale) u q.i c)
        (y : RankProfiles.Data),
        OnGrid (fun i => disp i (l i)) g y →
        (g.β = Active.Stage.sample σ q.i ∧ ∃ e : Q.arenaAt q.i = g.a, ∀ j, Grid.In (N - 1) j →
          g.m.Sound (I := Unit) (cellAt (e ▸ Q.sheetAt G.sheet q.i) j) (g.m.node j)) →
        ∀ e : Q.arenaAt q.i = g.a, g.m.toRegisterModel.Rep
          (cast (congrArg (fun ar => (((a.labels s sch.scale).band q.i).wire
            (columns S.shared)).Register ar) e)
            (shortAt a s Q (fun i => x i (l i)) q.i))
          ((measure g.m g.generic).run ((a.labels s sch.scale).band q.i) g.X)

/-! ### §5, items 1–4 -/

/-- `Proof-ProbeGrids` §5, items 1–3: the ordinary band point of the full list for a display `D`,
the band of the state `ProbeState.probe` of its flags and markers. -/
def longPoint (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ) (D : Display S) :
    (Q.engine i).arena (bandWireAt (sch := sch) a s (Groups.FI.of (S.extra.α ⊕ S.shared.α)) i).X :=
  (ProbeState.probe (K := Groups.FI.of (S.extra.α ⊕ S.shared.α)) (W i) P (u i) (σ i)
    D.active D.dormant D.marker).restrict (((a.labels s sch.scale).region i).all _)

/-- `Proof-ProbeGrids` §5, items 1–3: the ordinary band point of the scalar sublist for a display
`D`, as in `longPoint` with the induced flags and markers on the shared coordinates. -/
def shortPoint (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ) (D : Display S) :
    (Q.engine i).arena (bandWireAt (sch := sch) a s S.shared i).X :=
  (ProbeState.probe (K := S.shared) (W i) P (u i) (σ i)
    (FlagInterpolation.pull (Groups.matInr S.extra.α S.shared.α ℂ) D.active)
    (FlagInterpolation.pull (Groups.matInr S.extra.α S.shared.α ℂ) D.dormant)
    (D.marker ∘ Sum.inr)).restrict (((a.labels s sch.scale).region i).all _)

/-- Squares of sites grow with the radius. -/
theorem in_mono {r r' : ℕ} (hr : r ≤ r') {j : ℤ × ℤ} (hj : Grid.In r j) : Grid.In r' j := by
  unfold Grid.In at *
  omega

/-- `Proof-ProbeGrids` §5, items 1–3, at an internal index: the transferred points `longPoint`
represent the measurement of every case with the transferred flags and markers of the displays, on
a grid system for whose nodes the cells of `W` are sound up to radius `P`. -/
theorem rep_long (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (D : ℕ → Display S) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Finite (columns S.extra).E] [Finite (columns S.shared).E]
      (i : ★ ℕ) {ar : ★ Arena} (e : Q.arenaAt i = ar) {c : ℕ}
      (m : GridSystem (Active.value u i) ar c) {β : ★ ℝ} (hβ : m.Generic β)
      {v : (columns S.extra).E ⊕ (columns S.shared).E → ℝ}
      {Y : Availability.Case ((columns S.extra).E ⊕ (columns S.shared).E)} {R : ℕ},
      β = Active.Stage.sample σ i →
      test {n | Fits P (D n).active ∧ Fits P (D n).dormant} i →
      test {n | ∀ x, |(D n).marker x| ≤ P} i →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (e ▸ Q.sheetAt W i) j) (m.node j)) →
      Y.F = asFlt ℂ _ ✧((D i).active) → Y.G = asFlt ℂ _ ✧((D i).dormant) →
      Markers (Active.value u i) Y v → (∀ j, v j = st (asVec ℝ _ ✧((D i).marker) j)) →
      Y.Costs (Active.value u i) R →
      m.toRegisterModel.Rep
        (cast (congrArg (fun ar => (((a.labels s sch.scale).band i).wire
          ((columns S.extra).sum (columns S.shared))).Register ar) e)
          (longAt a s Q (fun n => longPoint a s Q P W u σ n (D n)) i))
        ((measure m hβ).run ((a.labels s sch.scale).band i) Y) := by
  eventually M =>
  intro _ _ _ _ i ar e c m β hβ v Y R hb hF hm hW hYF hYG hM hv hc
  subst e hb
  have hw := ‡(abs_asVec_le D P) i hm
  obtain ⟨F, hF'⟩ : ∃ F : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
      F = ✧((D i).active) := ⟨_, rfl⟩
  obtain ⟨G, hG'⟩ : ∃ G : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
      G = ✧((D i).dormant) := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : iVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E),
      w = ✧((D i).marker) := ⟨_, rfl⟩
  rw [← hF'] at hYF
  rw [← hG'] at hYG
  rw [← hw'] at hv hw
  unfold test at hF
  have h := ‡(ProbeState.rep_probe P) _ m hβ (Q.sheetAt W i) F G w
    ((a.labels s sch.scale).band i) hW
    (by transfer [hF, hF']; subst hF'; exact hF.1)
    (by transfer [hF, hG']; subst hG'; exact hF.2) hw hYF hYG hM hv hc
  have hp : longAt a s Q (fun n => longPoint a s Q P W u σ n (D n)) i =
      (ProbeState.probeAt (Q.sheetAt W i) P (Active.value u i) (Active.Stage.sample σ i)
        F G w).band ((a.labels s sch.scale).band i) := by
    unfold ProbeState.probeAt longAt longPoint Labels.band GridInputs.Input.sheetAt
      Active.value Active.Stage.sample
    transfer +merge [hF', hG', hw']
    subst hF' hG' hw'
    rfl
  rw [cast_eq, hp]
  exact h

/-- `rep_long` for the scalar sublist: the case `X` has the flags induced from the full list
(`ScalarCopy.Shared`) and the markers of the shared coordinates. -/
theorem rep_short (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (D : ℕ → Display S) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Finite (columns S.extra).E] [Finite (columns S.shared).E]
      (i : ★ ℕ) {ar : ★ Arena} (e : Q.arenaAt i = ar) {c : ℕ}
      (m : GridSystem (Active.value u i) ar c) {β : ★ ℝ} (hβ : m.Generic β)
      {v : (columns S.extra).E ⊕ (columns S.shared).E → ℝ}
      {Y : Availability.Case ((columns S.extra).E ⊕ (columns S.shared).E)}
      {X : Availability.Case (columns S.shared).E} {R : ℕ},
      β = Active.Stage.sample σ i →
      test {n | Fits P (D n).active ∧ Fits P (D n).dormant} i →
      test {n | ∀ x, |(D n).marker x| ≤ P} i →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (e ▸ Q.sheetAt W i) j) (m.node j)) →
      Y.F = asFlt ℂ _ ✧((D i).active) → Y.G = asFlt ℂ _ ✧((D i).dormant) → Shared X Y →
      Markers (Active.value u i) X (v ∘ Sum.inr) →
      (∀ j, v j = st (asVec ℝ _ ✧((D i).marker) j)) →
      X.Costs (Active.value u i) R →
      m.toRegisterModel.Rep
        (cast (congrArg (fun ar => (((a.labels s sch.scale).band i).wire
          (columns S.shared)).Register ar) e)
          (shortAt a s Q (fun n => shortPoint a s Q P W u σ n (D n)) i))
        ((measure m hβ).run ((a.labels s sch.scale).band i) X) := by
  eventually M =>
  intro _ _ _ _ i ar e c m β hβ v Y X R hb hF hm hW hYF hYG hs hM hv hc
  subst e hb
  have hw := ‡(abs_asVec_le D P) i hm
  obtain ⟨F, hF'⟩ : ∃ F : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
      F = ✧((D i).active) := ⟨_, rfl⟩
  obtain ⟨G, hG'⟩ : ∃ G : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
      G = ✧((D i).dormant) := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : iVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E),
      w = ✧((D i).marker) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : iMat ℂ ((columns S.extra).E ⊕ (columns S.shared).E) (columns S.shared).E,
      B = ✧(Groups.matInr S.extra.α S.shared.α ℂ) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : iFlt ℂ (columns S.shared).E,
      F₁ = ✧(FlagInterpolation.pull B F) := ⟨_, rfl⟩
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : iFlt ℂ (columns S.shared).E,
      G₁ = ✧(FlagInterpolation.pull B G) := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : iVec ℝ (columns S.shared).E, w₁ = ✧(w ∘ Sum.inr) := ⟨_, rfl⟩
  rw [← hF'] at hYF
  rw [← hG'] at hYG
  rw [← hw'] at hv hw
  unfold test at hF
  have hBe : Groups.matInr (columns S.extra).E (columns S.shared).E (★ ℂ) =
      asMat ℂ _ _ B := by
    rw [‡(asMat_matInr ℂ) (columns S.extra).E (columns S.shared).E, hB]
    congr 1
    transfer +merge
    rfl
  have hwe (j : (columns S.shared).E) : asVec ℝ _ w₁ j = asVec ℝ _ w (Sum.inr j) := by
    have hj := toIx_inr (columns S.extra).E (columns S.shared).E j
    unfold asVec
    transfer +merge [hw₁, hj]
    rw [hw₁, hj]
    rfl
  have hXF : X.F = asFlt ℂ _ F₁ := by
    rw [← hs.active, hYF, hBe, hF₁]
    refine (‡(asFlt_pull ℂ) _ _ B F).trans ?_
    congr 1
    transfer
    rfl
  have hXG : X.G = asFlt ℂ _ G₁ := by
    rw [← hs.dormant, hYG, hBe, hG₁]
    refine (‡(asFlt_pull ℂ) _ _ B G).trans ?_
    congr 1
    transfer
    rfl
  have h := ‡(ProbeState.rep_probe P) _ m hβ (Q.sheetAt W i) F₁ G₁ w₁
    ((a.labels s sch.scale).band i) hW
    (by
      transfer +merge [hF, hF', hB, hF₁]
      subst hF₁ hF' hB
      exact hF.1.preimage Groups.minj_matInr)
    (by
      transfer +merge [hF, hG', hB, hG₁]
      subst hG₁ hG' hB
      exact hF.2.preimage Groups.minj_matInr)
    (fun j => (hwe j).symm ▸ hw _) hXF hXG hM (fun j => (hv _).trans (by rw [hwe])) hc
  have hp : shortAt a s Q (fun n => shortPoint a s Q P W u σ n (D n)) i =
      (ProbeState.probeAt (Q.sheetAt W i) P (Active.value u i) (Active.Stage.sample σ i)
        F₁ G₁ w₁).band ((a.labels s sch.scale).band i) := by
    unfold ProbeState.probeAt shortAt shortPoint Labels.band GridInputs.Input.sheetAt
      Active.value Active.Stage.sample
    transfer +merge [hF', hG', hw', hB, hF₁, hG₁, hw₁]
    subst hF₁ hG₁ hw₁ hF' hG' hw' hB
    rfl
  rw [cast_eq, hp]
  exact h

/-- The concrete band point of the full list represents the measurement on the sheet
of this layer (Proof-ProbeGrids §5, items 1–3). -/
theorem longPoint_reps (a : MarkedWires.Family S h d) (width ε : ℝ) (Q : GridInputs.Input sch)
    {u : ℕ → ℕ} (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) {P : ℕ} (hP : P + 1 ≤ N) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (hm : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, ∀ j, |(disp i x).marker j| ≤ P)
    (hf : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i,
      Fits P (disp i x).active ∧ Fits P (disp i x).dormant)
    (σ : ℕ → ℝ) :
    LongReps a ((S.format width).levels ε) Q G σ good disp
      (fun i x => longPoint a _ Q P G.sheet u σ i (disp i x)) := by
  intro u' v hu' c U hU hl hz l hgood
  obtain rfl : u' = u := funext fun i => (hu' i).trans (hu i).symm
  have h₁ : {i | Fits P (disp i (l i)).active ∧ Fits P (disp i (l i)).dormant} ∈ indices hU := by
    rw [hl]
    filter_upwards [hf, hgood] with i hi hi' using hi _ hi'
  have h₂ : {i | ∀ x, |(disp i (l i)).marker x| ≤ P} ∈ indices hU := by
    rw [hl]
    filter_upwards [hm, hgood] with i hi hi' using hi _ hi'
  filter_upwards [(mem hU).mp h₁, (mem hU).mp h₂,
    hU.eventually (rep_long a ((S.format width).levels ε) Q P G.sheet u' σ
      fun i => disp i (l i))] with q t₁ t₂ hq
  intro _ _ _ g y hg hs e
  obtain ⟨hb, e', hs⟩ := hs
  exact hq q.i e g.m g.generic hb t₁ t₂ (fun j hj => hs j (in_mono (by omega) hj)) hg.active
    hg.dormant g.markers hg.marker g.costs

/-- `Proof-ProbeGrids` §5, items 1–3 (blueprint, #2349) for the full list, for Lemma 17.1,
`trrank.tex` 293–360, and the two-flag operation of §14, `trperiod.tex` 1173–1232 (pinned
construction, preprint "Monodromy and algebraic relations among periods", `main.tex` 5503–5525),
for one marked family `a` with the levels of the format of `width` and the displays `disp`. Assume
that the active size is the height (`hu`), that `G` is a marked layer of radius `N > P` (`hP`),
that the displays of the good lifts have markers and flag ranges at most `P` (`hm`, `hf`, as in
`Frame.Ranged`), and that the band of `a` holds the margin of `P` (`hroom`). Then there are
ordinary band points at every lift whose transfers represent the measurement
`(measure g.m g.generic).run (p.band i) g.Y` of the full list of every grid that reads the
displays of an eventually good lift sequence and is measured on `G` up to radius `N - 1` at `σ^*`
(`LongReps`).

On paper: (1) take the diagonal `2 ^ a_j` with `a_j` a nearest integer to `-m_j log₂ k_i`; its
transferred levels are the negatives of the markers, so it differs from the gauge of a measured
grid by ratios of level zero (`OnGrid.marker`, `Full.markers`), which are `Subpower` (`level_lg`,
openai/math `Availability/Width.lean` 44–45, and `lg_subpower`, `Availability/Length.lean` 74–75),
and does not change the measurement (`BandSelector.regauge`, `Availability/Width.lean` 75–82);
(2) choose orthonormal bases of `D⁻¹F` and `D⁻¹G` by successive complements, which act on the
stacks of nodes `(d_j, -P)` (`OrientationData.row_eq`, `Availability/Measurement/Orientation.lean`
87); (3) form `B = (A ∨ z R_F) ∨ (R_G ∧ z⁻¹ A)` and `D (B ∨ B̄)` from the ordinary cells of `G`
with `z = exp (-k_i ^ σ_i)`, with normalized high and low for joins and meets, and take the band
afterwards. This is the measurement for the range `P`, which the displays fit (`weigh_eq`,
`Availability/Measurement/Assignment.lean` 83–88); its nodes `(d_j, -P)` and `(-P, -P)` lie in the
square of radius `P`, on which the cells of `G` are sound for the nodes of the grid (`OnSheet`),
and the laws `PadCalculus.Sound` (`Grid/Pad/Calculus.lean` 233–273) carry the representation
through each operation.

In the proof (`rep_long`, `ProbeState.rep_probe`) the diagonal of item 1 has the entries
`k_i ^ (-m_j)` themselves; they have the same levels, and no rounding is needed. The hypothesis
`hroom` is not used. -/
theorem exists_long (a : MarkedWires.Family S h d) (width ε : ℝ) (Q : GridInputs.Input sch)
    {u : ℕ → ℕ} (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) {P : ℕ} (hP : P + 1 ≤ N) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (hm : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, ∀ j, |(disp i x).marker j| ≤ P)
    (hf : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i,
      Fits P (disp i x).active ∧ Fits P (disp i x).dormant)
    (hroom : a.Room sch.scale u P Q.Z.U) (σ : ℕ → ℝ) :
    ∃ x : ∀ i, Γ i → (Q.engine i).arena (bandWireAt (sch := sch) a ((S.format width).levels ε)
      (Groups.FI.of (S.extra.α ⊕ S.shared.α)) i).X,
      LongReps a ((S.format width).levels ε) Q G σ good disp x := by
  clear hroom
  exact ⟨fun i z => longPoint a _ Q P G.sheet u σ i (disp i z),
    fun {_ _} hu' => longPoint_reps a width ε Q hu G hP good disp hm hf σ hu'⟩

/-- The concrete band point of the scalar sublist represents the measurement on the sheet
of this layer (Proof-ProbeGrids §5, items 1–3). -/
theorem shortPoint_reps (a : MarkedWires.Family S h d) (width ε : ℝ) (Q : GridInputs.Input sch)
    {u : ℕ → ℕ} (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) {P : ℕ} (hP : P + 1 ≤ N) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (hm : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, ∀ j, |(disp i x).marker j| ≤ P)
    (hf : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i,
      Fits P (disp i x).active ∧ Fits P (disp i x).dormant)
    (σ : ℕ → ℝ) :
    ShortReps a ((S.format width).levels ε) Q G σ good disp
      (fun i x => shortPoint a _ Q P G.sheet u σ i (disp i x)) := by
  intro u' v hu' c U hU hl hz l hgood
  obtain rfl : u' = u := funext fun i => (hu' i).trans (hu i).symm
  have h₁ : {i | Fits P (disp i (l i)).active ∧ Fits P (disp i (l i)).dormant} ∈ indices hU := by
    rw [hl]
    filter_upwards [hf, hgood] with i hi hi' using hi _ hi'
  have h₂ : {i | ∀ x, |(disp i (l i)).marker x| ≤ P} ∈ indices hU := by
    rw [hl]
    filter_upwards [hm, hgood] with i hi hi' using hi _ hi'
  filter_upwards [(mem hU).mp h₁, (mem hU).mp h₂,
    hU.eventually (rep_short a ((S.format width).levels ε) Q P G.sheet u' σ
      fun i => disp i (l i))] with q t₁ t₂ hq
  intro _ _ _ g y hg hs e
  obtain ⟨hb, e', hs⟩ := hs
  exact hq q.i e g.m g.generic hb t₁ t₂ (fun j hj => hs j (in_mono (by omega) hj)) hg.active
    hg.dormant g.copied.1 g.copied.2.1 hg.marker g.copied.2.2.1

/-- `Proof-ProbeGrids` §5, items 1–3 (blueprint, #2349) for the scalar sublist, under the
hypotheses of `exists_long`: there are ordinary band points at every lift whose transfers represent
the measurement `(measure g.m g.generic).run (p.band i) g.X` of the scalar sublist of every grid as
in `LongReps` (`ShortReps`). The construction is that of `exists_long` with the submatrix of the
diagonal of item 1 and the induced flags on the shared coordinates (`ScalarCopy.sublist`,
`ScalarCopy.Labels.Full.copied`); see `rep_short`. -/
theorem exists_short (a : MarkedWires.Family S h d) (width ε : ℝ) (Q : GridInputs.Input sch)
    {u : ℕ → ℕ} (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) {P : ℕ} (hP : P + 1 ≤ N) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (hm : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, ∀ j, |(disp i x).marker j| ≤ P)
    (hf : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i,
      Fits P (disp i x).active ∧ Fits P (disp i x).dormant)
    (hroom : a.Room sch.scale u P Q.Z.U) (σ : ℕ → ℝ) :
    ∃ x : ∀ i, Γ i → (Q.engine i).arena
      (bandWireAt (sch := sch) a ((S.format width).levels ε) S.shared i).X,
      ShortReps a ((S.format width).levels ε) Q G σ good disp x := by
  clear hroom
  exact ⟨fun i z => shortPoint a _ Q P G.sheet u σ i (disp i z),
    fun {_ _} hu' => shortPoint_reps a width ε Q hu G hP good disp hm hf σ hu'⟩

/-- Both band points for the same display and gauge, relabelled and paired in the actual
register (Proof-ProbeGrids §5, item 4). -/
def pairedPoint (a : MarkedWires.Family S h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ) (D : Display S) :
    (Q.engine i).arena (wireAt a s sch.scale i).X :=
  ProbePairing.product (a.labels s sch.scale) i (longPoint a s Q P W u σ i D)
    (shortPoint a s Q P W u σ i D)

/-- Retain the exact product used for the two measured representation proofs. -/
theorem pairedPoint_reps (a : MarkedWires.Family S h d) (width ε : ℝ) (Q : GridInputs.Input sch)
    {u : ℕ → ℕ} (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) {P : ℕ} (hP : P + 1 ≤ N) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (hm : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, ∀ j, |(disp i x).marker j| ≤ P)
    (hf : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i,
      Fits P (disp i x).active ∧ Fits P (disp i x).dormant)
    (σ : ℕ → ℝ) :
    Reps a ((S.format width).levels ε) Q G σ good disp
      (fun i x => pairedPoint a _ Q P G.sheet u σ i (disp i x)) := by
  let x := fun i z => longPoint a ((S.format width).levels ε) Q P G.sheet u σ i (disp i z)
  let y := fun i z => shortPoint a ((S.format width).levels ε) Q P G.sheet u σ i (disp i z)
  intro u' v hu' c U hU hl hz l hgood
  have hx := longPoint_reps a width ε Q hu G hP good disp hm hf σ hu' U hU hl hz l hgood
  have hy := shortPoint_reps a width ε Q hu G hP good disp hm hf σ hu' U hU hl hz l hgood
  filter_upwards [hx, hy,
    hU.eventually RelabelKit.event, hU.eventually PackKit.event,
    hU.eventually (ProbePairing.rep_product_cast (a.labels _ sch.scale)
      Q.engine (fun i => x i (l i)) (fun i => y i (l i)))]
    with q h₁ h₂ k₁ k₂ hp
  intro _ _ _ g y' hg hs e
  exact hp q.i e (h₁ g y' hg hs e) (h₂ g y' hg hs e)

/-- `Proof-ProbeGrids` §5, items 1–4 (blueprint, #2349), for Lemma 17.1, `trrank.tex` 293–360, and
the two-flag operation of §14, `trperiod.tex` 1173–1232, for one marked family `a` with the levels
of the format of `width` and the displays `disp`, under the hypotheses of `exists_long`: there are
ordinary paired products at every lift whose transfers represent the measured products of every
grid that reads the displays of an eventually good lift sequence and is measured on `G` up to
radius `N - 1` at `σ^*` (`Reps`). Items 1–3 give band points for the full list (`exists_long`) and
for the scalar sublist (`exists_short`); item 4 relabels them by the labels and takes their product
(`ProbePairing.product`, `ProbePairing.rep_product_cast`). -/
theorem exists_reps (a : MarkedWires.Family S h d) (width ε : ℝ) (Q : GridInputs.Input sch)
    {u : ℕ → ℕ} (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates}
    (G : GridInputs.Layer Q N vr) {P : ℕ} (hP : P + 1 ≤ N) {Γ : ℕ → Type}
    (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display S)
    (hm : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, ∀ j, |(disp i x).marker j| ≤ P)
    (hf : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i,
      Fits P (disp i x).active ∧ Fits P (disp i x).dormant)
    (hroom : a.Room sch.scale u P Q.Z.U) (σ : ℕ → ℝ) :
    ∃ prod : ∀ i, Γ i → (Q.engine i).arena (wireAt a ((S.format width).levels ε) sch.scale i).X,
      Reps a ((S.format width).levels ε) Q G σ good disp prod := by
  clear hroom
  exact ⟨fun i z => pairedPoint a _ Q P G.sheet u σ i (disp i z),
    fun {_ _} hu' => pairedPoint_reps a width ε Q hu G hP good disp hm hf σ hu'⟩
end

end SectionConjecture.LogBound.JointPlan.ProbeProducts
