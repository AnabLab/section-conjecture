import SectionConjecture.LogBound.JointPlan.Centres.OnGrid
import SectionConjecture.LogBound.JointPlan.Centres.Readings

/-!
# The measured sample at the centres

Lemma 17.1 (`lem:table`), `trrank.tex` 262–360, with the geometric choices of §23.8, `trsync.tex`
112–131: points, profiles and probes for the measured sample at the centres (#2118), without
`Frame.Readable` and without `Frame.Probed`. The grids come from a supplied marked layer
(`GridInputs.Layer.sound`) at every rate (`GridInputs.Input.exists_representing_grids`), the exponent from
`GridInputs.Input.exists_generic`, and the distances and probes from `Frame.probes_of_measured`.

* `Frame.Displayed`, `Frame.ActiveCosts`: the algebraic displays and their costs at the actual
  exponent;
* `Centres.sample_le_exp_pow`, `Centres.exists_full_onSheet`, `Centres.ReadyAt`,
  `Centres.ReadyAt.picks`: the grids of all slots at one stage on a given grid system and
  exponent, measured on a given sheet;
* `Frame.Displayed.readyAt`: the bounds of `ReadyAt` at almost every stage;
* `Centres.profiles_of_picks_with`: `profiles_of_picks`, keeping a property of the selected picks;
* `Frame.sampled_with_grid`, `Frame.sampled_of_layer`: the assembly.

The remaining inputs are hypotheses:
* the algebraic displays: `Frame.Displayed`, the two `MarkedWires.Family.Room` and
  `Frame.ArcOrders`;
* the costs at the actual exponent: `Frame.ActiveCosts`;
* the order bounds `MeasuredFlags.Orders` of both registers, as in `Frame.Samples` and `Tables`;
* the rank tests: the hypothesis `ranks` of `Tables.of_centres`, unchanged.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags
open FlagInterpolation (Fits)

namespace JointPlan

open Centres ScalarCopy ScalarCopy.Labels PadCalculus Availability

attribute [local instance] Frame.finite Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {V : Flags.Survey} {sch : V.Schedule} {w u v : ℕ → ℕ}
  {h d R t c n : ℕ} {width ε : ℝ} {B : Scales.Band}

/-- Lemma 17.1, `trrank.tex` 268 and 293–360, with (14.6), `trperiod.tex` 1160–1210: the
algebraic displays of the good lifts, as the profiles use them. The ranges of `Frame.Ranged`; the
dormant frames cost a fixed power of `u`; the uncharged lengths return the active length, agree at
the two centres and grow at most linearly in the right end of the band; the two bands have the
same right end. These are the fields of `Frame.Readable` other than `activeBound`, for every good
lift instead of the slots of one sample. -/
structure Frame.Displayed (f : Frame S h d) (w u : ℕ → ℕ) (P : ℕ) (l : Filter ℕ) : Prop
    extends f.Ranged P l where
  dormantBound : ∃ N : ℕ, ∀ᶠ i in l, ∀ a ∈ f.good i,
    (f.mainFlags i a).dormantBound ≤ (u i : ℝ) ^ N ∧ (f.arcFlags i a).dormantBound ≤ (u i : ℝ) ^ N
  eta : ∀ᶠ i in l, ∀ a ∈ f.good i, ∀ r η, (f.mainFlags i a).lengths r η .eta = η
  same : ∀ᶠ i in l, ∀ a ∈ f.good i, ∀ r η,
    (f.mainFlags i a).lengths r η = (f.arcFlags i a).lengths r η
  growth : ∃ C : ℝ, ∀ᶠ i in l, ∀ a ∈ f.good i, ∀ r η, η ∈ Set.Icc (0 : ℝ) 1 → ∀ s,
    |(f.mainFlags i a).lengths r η s| ≤ C * (1 + |r|)
  endpoint : ∀ᶠ i in l, (f.common.band (w i)).hi = (f.arc.band (w i)).hi

/-- The costs at the actual exponent: #2332, `Proof-GridProfiles` §§1–4, the bound `exp (O(k ^ s))`
on the active frames in the table of §14, `trperiod.tex` 1199–1205, charged in the proof of
Lemma 17.1, `trrank.tex` 346–355, at the exponent of the grid. At almost every index the active
bounds of both displays of every good lift are at most `exp (C u_i ^ σ_i)`, for the actual sequence
`σ` of retained exponents. -/
def Frame.ActiveCosts (f : Frame S h d) (u : ℕ → ℕ) (σ : ℕ → ℝ) (l : Filter ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, ∀ a ∈ f.good i,
    (f.mainFlags i a).activeBound ≤ Real.exp (C * (u i : ℝ) ^ σ i) ∧
      (f.arcFlags i a).activeBound ≤ Real.exp (C * (u i : ℝ) ^ σ i)

namespace Centres

/-- The table after (14.6), `trperiod.tex` 1160–1210, at the actual exponents (#2332,
`Proof-GridProfiles` §4): a standard bound `exp (N u ^ σ)` with an exponent sequence `σ` holds at
an internal index with the transferred exponent `σ^*`. -/
theorem sample_le_exp_pow (u : ℕ → ℕ) (g σ : ℕ → ℝ) (N : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n | g n ≤ Real.exp (N * (u n : ℝ) ^ σ n)} i →
      Active.Stage.sample g i ≤
        sExp ((N : ★ ℝ) * Active.value u i ^ Active.Stage.sample σ i) := by
  eventually M =>
  intro i h
  unfold test at h
  rw [‡(Active.Stage.cast_nat N)]
  unfold Active.Stage.sample Active.value sExp
  transfer [h]
  exact h

section Stage

variable [M : World] [Arith M] [BandRules M]
variable {A₁ B₁ A₂ B₂ : ℕ → Type} [∀ j, AddCommGroup (A₁ j)] [∀ j, AddCommGroup (B₁ j)]
  [∀ j, AddCommGroup (A₂ j)] [∀ j, AddCommGroup (B₂ j)]
  {f₁ : ∀ j, B₁ j →+ A₁ j} {f₂ : ∀ j, B₂ j →+ A₂ j}

/-- `exists_full` on a given grid system whose nodes the cells of a sheet `W` represent on the
square of radius `r` (`Proof-ProbeGrids` §§3–5): the grid of the list is measured on `W` up to
radius `r` at `β`. -/
theorem exists_full_onSheet {p : Labels f₁ S.extra S.shared} [Finite (columns S.extra).E]
    [Finite (columns S.shared).E] {i : ★ ℕ} {a : ℕ → Display S} {P : ℕ}
    (hk : Huge (Active.value u i)) {Ar : ★ Arena} (m : GridSystem (Active.value u i) Ar c)
    {β : ★ ℝ} (hβ : m.Generic β)
    (hv : ∀ x, |asVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).marker) x| ≤ P)
    (hF : Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).active)))
    (hG : Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).dormant)))
    (hroom : (p.band i).Holds (sLog (Active.value u i)) (OrientationData.margin P))
    (hvalid : Valid (Active.value u i) (p.band i))
    (hA : Poly (swell (Active.value u i) β)
      (Active.Stage.sample (fun n => (a n).activeBound) i))
    (hD : Poly (Active.value u i) (Active.Stage.sample (fun n => (a n).dormantBound) i))
    {x : RankProfiles.Data}
    (hx : ∀ j, x j = st ✧((a i).lengths ⬡(realEmbed (st ((p.band i).right
      (sLog (Active.value u i))))) ⬡(realEmbed (x .eta)) j))
    {W : Sheet Ar} {r : ℕ}
    (hW : ∀ j, Grid.In r j → m.Sound (I := Unit) (cellAt W j) (m.node j)) :
    ∃ g : p.Full u i c, g.OnSheet W r β ∧ length g.m g.β = length m β ∧ OnGrid a g x := by
  have hw : ∀ x, |st (asVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).marker) x)|
      ≤ P := fun x => by
    have hl := (Limited.natCast P).of_abs_le (hv x)
    rw [← st_abs, ← st_natCast P]
    exact hl.abs.st_mono (Limited.natCast P) (hv x)
  obtain ⟨Y, hYF, hYG, hm, hc⟩ := Active.assign hk hw hF hG
  exact ⟨⟨Ar, m, β, hβ, P, _, Y, hm, hc, hvalid⟩, ⟨rfl, rfl, hW⟩, rfl,
    ⟨hYF, hYG, fun _ => rfl, hroom, hA, hD, hx⟩⟩

/-- #2332, `Proof-GridProfiles` §3, with Lemma 17.1, `trrank.tex` 293–360, and (14.6),
`trperiod.tex` 1160–1210: the fields of `Ready` at one internal index, with the active frames
polynomial in the active scale at the one exponent `β` of the grid, instead of at every exponent
above a fixed one. -/
structure ReadyAt (p : Labels f₁ S.extra S.shared) (p' : Labels f₂ S.extra S.shared)
    (u : ℕ → ℕ) (am aa : Fin n → ℕ → Display S) (P Ng N : ℕ) (β : ★ ℝ) (i : ★ ℕ) : Prop where
  fi : Finite (columns S.extra).E
  fj : Finite (columns S.shared).E
  marker : ∀ j x,
    |asVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am j i).marker) x| ≤ P ∧
    |asVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((aa j i).marker) x| ≤ P
  flags : ∀ j,
    (Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am j i).active)) ∧
      Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am j i).dormant))) ∧
    (Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((aa j i).active)) ∧
      Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((aa j i).dormant)))
  activeCost : ∀ j,
    Poly (swell (Active.value u i) β) (Active.Stage.sample (fun n => (am j n).activeBound) i) ∧
    Poly (swell (Active.value u i) β) (Active.Stage.sample (fun n => (aa j n).activeBound) i)
  dormantCost : ∀ j,
    Poly (Active.value u i) (Active.Stage.sample (fun n => (am j n).dormantBound) i) ∧
    Poly (Active.value u i) (Active.Stage.sample (fun n => (aa j n).dormantBound) i)
  eta : ∀ j (R E : ★ ℝ), (☆((am j i).lengths R E .eta) : ★ ℝ) = E
  same : ∀ j (R E : ★ ℝ) s, (☆((am j i).lengths R E s) : ★ ℝ) = ☆((aa j i).lengths R E s)
  growth : ∀ j (R E : ★ ℝ), 0 ≤ E → E ≤ 1 → ∀ s,
    |(☆((am j i).lengths R E s) : ★ ℝ)| ≤ (Ng : ★ ℝ) * (1 + |R|)
  main : (p.band i).Holds (sLog (Active.value u i)) (OrientationData.margin P) ∧
    Valid (Active.value u i) (p.band i) ∧ (p.band i).right (sLog (Active.value u i)) ≤ N
  arc : (p'.band i).Holds (sLog (Active.value u i)) (OrientationData.margin P) ∧
    Valid (Active.value u i) (p'.band i)
  endpoint : (p.band i).right (sLog (Active.value u i)) =
    (p'.band i).right (sLog (Active.value u i))

/-- #2332, `Proof-GridProfiles` §3, with Lemma 17.1, `trrank.tex` 293–360: where the bounds of
`ReadyAt` hold, a given grid system generic at `β`, with `st β` in the interval of the band,
serves all slots and both lists. The lengths are read at the right end of the main band, which is
also that of the arc band, and at the active length of the grid; every grid of the picks is
measured on any sheet whose cells represent the nodes of the grid system on a square. -/
theorem ReadyAt.picks {p : Labels f₁ S.extra S.shared} {p' : Labels f₂ S.extra S.shared}
    {am aa : Fin n → ℕ → Display S} {P Ng N : ℕ} {b : Scales.Band} [NeZero n] {i : ★ ℕ}
    {β : ★ ℝ} (hR : ReadyAt p p' u am aa P Ng N β i) (hk : Huge (Active.value u i))
    {Ar : ★ Arena} (m : GridSystem (Active.value u i) Ar c) (hβ : m.Generic β)
    (hs : st β ∈ interval b) {W : Sheet Ar} {r : ℕ}
    (hW : ∀ j, Grid.In r j → m.Sound (I := Unit) (cellAt W j) (m.node j)) :
    ∃ L : Picks p p' u c am aa b (Ng * (1 + N)) i,
      let _ := L.fi
      let _ := L.fj
      ∀ j : Fin n, (L.main j).OnSheet W r β ∧ (L.arc j).OnSheet W r β := by
  have := hR.fi
  have := hR.fj
  have hη := length_mem m hs hβ
  have hη₀ : length m β ∈ Set.Icc (0 : ℝ) 1 := ⟨(floor_pos b).le.trans hη.1, hη.2⟩
  set rr := st ((p.band i).right (sLog (Active.value u i)))
  have hr₀ : 0 ≤ rr := st_nonneg ((Nat.cast_nonneg _).trans hR.main.1.2)
  have hrN : rr ≤ N := by
    have h := hR.main.2.1.2.st_mono (Limited.natCast N) hR.main.2.2
    rwa [st_natCast] at h
  let x : Fin n → RankProfiles.Data := fun j => readLengths (am j) i rr (length m β)
  have hxη : ∀ j, x j .eta = length m β := fun j => readLengths_eta (hR.eta j) _ _
  have hmain : ∀ j : Fin n, ∃ g : p.Full u i c, g.OnSheet W r β ∧
      length g.m g.β = length m β ∧ OnGrid (am j) g (x j) := fun j =>
    exists_full_onSheet hk m hβ (fun y => (hR.marker j y).1) (hR.flags j).1.1
      (hR.flags j).1.2 hR.main.1 hR.main.2.1 (hR.activeCost j).1 (hR.dormantCost j).1
      (fun t => by rw [hxη j]; rfl) hW
  have harc : ∀ j : Fin n, ∃ g : p'.Full u i c, g.OnSheet W r β ∧
      length g.m g.β = length m β ∧ OnGrid (aa j) g (x j) := fun j =>
    exists_full_onSheet hk m hβ (fun y => (hR.marker j y).2) (hR.flags j).2.1
      (hR.flags j).2.2 hR.arc.1 hR.arc.2 (hR.activeCost j).2 (hR.dormantCost j).2
      (fun t => by
        rw [hxη j, ← hR.endpoint]
        exact congrFun (readLengths_congr (hR.same j) rr (length m β)) t) hW
  choose G hGs hGl hGo using hmain
  choose H hHs hHl hHo using harc
  let G' : ℕ → p.Full u i c := fun j => if hj : j < n then G ⟨j, hj⟩ else G 0
  let H' : ℕ → p'.Full u i c := fun j => if hj : j < n then H ⟨j, hj⟩ else H 0
  have hG' : ∀ j : Fin n, G' j = G j := fun j => dite_eq_left j.isLt
  have hH' : ∀ j : Fin n, H' j = H j := fun j => dite_eq_left j.isLt
  refine ⟨{
    main := G'
    arc := H'
    data := x
    bound := fun j t => ?_
    retained := fun j => ?_
    active := fun j => ?_
    onMain := fun j => ?_
    onArc := fun j => ?_ }, fun j => ?_⟩
  · refine (abs_readLengths_le (hR.growth j) rr hη₀ t).trans ?_
    exact mul_le_mul_of_nonneg_left ((add_le_add_iff_left 1).2 ((abs_of_nonneg hr₀).trans_le hrN))
      (Nat.cast_nonneg Ng)
  · rw [hG' j, hH' j, (hGs j).1, (hHs j).1]
    exact ⟨hs, hs⟩
  · rw [hG' j, hH' j, hGl j, hHl j, hxη j]
    exact ⟨rfl, rfl⟩
  · rw [hG' j]
    exact hGo j
  · rw [hH' j]
    exact hHo j
  · simp only [hG' j, hH' j]
    exact ⟨hGs j, hHs j⟩

end Stage

open Flags in
/-- `profiles_of_picks`, keeping a property `good` of the picks selected at each stage: if at
almost every stage some picks have the property, the profiles can be chosen so that at almost
every stage their points are those of picks with the property. -/
theorem profiles_of_picks_with {r r' : ℕ → Registers} [∀ k, Alphabet (r k).A]
    [∀ k, Alphabet (r k).B] [∀ k, Alphabet (r' k).A] [∀ k, Alphabet (r' k).B] {w : ℕ → ℕ}
    {p : Labels (fun j => (r (w j)).f) S.extra S.shared}
    {p' : Labels (fun j => (r' (w j)).f) S.extra S.shared} {Γ : ℕ → Type}
    {z : ∀ i, WeightedSample (Γ i) n} {a a' : ∀ i, Γ i → Display S} {b : Scales.Band} {C : ℝ}
    {U : Ultrafilter (Active.Stage u v c)}
    (good : ∀ q : Active.Stage u v c, Picks (M := q.world) p p' u c
      (fun j i => a i ((z i).index j)) (fun j i => a' i ((z i).index j)) b C q.i → Prop)
    (hL : ∀ᶠ q in U.toFilter, ∃ L, good q L) :
    ∃ (X : Points r w u v c) (Y : Points r' w u v c)
      (y : Active.Stage u v c → RankProfiles.Data)
      (main : Construction.Profile b U y p (paired r z X))
      (arc : Construction.Profile b U y p' (paired r' z Y)),
      (∀ᶠ q in U.toFilter, ∀ s, y q s ∈ Set.Icc (-C) C) ∧
      OnProfile a z main ∧ OnProfile a' z arc ∧
      ∀ᶠ q in U.toFilter, ∃ L, good q L ∧ ∀ j : Fin n,
        let : World := q.world
        let _ := L.fi
        let _ := L.fj
        X j q = (L.main j).point ∧ Y j q = (L.arc j).point := by
  classical
  let keep (q : Active.Stage u v c) : Prop := ∃ L, good q L
  let L (q : Active.Stage u v c) (hq : keep q) := hq.choose
  let X : Points r w u v c := fun j q =>
    let : World := q.world
    if hq : keep q then
      let _ := (L q hq).fi
      let _ := (L q hq).fj
      ((L q hq).main j).point
    else (ScalarCopy.available q).some.points 0
  let Y : Points r' w u v c := fun j q =>
    let : World := q.world
    if hq : keep q then
      let _ := (L q hq).fi
      let _ := (L q hq).fj
      ((L q hq).arc j).point
    else (ScalarCopy.available q).some.points 0
  let D (q : Active.Stage u v c) (j : Fin n) : RankProfiles.Data :=
    let : World := q.world
    if hq : keep q then (L q hq).data j else 0
  let y (q : Active.Stage u v c) : RankProfiles.Data := ∑ j, WeightedSample.weights z q j • D q j
  refine ⟨X, Y, y,
    { keep := keep
      selected := hL
      s := fun q hq =>
        let : World := q.world
        (L q hq).mainBatch (WeightedSample.weights z q) (WeightedSample.weights_nonneg z q)
          (WeightedSample.weights_total z q)
      f := fun q hq =>
        let : World := q.world
        ⟨D q, rfl, fun j => ((L q hq).retained j).1, fun j => by
          rw [show D q j = (L q hq).data j from dite_eq_left hq]
          exact ((L q hq).active j).1⟩
      same := fun q hq => ?_ },
    { keep := keep
      selected := hL
      s := fun q hq =>
        let : World := q.world
        (L q hq).arcBatch (WeightedSample.weights z q) (WeightedSample.weights_nonneg z q)
          (WeightedSample.weights_total z q)
      f := fun q hq =>
        let : World := q.world
        ⟨D q, rfl, fun j => ((L q hq).retained j).2, fun j => by
          rw [show D q j = (L q hq).data j from dite_eq_left hq]
          exact ((L q hq).active j).2⟩
      same := fun q hq => ?_ }, ?_, ?_, ?_, ?_⟩
  · simp only [ScalarCopy.piece, paired, WeightedSample.product, Labels.Batch.bundle,
      Picks.mainBatch]
    congr 1
    funext j
    exact dite_eq_left hq
  · simp only [ScalarCopy.piece, paired, WeightedSample.product, Labels.Batch.bundle,
      Picks.arcBatch]
    congr 1
    funext j
    exact dite_eq_left hq
  · filter_upwards [hL] with q hq s
    let : World := q.world
    have hb : ∀ j, D q j s ∈ Set.Icc (-C) C := fun j => by
      rw [show D q j = (L q hq).data j from dite_eq_left hq]
      exact abs_le.mp ((L q hq).bound j s)
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · calc -C = ∑ j, WeightedSample.weights z q j * -C := by
            rw [← Finset.sum_mul, WeightedSample.weights_total, one_mul]
        _ ≤ ∑ j, WeightedSample.weights z q j * D q j s := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hb j).1 (WeightedSample.weights_nonneg z q j)
    · calc ∑ j, WeightedSample.weights z q j * D q j s
          ≤ ∑ j, WeightedSample.weights z q j * C := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hb j).2 (WeightedSample.weights_nonneg z q j)
        _ = C := by rw [← Finset.sum_mul, WeightedSample.weights_total, one_mul]
  · refine Filter.Eventually.of_forall fun q hq => ⟨rfl, fun j => ?_⟩
    let : World := q.world
    have h := (L q hq).onMain j
    rw [← show D q j = (L q hq).data j from dite_eq_left hq] at h
    exact h
  · refine Filter.Eventually.of_forall fun q hq => ⟨rfl, fun j => ?_⟩
    let : World := q.world
    have h := (L q hq).onArc j
    rw [← show D q j = (L q hq).data j from dite_eq_left hq] at h
    exact h
  · filter_upwards [hL] with q hq
    exact ⟨L q hq, hq.choose_spec, fun j => ⟨dite_eq_left hq, dite_eq_left hq⟩⟩

end Centres

open Centres in
/-- Lemma 17.1, `trrank.tex` 293–360, with (14.6), `trperiod.tex` 1160–1210, and #2332,
`Proof-GridProfiles` §§3–4: the bounds of `Frame.Displayed`, of the two `Room` conditions and of
`Frame.ActiveCosts` give, at almost every stage, the fields of `ReadyAt` for the slots of a good
sample at the transferred exponent `σ^*`, with two constants. -/
theorem Frame.Displayed.readyAt {f : Frame S h d} {P : ℕ} {σ : ℕ → ℝ}
    {U : Ultrafilter (Active.Stage u v c)}
    (hU : Tendsto Active.Stage.world U.toFilter World.good)
    (hD : f.Displayed w u P (indices hU)) (hc : f.common.Room w u P (indices hU))
    (ha : f.arc.Room w u P (indices hU)) (hA : f.ActiveCosts u σ (indices hU))
    {z : ∀ i, WeightedSample (f.Γ i) n}
    (hz : ∀ᶠ i in indices hU, ∀ j, (z i).index j ∈ f.good i) :
    ∃ Ng N : ℕ, ∀ᶠ q in U.toFilter,
      ReadyAt (M := q.world) (f.wires w width ε).b (f.wires w width ε).e u
        (fun j i => f.mainFlags i ((z i).index j)) (fun j i => f.arcFlags i ((z i).index j))
        P Ng N (Active.Stage.sample (M := q.world) σ q.i) q.i := by
  obtain ⟨Ca, hCa⟩ := hA
  obtain ⟨Nd, hNd⟩ := hD.dormantBound
  obtain ⟨Cg, hCg⟩ := hD.growth
  obtain ⟨Cc, hCc⟩ := hc
  obtain ⟨Ce, hCe⟩ := ha
  refine ⟨⌈Cg⌉₊, ⌈max Cc Ce⌉₊, ?_⟩
  set K := f.wires w width ε
  set am : Fin n → ℕ → Display S := fun j i => f.mainFlags i ((z i).index j)
  set aa : Fin n → ℕ → Display S := fun j i => f.arcFlags i ((z i).index j)
  set N := ⌈max Cc Ce⌉₊
  have hlog (k : ℕ) : 0 ≤ Real.log (u k) := Real.log_natCast_nonneg _
  have sbm : ∀ᶠ i in indices hU,
      (OrientationData.margin P : ℝ) * Real.log (u i) ≤ -(((K.b.region i).lo : ℝ) * Real.log 2) ∧
      (OrientationData.margin P : ℝ) * Real.log (u i) ≤ ((K.b.region i).hi : ℝ) * Real.log 2 ∧
      -(((K.b.region i).lo : ℝ) * Real.log 2) ≤ N * Real.log (u i) ∧
      ((K.b.region i).hi : ℝ) * Real.log 2 ≤ N * Real.log (u i) := by
    filter_upwards [hCc] with i hi
    have hC : Cc * Real.log (u i) ≤ N * Real.log (u i) :=
      mul_le_mul_of_nonneg_right ((le_max_left Cc Ce).trans (Nat.le_ceil _)) (hlog i)
    rw [← neg_mul]
    exact ⟨hi.1, hi.2.1, hi.2.2.1.trans hC, hi.2.2.2.trans hC⟩
  have sba : ∀ᶠ i in indices hU,
      (OrientationData.margin P : ℝ) * Real.log (u i) ≤ -(((K.e.region i).lo : ℝ) * Real.log 2) ∧
      (OrientationData.margin P : ℝ) * Real.log (u i) ≤ ((K.e.region i).hi : ℝ) * Real.log 2 ∧
      -(((K.e.region i).lo : ℝ) * Real.log 2) ≤ N * Real.log (u i) ∧
      ((K.e.region i).hi : ℝ) * Real.log 2 ≤ N * Real.log (u i) := by
    filter_upwards [hCe] with i hi
    have hC : Ce * Real.log (u i) ≤ N * Real.log (u i) :=
      mul_le_mul_of_nonneg_right ((le_max_right Cc Ce).trans (Nat.le_ceil _)) (hlog i)
    rw [← neg_mul]
    exact ⟨hi.1, hi.2.1, hi.2.2.1.trans hC, hi.2.2.2.trans hC⟩
  have hmarker : ∀ᶠ i in indices hU, ∀ j x, |(am j i).marker x| ≤ P ∧ |(aa j i).marker x| ≤ P :=
    (hD.marker.and hz).mono fun _ h j x => h.1 _ (h.2 j) x
  have hflags : ∀ᶠ i in indices hU, ∀ j,
      Fits P (am j i).active ∧ Fits P (am j i).dormant ∧ Fits P (aa j i).active ∧
        Fits P (aa j i).dormant :=
    (hD.flags.and hz).mono fun _ h j => h.1 _ (h.2 j)
  have hcost : ∀ᶠ i in indices hU, ∀ j,
      (am j i).activeBound ≤ Real.exp (Ca * (u i : ℝ) ^ σ i) ∧
        (aa j i).activeBound ≤ Real.exp (Ca * (u i : ℝ) ^ σ i) :=
    (hCa.and hz).mono fun _ h j => h.1 _ (h.2 j)
  have hdorm : ∀ᶠ i in indices hU, ∀ j,
      (am j i).dormantBound ≤ (u i : ℝ) ^ Nd ∧ (aa j i).dormantBound ≤ (u i : ℝ) ^ Nd :=
    (hNd.and hz).mono fun _ h j => h.1 _ (h.2 j)
  have heta : ∀ᶠ i in indices hU, ∀ j r η, (am j i).lengths r η .eta = η :=
    (hD.eta.and hz).mono fun _ h j => h.1 _ (h.2 j)
  have hsame : ∀ᶠ i in indices hU, ∀ j r η, (am j i).lengths r η = (aa j i).lengths r η :=
    (hD.same.and hz).mono fun _ h j => h.1 _ (h.2 j)
  have hgrowth : ∀ᶠ i in indices hU, ∀ j r η, η ∈ Set.Icc (0 : ℝ) 1 → ∀ s,
      |(am j i).lengths r η s| ≤ Cg * (1 + |r|) :=
    (hCg.and hz).mono fun _ h j => h.1 _ (h.2 j)
  have hmk := Filter.eventually_all.2 fun j : Fin n =>
    ((hU.eventually (abs_asVec_le (am j) P)).and
      ((Active.Stage.mem hU).mp (hmarker.mono fun _ h x => (h j x).1))).and
    ((hU.eventually (abs_asVec_le (aa j) P)).and
      ((Active.Stage.mem hU).mp (hmarker.mono fun _ h x => (h j x).2)))
  have hfl := Filter.eventually_all.2 fun j : Fin n =>
    ((hU.eventually (fits_star (am j) P)).and
      ((Active.Stage.mem hU).mp (hflags.mono fun _ h => And.intro (h j).1 (h j).2.1))).and
    ((hU.eventually (fits_star (aa j) P)).and
      ((Active.Stage.mem hU).mp (hflags.mono fun _ h => And.intro (h j).2.2.1 (h j).2.2.2)))
  have hexp (k : ℕ) : Real.exp (Ca * (u k : ℝ) ^ σ k) ≤ Real.exp (⌈Ca⌉₊ * (u k : ℝ) ^ σ k) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil Ca)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hac := Filter.eventually_all.2 fun j : Fin n =>
    ((hU.eventually (sample_le_exp_pow u (fun i => (am j i).activeBound) σ ⌈Ca⌉₊)).and
      ((Active.Stage.mem hU).mp (hcost.mono fun i h => (h j).1.trans (hexp i)))).and
    ((hU.eventually (sample_le_exp_pow u (fun i => (aa j i).activeBound) σ ⌈Ca⌉₊)).and
      ((Active.Stage.mem hU).mp (hcost.mono fun i h => (h j).2.trans (hexp i))))
  have hdm := Filter.eventually_all.2 fun j : Fin n =>
    ((hU.eventually (sample_le_pow u (fun i => (am j i).dormantBound) Nd)).and
      ((Active.Stage.mem hU).mp (hdorm.mono fun _ h => (h j).1))).and
    ((hU.eventually (sample_le_pow u (fun i => (aa j i).dormantBound) Nd)).and
      ((Active.Stage.mem hU).mp (hdorm.mono fun _ h => (h j).2)))
  have het := Filter.eventually_all.2 fun j : Fin n =>
    (hU.eventually (star_lengths_eta (am j))).and
      ((Active.Stage.mem hU).mp (heta.mono fun _ h => h j))
  have hsa := Filter.eventually_all.2 fun j : Fin n => Filter.eventually_all.2 fun s =>
    (hU.eventually (star_lengths_eq (am j) (aa j) s)).and
      ((Active.Stage.mem hU).mp (hsame.mono fun _ h => h j))
  have hgr := Filter.eventually_all.2 fun j : Fin n => Filter.eventually_all.2 fun s =>
    (hU.eventually (abs_star_lengths_le (am j) ⌈Cg⌉₊ s)).and
      ((Active.Stage.mem hU).mp (hgrowth.mono fun _ h r η hη s => (h j r η hη s).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil Cg) (by positivity))))
  filter_upwards [hU.eventually (Ix.finite_fixed S.extra), hU.eventually (Ix.finite_fixed S.shared),
    hmk, hfl, hac, hdm, het, hsa, hgr,
    (hU.eventually (digitCost_star K.b u (OrientationData.margin P) N)).and
      ((Active.Stage.mem hU).mp sbm),
    (hU.eventually (digitCost_star K.e u (OrientationData.margin P) N)).and
      ((Active.Stage.mem hU).mp sba),
    (hU.eventually (hi_star K.b K.e)).and ((Active.Stage.mem hU).mp hD.endpoint)]
    with q fi fj mk fl ac dm et sa gr bm ba en
  let : World := q.world
  have fi' : Finite (columns S.extra).E := fi
  have fj' : Finite (columns S.shared).E := fj
  obtain ⟨b₁, b₂, b₃, b₄⟩ := bm.1 q.i bm.2
  obtain ⟨a₁, a₂, a₃, a₄⟩ := ba.1 q.i ba.2
  obtain ⟨hbh, hbv, hbN⟩ := band_room q.scale b₁ b₂ b₃ b₄
  obtain ⟨hah, hav, -⟩ := band_room q.scale a₁ a₂ a₃ a₄
  exact
    { fi := fi'
      fj := fj'
      marker := fun j x => ⟨(mk j).1.1 q.i (mk j).1.2 x, (mk j).2.1 q.i (mk j).2.2 x⟩
      flags := fun j => ⟨(fl j).1.1 q.i (fl j).1.2, (fl j).2.1 q.i (fl j).2.2⟩
      activeCost := fun j =>
        ⟨poly_swell q.scale.one_le le_rfl ((ac j).1.1 q.i (ac j).1.2),
          poly_swell q.scale.one_le le_rfl ((ac j).2.1 q.i (ac j).2.2)⟩
      dormantCost := fun j => ⟨⟨Nd, (dm j).1.1 q.i (dm j).1.2⟩, ⟨Nd, (dm j).2.1 q.i (dm j).2.2⟩⟩
      eta := fun j => (et j).1 q.i (et j).2
      same := fun j R E s => (sa j s).1 q.i (sa j s).2 R E
      growth := fun j R E h₀ h₁ s => (gr j s).1 q.i (gr j s).2 R E h₀ h₁
      main := ⟨hbh, hbv, hbN⟩
      arc := ⟨hah, hav⟩
      endpoint := congrArg (level (sLog (Active.value u q.i))) (en.1 q.i en.2) }

/-- **The measured sample at the centres** (#2118): Lemma 17.1, `trrank.tex` 262–360, with the
geometric choices of §23.8, `trsync.tex` 112–131 (thermal data, Hodge grids, generic exponents,
geometric tests), in terms of `GridInputs.Input.exists_representing_grids` (every rate),
`GridInputs.Layer.sound` (the supplied layer), `GridInputs.Input.exists_generic` (genericity) and
`Frame.probes_of_measured` (the readings). Let `G` be a marked layer of radius `N` on the thermal
input, with the active size the height. Outside any countable set, the interval of the band
contains a limit `s` such that for every exponent sequence `σ → s` and every frame with algebraic
displays of ranges at most `P < N` (`Frame.Displayed`, both `Room`, `Frame.ArcOrders`) costing
`exp (C u ^ σ)` (`Frame.ActiveCosts`), whose registers satisfy the order bounds of
`Frame.Samples`, there are ordinary products and references (`Frame.LayerDistances`) whose
distance array is eventually bounded, with the following property. For every rate `c ≥ 1`, stage
ultrafilter with good worlds, index filter the ultrafilter of the thermal input and
`PreservesZero`, every good sample and all Hodge data `H`, the frame with these distances is
sampled at the centres with `H`, by profiles that read the displays and whose points are measured
on the layer at `σ^*` up to radius `N - 1` (`MeasuredPoints`), so that the products of the
distances represent them (`Frame.LayerDistances.common_rep`, `Frame.LayerDistances.arc_rep`).

Proof: from `GridInputs.Input.exists_certified`, `GridInputs.Input.exists_representing_grids`,
`GridInputs.Input.exists_generic`, `Frame.probes_of_measured`, `GridInputs.Layer.sound`,
`Frame.Displayed.readyAt`, `Centres.ReadyAt.picks` and `Centres.profiles_of_picks_with`. -/
theorem Frame.sampled_with_grid (Q : GridInputs.Input sch) (hu : ∀ i, u i = sch.scale i ^ 2)
    {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) {E : Set ℝ} (hE : E.Countable) :
    ∃ W : ∀ i, LocalScale (Q.engine i).arena, Q.Represents W ∧
      ∃ s ∈ Active.interval B, s ∉ E ∧ ∀ σ : ℕ → ℝ, Tendsto σ Q.Z.U (𝓝 s) →
      G.OnGrid u v B σ W ∧
      ∀ (f : Frame S h d) {P : ℕ}, P + 1 ≤ N → f.Displayed sch.scale u P Q.Z.U →
        f.common.Room sch.scale u P Q.Z.U → f.arc.Room sch.scale u P Q.Z.U →
        f.ArcOrders sch.scale width ε Q.Z.U → f.ActiveCosts u σ Q.Z.U →
        let F : Bands := ⟨S.format width, S.format width⟩
        let K := f.wires sch.scale width ε
        MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U
          F.exponent →
        MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
          F.exponent →
        ∃ L : f.LayerDistances Q G width ε σ t,
          (∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ≤ C) ∧
          ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u v c))
            (hU : Tendsto Active.Stage.world U.toFilter World.good),
            indices hU = Q.Z.U → PreservesZero U Q.Z.U →
            ∀ z : ((f.withDistances L.distance).lifts sch.scale width ε t).Sample,
              ((f.withDistances L.distance).lifts sch.scale width ε t).Good z Q.Z.U →
              ∀ H : Ranks.Hodge h d R,
                ∃ p : (f.withDistances L.distance).Sampled sch.scale width ε B U R t z,
                  p.H = H ∧ OnProfile f.mainFlags z p.main ∧ OnProfile f.arcFlags z p.arc ∧
                  MeasuredPoints K.b Q f.mainFlags z G.sheet (N - 1) σ U p.X ∧
                  MeasuredPoints K.e Q f.arcFlags z G.sheet (N - 1) σ U p.Y := by
  classical
  obtain ⟨W, s, hs, hsE, rep, grids⟩ := Q.exists_on_grid (v := v) hu B hE
  refine ⟨W, rep, s, hs, hsE, fun σ hσ =>
    ⟨grids σ hσ G, fun f P hP hD hc ha hH hA => ?_⟩⟩
  intro F K hOm hOa
  obtain ⟨L, hLC, hLp⟩ :=
    f.probes_of_measured (t := t) (v := v) Q hu G hP hD.toRanged hc ha hH σ hOm hOa
  refine ⟨L, hLC, fun c hc₁ U hU hl hz z hgood H => ?_⟩
  have hN : N - 1 + 1 ≤ N := by omega
  have grid := grids σ hσ G hN c hc₁ U hU hl hz
  have hD' : f.Displayed sch.scale u P (indices hU) := by rw [hl]; exact hD
  have hc' : f.common.Room sch.scale u P (indices hU) := by rw [hl]; exact hc
  have ha' : f.arc.Room sch.scale u P (indices hU) := by rw [hl]; exact ha
  have hA' : f.ActiveCosts u σ (indices hU) := by rw [hl]; exact hA
  have hz' : ∀ᶠ i in indices hU, ∀ j, (z i).index j ∈ f.good i := by rw [hl]; exact hgood
  obtain ⟨Ng, Nb, hR⟩ := hD'.readyAt (width := width) (ε := ε) hU hc' ha' hA' hz'
  let good (q : Active.Stage u v c) (Lp : Picks (M := q.world) K.b K.e u c
      (fun j i => f.mainFlags i ((z i).index j)) (fun j i => f.arcFlags i ((z i).index j)) B
      (Ng * (1 + Nb)) q.i) : Prop :=
    let : World := q.world
    let _ := Lp.fi
    let _ := Lp.fj
    ∀ j : Fin (Fintype.card (MeasuredFlags.Coordinates h d) + 1),
      (Lp.main j).OnSheet (Q.sheetAt G.sheet q.i) (N - 1) (Active.Stage.sample σ q.i) ∧
        (Lp.arc j).OnSheet (Q.sheetAt G.sheet q.i) (N - 1) (Active.Stage.sample σ q.i)
  have hL : ∀ᶠ q in U.toFilter, ∃ Lp, good q Lp := by
    filter_upwards [hR, grid] with q hRq hq
    let : World := q.world
    obtain ⟨hB, m, -, hg, sound⟩ := hq
    exact hRq.picks q.scale m hg hB sound
  obtain ⟨X, Y, y, main, arc, hy, hm, ha, hXY⟩ :=
    profiles_of_picks_with (r := (F.diagram ε K.P).r) (r' := K.a) good hL
  have hX : MeasuredPoints K.b Q f.mainFlags z G.sheet (N - 1) σ U X := by
    filter_upwards [hXY] with q ⟨Lp, hg, he⟩
    let : World := q.world
    exact ⟨Lp.fi, Lp.fj, fun j => ⟨Lp.main j, Lp.data j, Lp.onMain j, (hg j).1, (he j).1⟩⟩
  have hY : MeasuredPoints K.e Q f.arcFlags z G.sheet (N - 1) σ U Y := by
    filter_upwards [hXY] with q ⟨Lp, hg, he⟩
    let : World := q.world
    exact ⟨Lp.fi, Lp.fj, fun j => ⟨Lp.arc j, Lp.data j, Lp.onArc j, (hg j).2, (he j).2⟩⟩
  exact ⟨⟨X, Y, H, y, ⟨_, hy⟩, main, arc, (hLp U hU hl hz z hgood X Y hX hY).some⟩, rfl, hm, ha,
    hX, hY⟩

/-- The original measured sample of Lemma 17.1, forgetting the
raw representatives and the simultaneous grid certificate. -/
theorem Frame.sampled_of_layer (Q : GridInputs.Input sch) (hu : ∀ i, u i = sch.scale i ^ 2)
    {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) {E : Set ℝ} (hE : E.Countable) :
    ∃ s ∈ Active.interval B, s ∉ E ∧ ∀ σ : ℕ → ℝ, Tendsto σ Q.Z.U (𝓝 s) →
      ∀ (f : Frame S h d) {P : ℕ}, P + 1 ≤ N → f.Displayed sch.scale u P Q.Z.U →
        f.common.Room sch.scale u P Q.Z.U → f.arc.Room sch.scale u P Q.Z.U →
        f.ArcOrders sch.scale width ε Q.Z.U → f.ActiveCosts u σ Q.Z.U →
        let F : Bands := ⟨S.format width, S.format width⟩
        let K := f.wires sch.scale width ε
        MeasuredFlags.Orders (F.diagram ε K.P).A (F.diagram ε K.P).B sch.scale Q.Z.U
          F.exponent →
        MeasuredFlags.Orders (fun k => (K.a k).A) (fun k => (K.a k).B) sch.scale Q.Z.U
          F.exponent →
        ∃ L : f.LayerDistances Q G width ε σ t,
          (∃ C : ℝ, ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ a j, L.distance i a j ≤ C) ∧
          ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u v c))
            (hU : Tendsto Active.Stage.world U.toFilter World.good),
            indices hU = Q.Z.U → PreservesZero U Q.Z.U →
            ∀ z : ((f.withDistances L.distance).lifts sch.scale width ε t).Sample,
              ((f.withDistances L.distance).lifts sch.scale width ε t).Good z Q.Z.U →
              ∀ H : Ranks.Hodge h d R,
                ∃ p : (f.withDistances L.distance).Sampled sch.scale width ε B U R t z,
                  p.H = H ∧ OnProfile f.mainFlags z p.main ∧ OnProfile f.arcFlags z p.arc ∧
                  MeasuredPoints K.b Q f.mainFlags z G.sheet (N - 1) σ U p.X ∧
                  MeasuredPoints K.e Q f.arcFlags z G.sheet (N - 1) σ U p.Y := by
  obtain ⟨_, _, s, hs, hsE, h⟩ := Frame.sampled_with_grid (B := B) (v := v)
    (S := S) (h := h) (d := d) (R := R) (t := t) (width := width) (ε := ε) Q hu G hE
  exact ⟨s, hs, hsE, fun σ hσ => (h σ hσ).2⟩

end JointPlan

end
end SectionConjecture.LogBound
