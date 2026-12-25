import SectionConjecture.LogBound.JointPlan.Centres
import SectionConjecture.LogBound.JointPlan.Centres.Transfer

/-!
# The two profiles at the centres

Lemma 17.1 (`lem:table`), `trrank.tex` 268 and 293–360, with the length conventions (14.6),
`trperiod.tex` 1160–1210. On a weighted sample of the lifts of a frame, `Frame.profiles` builds
the profiles of the main and of the arc register. In every slot both read the ordinary flags,
markers and uncharged lengths of the selected lift on a grid of that slot (`OnProfile`), and their
averaged lengths are bounded. `Frame.sampled` adds the probes.

* `MarkedWires.Family.Room`, `Frame.Readable`: standard bounds on the bands and the displays;
* `abs_asVec_le`, `fits_star`, `sample_le_exp`, `sample_le_pow`, `star_lengths_eta`,
  `star_lengths_eq`, `abs_star_lengths_le`, `digitCost_star`, `hi_star`, `star_le_ratCast`: these
  bounds at an internal index;
* `band_room`, `poly_swell`, `exists_full`: one grid at one stage, with its gauge from
  `Active.assign`;
* `readLengths`, `Ready`, `Picks`, `Ready.picks`: the grids of all slots at one stage, on one grid
  system and one exponent, and the lengths read on them;
* `Picks.mainBatch`, `Picks.arcBatch`, `profiles_of_picks`: the batches, and the profiles over the
  stages, with an arbitrary bundle off the large set;
* `Frame.Readable.ready`, `Frame.profiles`, `Frame.sampled`: the assembly for a frame.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres
open FlagInterpolation (Fits)

attribute [local instance] Frame.finite Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {w u v : ℕ → ℕ} {h d R t c n : ℕ}
  {width ε : ℝ} {B : Scales.Band} {U : Ultrafilter (Active.Stage u v c)}

/-- (14.6), `trperiod.tex` 1160–1210: the band of a family holds the margin `27 P` of the markers
on both sides, in units of `log u`, and its endpoints are `O(log u)` binary digits from zero. -/
def _root_.SectionConjecture.LogBound.MarkedWires.Family.Room
    (a : MarkedWires.Family S h d) (w u : ℕ → ℕ) (P : ℕ) (l : Filter ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l,
    (Availability.OrientationData.margin P : ℝ) * Real.log (u i) ≤
      -((a.band (w i)).lo : ℝ) * Real.log 2 ∧
    (Availability.OrientationData.margin P : ℝ) * Real.log (u i) ≤
      ((a.band (w i)).hi : ℝ) * Real.log 2 ∧
    -((a.band (w i)).lo : ℝ) * Real.log 2 ≤ C * Real.log (u i) ∧
    ((a.band (w i)).hi : ℝ) * Real.log 2 ≤ C * Real.log (u i)

/-- Lemma 17.1, `trrank.tex` 268 and 293–360, with the bounds of the table after (14.6),
`trperiod.tex` 1160–1210: standard bounds on the displays of the selected lifts.

* `marker`, `flags`: the markers and the ranges of both flags are at most `P`;
* `activeBound`: the active frames cost `exp (C u ^ e)` for one fixed exponent `e < 1 - B.δ`
  (the manuscript's `exp (O(k ^ s))`, `trrank.tex` 353–354, at the exponent `s` of the grid). The
  inequality must be strict. At a stage the grid exponent `s` (`Equipped`) lies in `interval B`,
  above `1 - B.δ` but possibly arbitrarily close to it (`trperiod.tex` 440 and 1178–1183), while
  the internal copy `☆e` of a fixed real `e` lies, at almost every stage, below any one fixed
  rational number above `e`, though not below all of them at once (`World.good` has no countable
  intersections). A fixed rational number strictly between `e` and `1 - B.δ` therefore puts `☆e`
  below `s` at almost every stage (`Frame.Readable.ready`). For `e = 1 - B.δ` there is no such
  rational number, and `B.δ` need not be rational (the manuscript's can, `trperiod.tex` 443);
* `dormantBound`: the dormant frames cost a fixed power of `u`;
* `eta`, `same`, `growth`: the uncharged lengths return the active length, agree at the two
  centres, and grow at most linearly in the right end of the band;
* `endpoint`: the two bands have the same right end. -/
structure Frame.Readable (f : Frame S h d) (w u : ℕ → ℕ) (B : Scales.Band) (P : ℕ)
    (l : Filter ℕ) (z : ∀ i, WeightedSample (f.Γ i) n) : Prop where
  marker : ∀ᶠ i in l, ∀ j a, |(f.mainFlags i ((z i).index j)).marker a| ≤ P ∧
    |(f.arcFlags i ((z i).index j)).marker a| ≤ P
  flags : ∀ᶠ i in l, ∀ j,
    Fits P (f.mainFlags i ((z i).index j)).active ∧
    Fits P (f.mainFlags i ((z i).index j)).dormant ∧
    Fits P (f.arcFlags i ((z i).index j)).active ∧
    Fits P (f.arcFlags i ((z i).index j)).dormant
  activeBound : ∃ e < 1 - B.δ, ∃ C : ℝ, ∀ᶠ i in l, ∀ j,
    (f.mainFlags i ((z i).index j)).activeBound ≤ Real.exp (C * (u i : ℝ) ^ e) ∧
    (f.arcFlags i ((z i).index j)).activeBound ≤ Real.exp (C * (u i : ℝ) ^ e)
  dormantBound : ∃ N : ℕ, ∀ᶠ i in l, ∀ j,
    (f.mainFlags i ((z i).index j)).dormantBound ≤ (u i : ℝ) ^ N ∧
    (f.arcFlags i ((z i).index j)).dormantBound ≤ (u i : ℝ) ^ N
  eta : ∀ᶠ i in l, ∀ j r η, (f.mainFlags i ((z i).index j)).lengths r η .eta = η
  same : ∀ᶠ i in l, ∀ j r η,
    (f.mainFlags i ((z i).index j)).lengths r η = (f.arcFlags i ((z i).index j)).lengths r η
  growth : ∃ C : ℝ, ∀ᶠ i in l, ∀ j r η, η ∈ Set.Icc (0 : ℝ) 1 → ∀ s,
    |(f.mainFlags i ((z i).index j)).lengths r η s| ≤ C * (1 + |r|)
  endpoint : ∀ᶠ i in l, (f.common.band (w i)).hi = (f.arc.band (w i)).hi

/-- Lemma 17.1, `trrank.tex` 293–360: every pair of profiles of the frame that reads the displays
on its grids has probes. -/
def Frame.Probed (f : Frame S h d) (w : ℕ → ℕ) (width ε : ℝ) (B : Scales.Band)
    (U : Ultrafilter (Active.Stage u v c)) (t : ℕ) (z : (f.lifts w width ε t).Sample) : Prop :=
  let F : Bands := ⟨S.format width, S.format width⟩
  let K := f.wires w width ε
  ∀ (X : Points (F.diagram ε K.P).r w u v c) (Y : Points K.a w u v c)
    (y : Active.Stage u v c → RankProfiles.Data)
    (main : Construction.Profile B U y K.b (paired (F.diagram ε K.P).r z X))
    (arc : Construction.Profile B U y K.e (paired K.a z Y)),
    OnProfile f.mainFlags z main → OnProfile f.arcFlags z arc →
    Nonempty (Probes (F.diagram ε K.P) z X Y U t (slots z (f.lifts w width ε t).x))

namespace Centres

open ScalarCopy ScalarCopy.Labels PadCalculus Availability

section Transfer

/-- Lemma 17.1, `trrank.tex` 293–360: a standard bound on the markers of a sequence of displays
holds for the transferred markers at an internal index, on the internal columns. -/
theorem abs_asVec_le (a : ℕ → Display S) (P : ℕ) :
    ∀ᵂ M, ∀ [BandRules M] (i : ★ ℕ), test {n | ∀ x, |(a n).marker x| ≤ P} i →
      ∀ x : (columns S.extra).E ⊕ (columns S.shared).E,
        |asVec ℝ _ ✧((a i).marker) x| ≤ P := by
  eventually M =>
  intro _ i h x
  unfold test at h
  unfold asVec
  rw [‡(Stage.cast_nat P)]
  transfer [h]
  exact h _

/-- (14.6), `trperiod.tex` 1160–1210: standard ranges of the two flags of a sequence of displays
hold for the transferred flags at an internal index. -/
theorem fits_star (a : ℕ → Display S) (P : ℕ) :
    ∀ᵂ M, ∀ [BandRules M] [Finite (columns S.extra).E] [Finite (columns S.shared).E]
      (i : ★ ℕ), test {n | Fits P (a n).active ∧ Fits P (a n).dormant} i →
      Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).active)) ∧
      Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).dormant)) := by
  eventually M =>
  intro _ _ _ i h
  unfold test at h
  obtain ⟨F, hF⟩ : ∃ F : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
      F = ✧((a i).active) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
      G = ✧((a i).dormant) := ⟨_, rfl⟩
  rw [← hF, ← hG]
  refine ⟨‡(fits_asFlt P) _ F ?_, ‡(fits_asFlt P) _ G ?_⟩
  · transfer [h, hF]
    rw [hF]
    exact h.1
  · transfer [h, hG]
    rw [hG]
    exact h.2

/-- The table after (14.6), `trperiod.tex` 1160–1210: a standard bound `exp (N u ^ e)` holds at an
internal index. -/
theorem sample_le_exp (u : ℕ → ℕ) (g : ℕ → ℝ) (e : ℝ) (N : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n | g n ≤ Real.exp (N * (u n : ℝ) ^ e)} i →
      sample g i ≤ sExp ((N : ★ ℝ) * Active.value u i ^ (☆e : ★ ℝ)) := by
  eventually M =>
  intro i h
  unfold test at h
  rw [‡(Stage.cast_nat N)]
  unfold sample Active.value sExp
  transfer [h]
  exact h

/-- The table after (14.6), `trperiod.tex` 1160–1210: a standard bound by a fixed power of `u`
holds at an internal index. -/
theorem sample_le_pow (u : ℕ → ℕ) (g : ℕ → ℝ) (N : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n | g n ≤ (u n : ℝ) ^ N} i → sample g i ≤ Active.value u i ^ N := by
  eventually M =>
  intro i h
  unfold test at h
  rw [← RealAPI.rpow_natCast, ‡(Stage.cast_nat N)]
  unfold sample Active.value
  transfer [h]
  simpa [Real.rpow_natCast] using h

/-- Lemma 17.1, `trrank.tex` 268: if the uncharged lengths of a sequence of displays return the
active length, so do the transferred lengths at an internal index, at internal arguments. -/
theorem star_lengths_eta (a : ℕ → Display S) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n | ∀ r η, (a n).lengths r η .eta = η} i →
      ∀ R E : ★ ℝ, (☆((a i).lengths R E .eta) : ★ ℝ) = E := by
  eventually M =>
  intro i h R E
  unfold test at h
  transfer [h]
  exact h R E

/-- Lemma 17.1, `trrank.tex` 260: lengths that agree on two sequences of displays agree after
transfer, at internal arguments. -/
theorem star_lengths_eq (a b : ℕ → Display S) (s : RankProfiles.Slot) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n | ∀ r η, (a n).lengths r η = (b n).lengths r η} i →
      ∀ R E : ★ ℝ, (☆((a i).lengths R E s) : ★ ℝ) = ☆((b i).lengths R E s) := by
  eventually M =>
  intro i h R E
  unfold test at h
  transfer [h]
  rw [h R E]

/-- Lemma 17.1, `trrank.tex` 268: a standard bound on the uncharged lengths, linear in the right
end, for active lengths in `[0, 1]`, holds after transfer at internal arguments. -/
theorem abs_star_lengths_le (a : ℕ → Display S) (N : ℕ) (s : RankProfiles.Slot) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n | ∀ r η, η ∈ Set.Icc (0 : ℝ) 1 → ∀ s,
        |(a n).lengths r η s| ≤ N * (1 + |r|)} i →
      ∀ R E : ★ ℝ, 0 ≤ E → E ≤ 1 → |(☆((a i).lengths R E s) : ★ ℝ)| ≤ N * (1 + |R|) := by
  eventually M =>
  intro i h R E h₀ h₁
  unfold test at h
  rw [‡(Stage.cast_nat N)]
  transfer [h, h₀, h₁]
  exact h R E ⟨h₀, h₁⟩ s

variable {A B A' B' : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
  [∀ j, AddCommGroup (A' j)] [∀ j, AddCommGroup (B' j)]
  {f : ∀ j, B j →+ A j} {f' : ∀ j, B' j →+ A' j}

/-- (14.6), `trperiod.tex` 1160–1210: standard bounds on the binary endpoints of a sequence of
bands, in units of `log u`, hold at an internal index. -/
theorem digitCost_star {I J : Groups.FI} (p : Labels f I J) (u : ℕ → ℕ) (m N : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n |
        (m : ℝ) * Real.log (u n) ≤ -(((p.region n).lo : ℝ) * Real.log 2) ∧
        (m : ℝ) * Real.log (u n) ≤ ((p.region n).hi : ℝ) * Real.log 2 ∧
        -(((p.region n).lo : ℝ) * Real.log 2) ≤ N * Real.log (u n) ∧
        ((p.region n).hi : ℝ) * Real.log 2 ≤ N * Real.log (u n)} i →
      (m : ★ ℝ) * sLog (Active.value u i) ≤ -digitCost (p.band i).lo ∧
      (m : ★ ℝ) * sLog (Active.value u i) ≤ digitCost (p.band i).hi ∧
      -digitCost (p.band i).lo ≤ N * sLog (Active.value u i) ∧
      digitCost (p.band i).hi ≤ N * sLog (Active.value u i) := by
  eventually M =>
  intro i h
  unfold test at h
  unfold digitCost Labels.band Band.lo Band.hi Active.value sLog
  rw [‡(Stage.cast_nat m), ‡(Stage.cast_nat N)]
  transfer [h]
  exact h

/-- Lemma 17.1, `trrank.tex` 260: two sequences of bands with the same right ends have the same
right end at an internal index. -/
theorem hi_star {I J I' J' : Groups.FI} (p : Labels f I J) (p' : Labels f' I' J') :
    ∀ᵂ M, ∀ i : ★ ℕ, test {n | (p.region n).hi = (p'.region n).hi} i →
      (p.band i).hi = (p'.band i).hi := by
  eventually M =>
  intro i h
  unfold test at h
  unfold Labels.band Band.hi
  transfer [h]
  exact h

/-- The generic exponent of (14.6), `trperiod.tex` 1178–1183: a fixed real number below a fixed
rational number stays below it in the internal world. -/
theorem star_le_ratCast {e : ℝ} {p₀ : ℚ} (h : e ≤ p₀) : ∀ᵂ M, (☆e : ★ ℝ) ≤ (p₀ : ★ ℝ) := by
  eventually M =>
  rw [‡(Stage.cast_rat p₀)]
  transfer
  exact h

end Transfer

section Stage

variable [M : World] [Arith M] [BandRules M]

/-- (14.6), `trperiod.tex` 1160–1210: a band whose binary endpoints are at most `N log k` from zero
and hold the margin `m` on both sides holds `m`, is bounded at the scale `log k`, and has its right
end at most `N`. -/
theorem band_room {k : ★ ℝ} (hk : Huge k) {J : Band} {m N : ℕ}
    (h₁ : (m : ★ ℝ) * sLog k ≤ -digitCost J.lo) (h₂ : (m : ★ ℝ) * sLog k ≤ digitCost J.hi)
    (h₃ : -digitCost J.lo ≤ N * sLog k) (h₄ : digitCost J.hi ≤ N * sLog k) :
    J.Holds (sLog k) m ∧ Valid k J ∧ J.right (sLog k) ≤ N := by
  have hρ : 0 < sLog k := hk.log.pos
  have hl : J.left (sLog k) = trim (digitCost J.lo / sLog k) := rfl
  have hr : J.right (sLog k) = trim (digitCost J.hi / sLog k) := rfl
  have l₁ : J.left (sLog k) ≤ -(m : ★ ℝ) := by
    rw [hl, ← trim_natCast m, ← map_neg]
    exact trim_mono ((div_le_iff₀ hρ).2 (by linarith))
  have l₂ : -(N : ★ ℝ) ≤ J.left (sLog k) := by
    rw [hl, ← trim_natCast N, ← map_neg]
    exact trim_mono ((le_div_iff₀ hρ).2 (by linarith))
  have r₁ : (m : ★ ℝ) ≤ J.right (sLog k) := by
    rw [hr, ← trim_natCast m]
    exact trim_mono ((le_div_iff₀ hρ).2 (by linarith))
  have r₂ : J.right (sLog k) ≤ N := by
    rw [hr, ← trim_natCast N]
    exact trim_mono ((div_le_iff₀ hρ).2 (by linarith))
  refine ⟨⟨l₁, r₁⟩, ⟨?_, ?_⟩, r₂⟩
  · exact (Limited.natCast N).neg.between (Limited.natCast m).neg l₂ l₁
  · exact (Limited.natCast m).between (Limited.natCast N) r₁ r₂

omit [BandRules M] in
/-- The table after (14.6), `trperiod.tex` 1160–1210: a bound `exp (N k ^ e)` with an exponent `e`
below `β` is polynomial in the active scale `swell k β`. -/
theorem poly_swell {k β e x : ★ ℝ} (hk : 1 ≤ k) (he : e ≤ β) {N : ℕ}
    (hx : x ≤ sExp ((N : ★ ℝ) * k ^ e)) : Poly (swell k β) x := by
  refine ⟨N, hx.trans ?_⟩
  rw [swell, ← RealAPI.exp_nat_mul, RealAPI.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (RealAPI.rpow_le_rpow_of_exponent_le hk he) (Nat.cast_nonneg N)

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
  {f : ∀ j, B j →+ A j} {p : Labels f S.extra S.shared} {i : ★ ℕ}

/-- Lemma 17.1, `trrank.tex` 293–360, with the marker gauges of (14.6), `trperiod.tex` 1160–1210:
on a grid system with a generic exponent `β`, a list reads a display at an internal index. The
gauge comes from `Active.assign` at the standard parts of the transferred markers. -/
theorem exists_full [Finite (columns S.extra).E] [Finite (columns S.shared).E]
    {a : ℕ → Display S} {P : ℕ} (hk : Huge (Active.value u i)) {Ar : ★ Arena}
    (m : GridSystem (Active.value u i) Ar c) {β : ★ ℝ} (hβ : m.Generic β)
    (hv : ∀ x, |asVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).marker) x| ≤ P)
    (hF : Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).active)))
    (hG : Fits P (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).dormant)))
    (hroom : (p.band i).Holds (sLog (Active.value u i)) (OrientationData.margin P))
    (hvalid : Valid (Active.value u i) (p.band i))
    (hA : Poly (swell (Active.value u i) β) (sample (fun n => (a n).activeBound) i))
    (hD : Poly (Active.value u i) (sample (fun n => (a n).dormantBound) i))
    {x : RankProfiles.Data}
    (hx : ∀ j, x j = st ✧((a i).lengths ⬡(realEmbed (st ((p.band i).right
      (sLog (Active.value u i))))) ⬡(realEmbed (x .eta)) j)) :
    ∃ g : p.Full u i c, g.β = β ∧ length g.m g.β = length m β ∧ OnGrid a g x := by
  have hw : ∀ x, |st (asVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).marker) x)|
      ≤ P := fun x => by
    have hl := (Limited.natCast P).of_abs_le (hv x)
    rw [← st_abs, ← st_natCast P]
    exact hl.abs.st_mono (Limited.natCast P) (hv x)
  obtain ⟨Y, hYF, hYG, hm, hc⟩ := Active.assign hk hw hF hG
  exact ⟨⟨Ar, m, β, hβ, P, _, Y, hm, hc, hvalid⟩, rfl, rfl,
    ⟨hYF, hYG, fun _ => rfl, hroom, hA, hD, hx⟩⟩

end Stage

section Lengths

variable [M : World] [Arith M]

/-- Lemma 17.1, `trrank.tex` 268: the uncharged lengths of a sequence of displays at an internal
index, read at the right end `r` of the band and at the active length `η`, both entering as
internal numbers through `realEmbed`. -/
def readLengths (a : ℕ → Display S) (i : ★ ℕ) (r η : ℝ) : RankProfiles.Data :=
  fun s => st ✧((a i).lengths ⬡(realEmbed r) ⬡(realEmbed η) s)

variable {a b : ℕ → Display S} {i : ★ ℕ}

/-- Lemma 17.1, `trrank.tex` 268: the lengths read at `η` return the active length `η`. -/
theorem readLengths_eta (h : ∀ R E : ★ ℝ, (☆((a i).lengths R E .eta) : ★ ℝ) = E) (r η : ℝ) :
    readLengths a i r η .eta = η := by
  unfold readLengths
  rw [h]
  exact st_map_real realEmbed η

/-- Lemma 17.1, `trrank.tex` 260: lengths that agree at all internal arguments are read
alike. -/
theorem readLengths_congr
    (h : ∀ (R E : ★ ℝ) s, (☆((a i).lengths R E s) : ★ ℝ) = ☆((b i).lengths R E s)) (r η : ℝ) :
    readLengths a i r η = readLengths b i r η :=
  funext fun s => congrArg st (h _ _ s)

/-- Lemma 17.1, `trrank.tex` 268: a bound linear in the right end passes to the lengths read at an
active length in `[0, 1]`. -/
theorem abs_readLengths_le {N : ℕ}
    (h : ∀ R E : ★ ℝ, 0 ≤ E → E ≤ 1 → ∀ s, |(☆((a i).lengths R E s) : ★ ℝ)| ≤ N * (1 + |R|))
    (r : ℝ) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) (s : RankProfiles.Slot) :
    |readLengths a i r η s| ≤ N * (1 + |r|) := by
  have h₀ : (0 : ★ ℝ) ≤ realEmbed η := by simpa using realEmbed.monotone' hη.1
  have h₁ : realEmbed η ≤ 1 := by simpa using realEmbed.monotone' hη.2
  have hb := h (realEmbed r) (realEmbed η) h₀ h₁ s
  have hR : Limited ((N : ★ ℝ) * (1 + |realEmbed r|)) :=
    (Limited.natCast N).mul (Limited.one.add (Limited.map_real realEmbed r).abs)
  unfold readLengths
  rw [← st_abs]
  refine ((hR.of_abs_le hb).abs.st_mono hR hb).trans_eq ?_
  rw [(Limited.natCast N).st_mul (Limited.one.add (Limited.map_real realEmbed r).abs),
    Limited.one.st_add (Limited.map_real realEmbed r).abs, st_abs, st_map_real, st_one,
    st_natCast]

end Lengths

section Picks

variable {A B A' B' : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
  [∀ j, AddCommGroup (A' j)] [∀ j, AddCommGroup (B' j)]
  {f : ∀ j, B j →+ A j} {f' : ∀ j, B' j →+ A' j}

/-- Lemma 17.1, `trrank.tex` 293–360, with (14.6), `trperiod.tex` 1160–1210: the bounds of
`Frame.Readable` and of `MarkedWires.Family.Room` at one internal index, as the grids use them,
for the displays `am j` and `aa j` of the two lists in each slot `j` and the labels `p`, `p'` of
the two registers. The active frames are polynomial in the active scale at every exponent above
`realEmbed s₀`; the right end of the main band is at most `N`; the lengths grow at most like
`Ng` times the right end. -/
structure Ready [M : World] [Arith M] [BandRules M] (p : Labels f S.extra S.shared)
    (p' : Labels f' S.extra S.shared) (u : ℕ → ℕ) (am aa : Fin n → ℕ → Display S)
    (P Ng N : ℕ) (s₀ : ℝ) (i : ★ ℕ) : Prop where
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
  activeCost : ∀ j (β : ★ ℝ), realEmbed s₀ ≤ β →
    Poly (swell (Active.value u i) β) (sample (fun n => (am j n).activeBound) i) ∧
    Poly (swell (Active.value u i) β) (sample (fun n => (aa j n).activeBound) i)
  dormantCost : ∀ j, Poly (Active.value u i) (sample (fun n => (am j n).dormantBound) i) ∧
    Poly (Active.value u i) (sample (fun n => (aa j n).dormantBound) i)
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

/-- Lemma 17.1, `trrank.tex` 293–360: the grids at one internal index. In each slot `j` there is a
grid of the main list reading the displays `am j` and a grid of the arc list reading `aa j`, at
exponents retained by the band `b`, and both read the same lengths `data j`, bounded by `C`. -/
structure Picks [M : World] [Arith M] [BandRules M] (p : Labels f S.extra S.shared)
    (p' : Labels f' S.extra S.shared) (u : ℕ → ℕ) (c : ℕ) (am aa : Fin n → ℕ → Display S)
    (b : Scales.Band) (C : ℝ) (i : ★ ℕ) where
  [fi : Finite (columns S.extra).E]
  [fj : Finite (columns S.shared).E]
  main : ℕ → p.Full u i c
  arc : ℕ → p'.Full u i c
  data : Fin n → RankProfiles.Data
  bound : ∀ j s, |data j s| ≤ C
  retained : ∀ j : Fin n, st (main j).β ∈ interval b ∧ st (arc j).β ∈ interval b
  active : ∀ j : Fin n, data j .eta = length (main j).m (main j).β ∧
    data j .eta = length (arc j).m (arc j).β
  onMain : ∀ j : Fin n, OnGrid (am j) (main j) (data j)
  onArc : ∀ j : Fin n, OnGrid (aa j) (arc j) (data j)

/-- Lemma 17.1, `trrank.tex` 293–360, with (14.6), `trperiod.tex` 1160–1210: where the bounds
hold, one grid system and one generic exponent `s` in the interval of the band serve all slots and
both lists. The lengths are read at the right end of the main band, which is also the right end
of the arc band, and at the active length of the grid. -/
theorem Ready.picks {p : Labels f S.extra S.shared} {p' : Labels f' S.extra S.shared}
    {am aa : Fin n → ℕ → Display S} {P Ng N : ℕ} {s₀ : ℝ} {b : Scales.Band} [NeZero n]
    (q : Active.Stage u v c) (hR : Ready (M := q.world) p p' u am aa P Ng N s₀ q.i)
    (hs₀ : s₀ ≤ 1 - b.δ) :
    Nonempty (Picks (M := q.world) p p' u c am aa b (Ng * (1 + N)) q.i) := by
  let : World := q.world
  have := hR.fi
  have := hR.fj
  obtain ⟨e₀, he₀⟩ := q.fuel
  obtain ⟨_, hS⟩ := q.grid _ q.scale
  obtain ⟨m, -, hm⟩ := hS Unit (fun _ => e₀) (fun _ => he₀)
  obtain ⟨s, hs, -, η, hη⟩ := hm b ∅ Set.countable_empty
  obtain ⟨hηI, hβ⟩ := hη ()
  obtain ⟨hgen, hlen⟩ := hβ (realEmbed s) (st_map_real realEmbed s)
  have hβ₀ : realEmbed s₀ ≤ realEmbed s := realEmbed.monotone' (hs₀.trans hs.1.le)
  have hη₀ : η () ∈ Set.Icc (0 : ℝ) 1 := ⟨(floor_pos b).le.trans hηI.1, hηI.2⟩
  set r := st ((p.band q.i).right (sLog (Active.value u q.i)))
  have hr₀ : 0 ≤ r := st_nonneg ((Nat.cast_nonneg _).trans hR.main.1.2)
  have hrN : r ≤ N := by
    have h := hR.main.2.1.2.st_mono (Limited.natCast N) hR.main.2.2
    rwa [st_natCast] at h
  let x : Fin n → RankProfiles.Data := fun j => readLengths (am j) q.i r (η ())
  have hxη : ∀ j, x j .eta = η () := fun j => readLengths_eta (hR.eta j) _ _
  have hmain : ∀ j : Fin n, ∃ g : p.Full u q.i c, g.β = realEmbed s ∧
      length g.m g.β = length (m ()) (realEmbed s) ∧ OnGrid (am j) g (x j) := fun j =>
    exists_full q.scale (m ()) hgen (fun y => (hR.marker j y).1) (hR.flags j).1.1
      (hR.flags j).1.2 hR.main.1 hR.main.2.1 (hR.activeCost j _ hβ₀).1 (hR.dormantCost j).1
      (fun t => by rw [hxη j]; rfl)
  have harc : ∀ j : Fin n, ∃ g : p'.Full u q.i c, g.β = realEmbed s ∧
      length g.m g.β = length (m ()) (realEmbed s) ∧ OnGrid (aa j) g (x j) := fun j =>
    exists_full q.scale (m ()) hgen (fun y => (hR.marker j y).2) (hR.flags j).2.1
      (hR.flags j).2.2 hR.arc.1 hR.arc.2 (hR.activeCost j _ hβ₀).2 (hR.dormantCost j).2
      (fun t => by
        rw [hxη j, ← hR.endpoint]
        exact congrFun (readLengths_congr (hR.same j) r (η ())) t)
  choose G hGβ hGl hGo using hmain
  choose H hHβ hHl hHo using harc
  let G' : ℕ → p.Full u q.i c := fun j => if hj : j < n then G ⟨j, hj⟩ else G 0
  let H' : ℕ → p'.Full u q.i c := fun j => if hj : j < n then H ⟨j, hj⟩ else H 0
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
    onArc := fun j => ?_ }⟩
  · refine (abs_readLengths_le (hR.growth j) r hη₀ t).trans ?_
    exact mul_le_mul_of_nonneg_left ((add_le_add_iff_left 1).2 ((abs_of_nonneg hr₀).trans_le hrN))
      (Nat.cast_nonneg Ng)
  · rw [hG' j, hH' j, hGβ j, hHβ j, st_map_real]
    exact ⟨hs, hs⟩
  · rw [hG' j, hH' j, hGl j, hHl j, hxη j, hlen]
    exact ⟨rfl, rfl⟩
  · rw [hG' j]
    exact hGo j
  · rw [hH' j]
    exact hHo j

variable [M : World] [Arith M] [BandRules M] {p : Labels f S.extra S.shared}
  {p' : Labels f' S.extra S.shared} {am aa : Fin n → ℕ → Display S} {b : Scales.Band} {C : ℝ}
  {i : ★ ℕ}

/-- Lemma 17.1, `trrank.tex` 293–360: the batch of the main list on the grids of the picks, with
the given weights. -/
def Picks.mainBatch (L : Picks p p' u c am aa b C i) (wt : Fin n → ℝ) (h₀ : ∀ j, 0 ≤ wt j)
    (h₁ : ∑ j, wt j = 1) : p.Batch u i c where
  fi := L.fi
  fj := L.fj
  grids := L.main
  n := n
  weight := wt
  nonneg := h₀
  total := h₁

/-- Lemma 17.1, `trrank.tex` 293–360: the batch of the arc list on the grids of the picks, with
the given weights. -/
def Picks.arcBatch (L : Picks p p' u c am aa b C i) (wt : Fin n → ℝ) (h₀ : ∀ j, 0 ≤ wt j)
    (h₁ : ∑ j, wt j = 1) : p'.Batch u i c where
  fi := L.fi
  fj := L.fj
  grids := L.arc
  n := n
  weight := wt
  nonneg := h₀
  total := h₁

end Picks

open Flags in
/-- Lemma 17.1, `trrank.tex` 293–360: picks at almost every stage give the profiles of both lists
on the points and weights of the sample, reading the displays of the selected lifts on their grids,
with bounded averaged lengths. Off the large set the points are those of an arbitrary bundle
(`ScalarCopy.available`) and the lengths vanish. -/
theorem profiles_of_picks {r r' : ℕ → Registers} [∀ k, Alphabet (r k).A]
    [∀ k, Alphabet (r k).B] [∀ k, Alphabet (r' k).A] [∀ k, Alphabet (r' k).B] {w : ℕ → ℕ}
    {p : Labels (fun j => (r (w j)).f) S.extra S.shared}
    {p' : Labels (fun j => (r' (w j)).f) S.extra S.shared} {Γ : ℕ → Type}
    {z : ∀ i, WeightedSample (Γ i) n} {a a' : ∀ i, Γ i → Display S} {b : Scales.Band} {C : ℝ}
    {U : Ultrafilter (Active.Stage u v c)}
    (hL : ∀ᶠ q in U.toFilter, Nonempty (Picks (M := q.world) p p' u c
      (fun j i => a i ((z i).index j)) (fun j i => a' i ((z i).index j)) b C q.i)) :
    ∃ (X : Points r w u v c) (Y : Points r' w u v c)
      (y : Active.Stage u v c → RankProfiles.Data)
      (main : Construction.Profile b U y p (paired r z X))
      (arc : Construction.Profile b U y p' (paired r' z Y)),
      (∀ᶠ q in U.toFilter, ∀ s, y q s ∈ Set.Icc (-C) C) ∧
      OnProfile a z main ∧ OnProfile a' z arc := by
  classical
  let keep (q : Active.Stage u v c) : Prop := Nonempty (Picks (M := q.world) p p' u c
    (fun j i => a i ((z i).index j)) (fun j i => a' i ((z i).index j)) b C q.i)
  let L (q : Active.Stage u v c) (hq : keep q) := hq.some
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
      same := fun q hq => ?_ }, ?_, ?_, ?_⟩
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

end Centres

open ScalarCopy ScalarCopy.Labels PadCalculus Availability

/-- Lemma 17.1, `trrank.tex` 293–360, with (14.6), `trperiod.tex` 1160–1210: the bounds of
`Frame.Readable` and of the two `Room` conditions hold at almost every stage, with one exponent
`s₀ ≤ 1 - B.δ` and two constants. The exponent is a fixed rational number between the exponent of
the active bound and `1 - B.δ`. -/
theorem Frame.Readable.ready {f : Frame S h d} {P : ℕ}
    (hU : Tendsto Active.Stage.world U.toFilter World.good)
    {z : ∀ i, WeightedSample (f.Γ i) n} (hr : f.Readable w u B P (indices hU) z)
    (hc : f.common.Room w u P (indices hU)) (ha : f.arc.Room w u P (indices hU)) :
    ∃ (s₀ : ℝ) (Ng N : ℕ), s₀ ≤ 1 - B.δ ∧ ∀ᶠ q in U.toFilter,
      Ready (M := q.world) (f.wires w width ε).b (f.wires w width ε).e u
        (fun j i => f.mainFlags i ((z i).index j)) (fun j i => f.arcFlags i ((z i).index j))
        P Ng N s₀ q.i := by
  obtain ⟨e, he, Ca, hCa⟩ := hr.activeBound
  obtain ⟨Nd, hNd⟩ := hr.dormantBound
  obtain ⟨Cg, hCg⟩ := hr.growth
  obtain ⟨Cc, hCc⟩ := hc
  obtain ⟨Ce, hCe⟩ := ha
  obtain ⟨p₀, hep, hp₀⟩ := exists_rat_btwn he
  refine ⟨p₀, ⌈Cg⌉₊, ⌈max Cc Ce⌉₊, hp₀.le, ?_⟩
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
  have hmk := Filter.eventually_all.2 fun j : Fin n =>
    ((hU.eventually (abs_asVec_le (am j) P)).and
      ((Stage.mem hU).mp (hr.marker.mono fun _ h x => (h j x).1))).and
    ((hU.eventually (abs_asVec_le (aa j) P)).and
      ((Stage.mem hU).mp (hr.marker.mono fun _ h x => (h j x).2)))
  have hfl := Filter.eventually_all.2 fun j : Fin n =>
    ((hU.eventually (fits_star (am j) P)).and
      ((Stage.mem hU).mp (hr.flags.mono fun _ h => And.intro (h j).1 (h j).2.1))).and
    ((hU.eventually (fits_star (aa j) P)).and
      ((Stage.mem hU).mp (hr.flags.mono fun _ h => And.intro (h j).2.2.1 (h j).2.2.2)))
  have hexp (k : ℕ) : Real.exp (Ca * (u k : ℝ) ^ e) ≤ Real.exp (⌈Ca⌉₊ * (u k : ℝ) ^ e) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.le_ceil Ca)
      (Real.rpow_nonneg (Nat.cast_nonneg _) e))
  have hac := Filter.eventually_all.2 fun j : Fin n =>
    ((hU.eventually (sample_le_exp u (fun i => (am j i).activeBound) e ⌈Ca⌉₊)).and
      ((Stage.mem hU).mp (hCa.mono fun i h => (h j).1.trans (hexp i)))).and
    ((hU.eventually (sample_le_exp u (fun i => (aa j i).activeBound) e ⌈Ca⌉₊)).and
      ((Stage.mem hU).mp (hCa.mono fun i h => (h j).2.trans (hexp i))))
  have hdm := Filter.eventually_all.2 fun j : Fin n =>
    ((hU.eventually (sample_le_pow u (fun i => (am j i).dormantBound) Nd)).and
      ((Stage.mem hU).mp (hNd.mono fun _ h => (h j).1))).and
    ((hU.eventually (sample_le_pow u (fun i => (aa j i).dormantBound) Nd)).and
      ((Stage.mem hU).mp (hNd.mono fun _ h => (h j).2)))
  have het := Filter.eventually_all.2 fun j : Fin n =>
    (hU.eventually (star_lengths_eta (am j))).and ((Stage.mem hU).mp (hr.eta.mono fun _ h => h j))
  have hsa := Filter.eventually_all.2 fun j : Fin n => Filter.eventually_all.2 fun s =>
    (hU.eventually (star_lengths_eq (am j) (aa j) s)).and
      ((Stage.mem hU).mp (hr.same.mono fun _ h => h j))
  have hgr := Filter.eventually_all.2 fun j : Fin n => Filter.eventually_all.2 fun s =>
    (hU.eventually (abs_star_lengths_le (am j) ⌈Cg⌉₊ s)).and
      ((Stage.mem hU).mp (hCg.mono fun _ h r η hη s => (h j r η hη s).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil Cg) (by positivity))))
  filter_upwards [hU.eventually (Ix.finite_fixed S.extra), hU.eventually (Ix.finite_fixed S.shared),
    hmk, hfl, hac, hdm, het, hsa, hgr, hU.eventually (star_le_ratCast hep.le),
    (hU.eventually (digitCost_star K.b u (OrientationData.margin P) N)).and ((Stage.mem hU).mp sbm),
    (hU.eventually (digitCost_star K.e u (OrientationData.margin P) N)).and ((Stage.mem hU).mp sba),
    (hU.eventually (hi_star K.b K.e)).and ((Stage.mem hU).mp hr.endpoint)]
    with q fi fj mk fl ac dm et sa gr ex bm ba en
  let : World := q.world
  have fi' : Finite (columns S.extra).E := fi
  have fj' : Finite (columns S.shared).E := fj
  have ex' : (☆e : ★ ℝ) ≤ realEmbed (p₀ : ℝ) := (map_ratCast realEmbed p₀).symm ▸ ex
  obtain ⟨b₁, b₂, b₃, b₄⟩ := bm.1 q.i bm.2
  obtain ⟨a₁, a₂, a₃, a₄⟩ := ba.1 q.i ba.2
  obtain ⟨hbh, hbv, hbN⟩ := band_room q.scale b₁ b₂ b₃ b₄
  obtain ⟨hah, hav, -⟩ := band_room q.scale a₁ a₂ a₃ a₄
  exact
    { fi := fi'
      fj := fj'
      marker := fun j x => ⟨(mk j).1.1 q.i (mk j).1.2 x, (mk j).2.1 q.i (mk j).2.2 x⟩
      flags := fun j => ⟨(fl j).1.1 q.i (fl j).1.2, (fl j).2.1 q.i (fl j).2.2⟩
      activeCost := fun j β hβ =>
        ⟨poly_swell q.scale.one_le (ex'.trans hβ) ((ac j).1.1 q.i (ac j).1.2),
          poly_swell q.scale.one_le (ex'.trans hβ) ((ac j).2.1 q.i (ac j).2.2)⟩
      dormantCost := fun j => ⟨⟨Nd, (dm j).1.1 q.i (dm j).1.2⟩, ⟨Nd, (dm j).2.1 q.i (dm j).2.2⟩⟩
      eta := fun j => (et j).1 q.i (et j).2
      same := fun j R E s => (sa j s).1 q.i (sa j s).2 R E
      growth := fun j R E h₀ h₁ s => (gr j s).1 q.i (gr j s).2 R E h₀ h₁
      main := ⟨hbh, hbv, hbN⟩
      arc := ⟨hah, hav⟩
      endpoint := congrArg (level (sLog (Active.value u q.i))) (en.1 q.i en.2) }

/-- Lemma 17.1, `trrank.tex` 268 and 293–360, with (14.6), `trperiod.tex` 1160–1210: on a weighted
sample of the lifts of a frame with readable displays and room in both bands, the main and the arc
register have profiles on the points and weights of the sample. Both read, in every slot, the
displays of the selected lift on a grid of the slot, and the averaged lengths are bounded.

Proof: from `Frame.Readable.ready`, `Ready.picks` and `profiles_of_picks`. -/
theorem Frame.profiles (f : Frame S h d) {P : ℕ}
    (hU : Tendsto Active.Stage.world U.toFilter World.good)
    {z : (f.lifts w width ε t).Sample}
    (hr : f.Readable w u B P (indices hU) z)
    (hc : f.common.Room w u P (indices hU)) (ha : f.arc.Room w u P (indices hU)) :
    let F : Bands := ⟨S.format width, S.format width⟩
    let K := f.wires w width ε
    ∃ (X : Points (F.diagram ε K.P).r w u v c) (Y : Points K.a w u v c)
      (y : Active.Stage u v c → RankProfiles.Data)
      (main : Construction.Profile B U y K.b (paired (F.diagram ε K.P).r z X))
      (arc : Construction.Profile B U y K.e (paired K.a z Y)),
      (∃ C : ℝ, ∀ᶠ q in U.toFilter, ∀ s, y q s ∈ Set.Icc (-C) C) ∧
      OnProfile f.mainFlags z main ∧ OnProfile f.arcFlags z arc := by
  intro F K
  obtain ⟨s₀, Ng, N, hs₀, hR⟩ := hr.ready (width := width) (ε := ε) hU hc ha
  obtain ⟨X, Y, y, main, arc, hy, hm, hn⟩ :=
    profiles_of_picks (r := (F.diagram ε K.P).r) (r' := K.a) (hR.mono fun q hq => hq.picks q hs₀)
  exact ⟨X, Y, y, main, arc, ⟨_, hy⟩, hm, hn⟩

/-- Lemma 17.1, `trrank.tex` 293–360: with probes for every pair of profiles that reads the
displays, the frame is sampled at the centres with any Hodge data, by profiles that read the
displays.

Proof: from `Frame.profiles` and the probes. -/
theorem Frame.sampled (f : Frame S h d) (H : Ranks.Hodge h d R) {P : ℕ}
    (hU : Tendsto Active.Stage.world U.toFilter World.good)
    {z : (f.lifts w width ε t).Sample}
    (hr : f.Readable w u B P (indices hU) z)
    (hc : f.common.Room w u P (indices hU)) (ha : f.arc.Room w u P (indices hU))
    (probes : f.Probed w width ε B U t z) :
    ∃ p : f.Sampled w width ε B U R t z,
      p.H = H ∧ OnProfile f.mainFlags z p.main ∧ OnProfile f.arcFlags z p.arc := by
  obtain ⟨X, Y, y, main, arc, hy, hm, hn⟩ := f.profiles (v := v) hU hr hc ha
  exact ⟨⟨X, Y, H, y, hy, main, arc, (probes X Y y main arc hm hn).some⟩, rfl, hm, hn⟩

end
end SectionConjecture.LogBound.JointPlan
