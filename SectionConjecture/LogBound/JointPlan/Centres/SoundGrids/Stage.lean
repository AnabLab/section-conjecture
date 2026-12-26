import SectionConjecture.LogBound.JointPlan.Centres.SoundGrids.Clamp
import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Construction
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Start
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Middle
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Bound
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Proof
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Error

/-!
# Thermal grids at every rate, at the stages

`Proof-ProbeRate` §§5–6 (blueprint, #2349), for the Hodge grids of §23.8, `trsync.tex` 112–116.
Let `x_i` be certified paths at depths `n_i → ∞` and `W'_i` a second ordinary sheet with the
bounds of `Proof-ProbeRate` §4 (`SoundGrids.Bounds`) which represents the same limiting objects as
`wave(x_i)` at every fixed site. At almost every stage of a stage ultrafilter with good worlds,
index filter the given ultrafilter and `PreservesZero`:

* `SoundGrids.eventually_base`: the pinned construction at its own rate, launched on the
  transferred certificate (openai/math `Grid/Refine/Start.lean`), gives a base with raw sheet
  `wave(x)^*` and its subgrid;
* `SoundGrids.eventually_sound`: at all standard sites at once, the transferred cells of two
  sheets with the same limiting objects are sound for the same nodes (§5, `PreservesZero` on one
  weighted supremum);
* `SoundGrids.eventually_frameFields`: the transferred bounds of §4 give the fields of a grid frame
  at every rate `c ≥ 1` on the transferred second sheet (§5);
* `SoundGrids.exists_system`: keeping the pad and the nodes of the base and replacing the raw sheet
  by a sound one with these fields gives a grid system at rate `c` (§6);
* `SoundGrids.sound_grids`: hence a grid system at rate `c` and the original height with raw sheet
  `W'^*`, on which `wave(x)^*` is sound at every standard site.
-/

namespace SectionConjecture.LogBound.GridInputs.SoundGrids

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid PadCalculus GridRefinement
open Filter Topology
open Active Active.Stage

section Internal

variable [M : World]

/-- A sequence of engines, transferred to an internal index (as `GridInputs.Input.engine`). -/
abbrev engineOf (E : ℕ → Engine) (i : ★ ℕ) : ★ Engine :=
  ☆(E i)

/-- A sequence of depths, transferred to an internal index. -/
def depthOf (n : ℕ → ℕ) (i : ★ ℕ) : ★ ℕ :=
  ☆(n i)

/-- Ordinary sheets on the arenas of a sequence of engines, transferred to an internal index
(as `GridInputs.Input.sheetAt`). -/
def sheetOf (E : ℕ → Engine) (W : ∀ i, LocalScale (E i).arena) (i : ★ ℕ) :
    Sheet (engineArena ☆(E i)) :=
  ☆(W i)

variable [Arith M] [BandRules M]

/-- The fields of a grid frame (openai/math `Grid/Cells/Parameters.lean`) that concern only its
raw sheet `W`, at the height `k` and rate `c`: tiny normalized diagonal energies, dilation bound
`50`, the two limited `X` readings, and the speed bound `exp(c k)` for every finite stack of
cells. -/
def FrameFields (k : ★ ℝ) (a : ★ Arena) (c : ℕ) (W : Sheet a) : Prop :=
  (∀ p q : ℤ, Tiny (k * (cellAt W (p, q)).H (cellAt W (p + 1, q - 1)) / sLog k)) ∧
  (∀ i, (cellAt W i).GridParameters 50) ∧
  (∀ p q : ℤ, Limited ((cellAt W (p, q)).X (cellAt W (p + 1, q)))) ∧
  (∀ {i j : ℤ × ℤ}, i ≤ j → j.1 + j.2 ≤ 1 → Limited ((cellAt W j).X (cellAt W i))) ∧
  (∀ {I : Ix} [Finite I.E] (y : Files a rig I),
    (∀ v, ∃ j, cellAt W j = y v) → y.stack.Speed (sExp (c * k)))

end Internal

/-- `Proof-ProbeRate` §6 ("Small actions on the same nodes"): keep the pad calculus and the nodes
of a base of the pinned construction with its subgrid, and replace the raw sheet by a sheet `W`
whose cells are sound for the same nodes and which has the fields of a grid frame at rate `c`.
This gives a grid system at rate `c` with raw sheet `W`, on which the raw sheet of the base is
still sound. The node laws, the heights, the conjugation, the focus and the active lengths are
those of the base (`finale`); the marker is read on the sound cell of `W` at `(0, 0)`; the small
actions at rate `c` come from the speed of the ordered pair of cells of `W` on the Boolean stack,
as in `mute`. -/
theorem exists_system {c : ℕ} : ∀ᵂ M, ∀ [BandRules M] {e : ★ Engine} (b : Base e), b.Subgrid →
    ∀ {W : Sheet (engineArena e)}, (∀ j, b.Sound (cellAt W j) (b.node j)) →
      FrameFields (engineK e) (engineArena e) c W →
      ∃ m : GridSystem (engineK e) (engineArena e) c, m.W = W ∧
        ∀ j, m.Sound (cellAt b.W j) (m.node j) := by
  sorry

variable {u v : ℕ → ℕ} {c : ℕ} {E : ℕ → Engine} {L : Ultrafilter ℕ} {n : ℕ → ℕ}
  {x : ∀ i, Tuning.Path (E i)} {U : Ultrafilter (Stage u v c)}

/-- At every stage the transferred height of the engines is the height `u^*` of the stage. -/
theorem eventually_engineK (hu : ∀ i, (u i : ℝ) = (E i).k)
    (hU : Tendsto Stage.world U.toFilter World.good) :
    ∀ᶠ (s : Stage u v c) in U.toFilter, let : World := s.world
      engineK (engineOf E s.i) = value u s.i := by
  have law : ∀ᵂ M, ∀ i : ★ ℕ, engineK (engineOf E i) = value u i := by
    eventually M =>
    intro i
    unfold engineK engineOf value
    transfer +merge
    exact (hu _).symm
  filter_upwards [hU.eventually law] with s h
  exact h s.i

/-- `Proof-ProbeGrids` §2 and `Proof-ProbeRate` §5: the pinned construction at its own rate
(openai/math `Grid/Refine/Start.lean`, `Grid/Cells/Construction.lean` 25–36), launched on the
transferred certificate. At almost every stage the transferred height `k^*` is huge (it is the
height `u^*` of the stage), the transferred depth `n^*` is huge (`PreservesZero` applied to
`1 / (1 + n_i)`), and `x^*` is certified at `n^*`; `launch` gives a base with raw sheet
`wave(x)^*`, and `center`, `forks` and `build` its subgrid. -/
theorem eventually_base (hu : ∀ i, (u i : ℝ) = (E i).k) (hn : Tendsto n L atTop)
    (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i))
    (hU : Tendsto Stage.world U.toFilter World.good) (hl : indices hU = L)
    (hz : PreservesZero U L) :
    ∀ᶠ (s : Stage u v c) in U.toFilter, let : World := s.world
      ∃ b : Base (engineOf E s.i), b.W = sheetOf E (fun i => Tuning.wave (x i)) s.i ∧ b.Subgrid := by
  have hS : ∀ᶠ s in U.toFilter, let : World := s.world
      test {i | Tuning.Ellipse (E i) (n i) (x i)} s.i := by
    have h : {i | Tuning.Ellipse (E i) (n i) (x i)} ∈ indices hU := hl ▸ hx
    exact (mem hU).mp h
  have hcert : ∀ᵂ M, ∀ i : ★ ℕ, test {i | Tuning.Ellipse (E i) (n i) (x i)} i →
      Cert (engineOf E i) (depthOf n i) (sheetOf E (fun i => Tuning.wave (x i)) i) := by
    eventually M =>
    intro i h
    unfold test at h
    unfold Cert engineOf sheetOf depthOf
    transfer +merge [h]
    exact ⟨x i, h, rfl⟩
  have hf : Tendsto (fun i => ((1 : ℝ) + n i)⁻¹) L (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_natCast_atTop_atTop.comp hn))
  have hsamp : ∀ᵂ M, ∀ i : ★ ℕ, sample (fun i => ((1 : ℝ) + n i)⁻¹) i =
      (1 + ((depthOf n i : ★ ℕ) : ★ ℝ))⁻¹ := by
    eventually M =>
    intro i
    unfold sample depthOf
    transfer +merge
    rfl
  have hpos : ∀ᵂ M, ∀ i : ★ ℕ, (0 : ★ ℝ) < 1 + ((i : ★ ℕ) : ★ ℝ) := by
    eventually M =>
    intro i
    transfer
    positivity
  filter_upwards [hS, hU.eventually hcert, hz _ hf, hU.eventually hsamp, eventually_engineK hu hU,
    hU.eventually hpos,
    hU.eventually launch, hU.eventually center, hU.eventually forks, hU.eventually build]
    with s hs hc hsm hsa hk hp hla hce hfo hbu
  let : World := s.world
  have hn' : Huge ((depthOf n s.i : ★ ℕ) : ★ ℝ) := by
    have ht : Tiny (1 + ((depthOf n s.i : ★ ℕ) : ★ ℝ))⁻¹ := hsa s.i ▸ hsm
    have h1 := ht.inv (inv_pos.mpr (hp _))
    rw [inv_inv] at h1
    have h2 := h1.sub_limited (Limited.natCast 1)
    rwa [Nat.cast_one, add_sub_cancel_left] at h2
  have hk' : Huge (engineK (engineOf E s.i)) := hk ▸ s.scale
  obtain ⟨b, hb⟩ := hla (hc s.i hs) hk' hn'
  exact ⟨b, hb, ⟨hce b, hbu b (hfo b)⟩⟩

/-- `Proof-ProbeRate` §5, first part: let `W, W'` be sheets on the arenas of the engines, the cells
of `W` localized and Maxwell at almost every index, and both directional defects between the cells
of `W` and `W'` at every fixed site, divided by `log k_i`, tending to zero. At almost every stage,
for every pad calculus at the transferred height on the transferred arena and all nodes `N`, if
the transferred cells of `W'` are sound for `N` at every standard site, so are those of `W`. On
paper: with `E_i(j)` the sum of the two defects at `j` over `log k_i`, the one sequence
`F_i = sup_j min(1, E_i(j)) / (1 + |p| + |q|)` tends to zero; `PreservesZero` makes `F^*`
infinitesimal, and transfer of `min(1, E_i(j)) ≤ (1 + |p| + |q|) F_i` makes `E^*(j)` infinitesimal
at every standard site on the same stage event. A cell of `W^*` is viable, so it is sound for some
object (`sound_for`); both gaps between that object and the node vanish (`Sound.gap`), so they
are equal. -/
theorem eventually_sound (hu : ∀ i, (u i : ℝ) = (E i).k) {W W' : ∀ i, LocalScale (E i).arena}
    (hv : ∀ᶠ i in (L : Filter ℕ), ∀ j, (W i j).Localized ∧ (W i j).Maxwell)
    (hs : ∀ j : ℤ × ℤ,
      Tendsto (fun i => ((W i j).D (W' i j)).toReal / Real.log (E i).k) L (𝓝 0) ∧
      Tendsto (fun i => ((W' i j).D (W i j)).toReal / Real.log (E i).k) L (𝓝 0))
    (hU : Tendsto Stage.world U.toFilter World.good) (hl : indices hU = L)
    (hz : PreservesZero U L) :
    ∀ᶠ (s : Stage u v c) in U.toFilter, let : World := s.world
      ∀ (P : PadCalculus (engineK (engineOf E s.i)) (engineArena (engineOf E s.i)) rig)
        (N : ℤ × ℤ → P.Orb Unit),
        (∀ j, P.Sound (cellAt (sheetOf E W' s.i) j) (N j)) →
          ∀ j, P.Sound (cellAt (sheetOf E W s.i) j) (N j) := by
  sorry

/-- `Proof-ProbeRate` §5, second part: at almost every stage the transferred bounds of §4 give the
fields of a grid frame at rate `c ≥ 1` on the transferred sheet. The transferred depth is huge, so
at every standard site the normalized diagonal energy is at most
`2^d (1 / (n + 1) + K / log k)`, which is infinitesimal; the raw energies are then at most one,
which gives the rightward `X` bound; the other `X` and the dilation bounds transfer directly; and
for a finite stack, with `d` the largest depth of its standard sites, `m² 16^d exp(k / 2) ≤ exp(k)
≤ exp(c k)` since `m` and `d` are standard. -/
theorem eventually_frameFields (hu : ∀ i, (u i : ℝ) = (E i).k) (hc : 1 ≤ c)
    (hn : Tendsto n L atTop) {W : ∀ i, LocalScale (E i).arena} {K : ℝ} (hb : Bounds E L n W K)
    (hU : Tendsto Stage.world U.toFilter World.good) (hl : indices hU = L)
    (hz : PreservesZero U L) :
    ∀ᶠ (s : Stage u v c) in U.toFilter, let : World := s.world
      FrameFields (engineK (engineOf E s.i)) (engineArena (engineOf E s.i)) c (sheetOf E W s.i) := by
  sorry

/-- `Proof-ProbeRate`, for the Hodge grids of §23.8, `trsync.tex` 112–116, at every rate: let `x_i`
be certified paths at depths tending to infinity, the heights of the engines the active sizes
`u_i`, and `W'_i` a second ordinary sheet with the bounds of §4 representing the same limiting
objects as `wave(x_i)` at every fixed site. For every rate `c ≥ 1` and every stage ultrafilter with
good worlds, index filter `L` and `PreservesZero`, at almost every stage there is a grid system at
the height `u^*` and rate `c` with raw sheet `W'^*` on which `wave(x)^*` is sound at every
standard site. -/
theorem sound_grids (hu : ∀ i, (u i : ℝ) = (E i).k) (hn : Tendsto n L atTop)
    (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i))
    {W' : ∀ i, LocalScale (E i).arena} {K : ℝ} (hb : Bounds E L n W' K)
    (hs : ∀ j : ℤ × ℤ,
      Tendsto (fun i => ((Tuning.wave (x i) j).D (W' i j)).toReal / Real.log (E i).k) L (𝓝 0) ∧
      Tendsto (fun i => ((W' i j).D (Tuning.wave (x i) j)).toReal / Real.log (E i).k) L (𝓝 0))
    (hc : 1 ≤ c) (hU : Tendsto Stage.world U.toFilter World.good) (hl : indices hU = L)
    (hz : PreservesZero U L) :
    ∀ᶠ (s : Stage u v c) in U.toFilter, let : World := s.world
      ∃ m : GridSystem (value u s.i) (engineArena (engineOf E s.i)) c, m.W = sheetOf E W' s.i ∧
        ∀ j, m.Sound (I := Unit) (cellAt (sheetOf E (fun i => Tuning.wave (x i)) s.i) j)
          (m.node j) := by
  have hs' (j : ℤ × ℤ) := (hs j).symm
  filter_upwards [eventually_base hu hn hx hU hl hz,
    eventually_sound hu hb.good hs' hU hl hz,
    eventually_frameFields hu hc hn hb hU hl hz, eventually_engineK hu hU,
    hU.eventually (exists_system (c := c))] with s hb' hs'' hf hk hsys
  let : World := s.world
  obtain ⟨b, hbW, g⟩ := hb'
  obtain ⟨m, hmW, hm⟩ := hsys b g (fun j => hs'' b.toPadCalculus b.node
    (fun j => hbW ▸ b.sound j) j) hf
  have hm' : ∀ j, m.Sound (I := Unit)
      (cellAt (sheetOf E (fun i => Tuning.wave (x i)) s.i) j) (m.node j) := hbW ▸ hm
  have hk' : engineK (engineOf E s.i) = value u s.i := hk
  clear hsys hf hs'' hm hbW g b hk
  revert m
  generalize engineK (engineOf E s.i) = K at hk' ⊢
  subst hk'
  intro m hmW hm
  exact ⟨m, hmW, hm⟩

end

end SectionConjecture.LogBound.GridInputs.SoundGrids
