import SectionConjecture.LogBound.JointPlan.Centres.SoundGrids.Clamp
import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Construction
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Start
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Middle
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Bound
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Proof
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Error
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
# Thermal grids at every rate, at the stages

`Proof-ProbeRate` §§5–6 (blueprint, #2349), for the Hodge grids of §23.8, `trsync.tex` 112–116.
Let `x_i` be certified paths at depths `n_i → ∞` and `W'_i` a second ordinary sheet with the
bounds of `Proof-ProbeRate` §4 (`SoundGrids.BoundsAt`) which represents the same limiting objects as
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
open Nonstandard Grid PadCalculus GridRefinement Tuning
open Filter Topology
open Active Active.Stage
open scoped SweepEstimates.Kinetic

attribute [local instance] SweepEstimates.Kinetic.holds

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
  eventually M =>
  intro _ e b g W hW hf
  obtain ⟨step, dials, right, low, speed⟩ := hf
  have hush {z : ★ ℂ} (ne : z ≠ 0) (small : cnorm z ≤ sExp (-((c + 2 : ★ ℝ) * engineK e)))
      (i j : ℤ × ℤ) : scale z (b.node i) ≤ b.node j := by
    have : Side M := ‡Side.event
    have cheap : Limited (cnorm z) :=
      Limited.one.of_le (by transfer; exact norm_nonneg _) (small.trans (by
        rw [← RealAPI.exp_zero, RealAPI.exp_le_exp, neg_nonpos]
        exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) b.huge_k.nonneg))
    have hb : (couple (cell W j.1 j.2) (cell W i.1 i.2)).Speed (sExp (c * engineK e)) := by
      have finite : Finite two.E := IndexWorld.finite _ 2 (by transfer; simp [Groups.FI.of])
      obtain ⟨z', k, g'⟩ :
          ∃ z' : Files (engineArena e) rig two,
            couple (cell W j.1 j.2) (cell W i.1 i.2) = z'.stack ∧
            ∀ v, cell W j.1 j.2 = z' v ∨ cell W i.1 i.2 = z' v := by
        transfer
        exact ⟨pick _ _, rfl, Bool.rec (Or.inl rfl) (Or.inr rfl)⟩
      rw [k]
      exact speed _ fun v => (g' v).elim (fun h => ⟨j, h⟩) (fun h => ⟨i, h⟩)
    have near : (picture (cell W j.1 j.2) (cell W i.1 i.2) z).Near (r e)
        (couple (cell W j.1 j.2) (cell W i.1 i.2)) := by
      refine Limited.div_huge ?_ b.huge.sqrt
      refine Limited.one.of_abs_le ?_
      transfer [small, hb]
      rw [← abs_eq_max_neg, abs_of_nonneg dist_nonneg]
      refine ((Vec.MoreSpeed.atA.pair_shear hb).2 _).trans ((mul_le_mul_of_nonneg_left small
        (Real.exp_pos _).le).trans ?_)
      rw [← Real.exp_add, Real.exp_le_one_iff]
      push_cast
      linarith [e.fuel.k_one]
    obtain ⟨P, x, y⟩ : ∃ P, i ∈ Set.Icc (south P) (north P) ∧ j ∈ Set.Icc (south P) (north P) := by
      refine ⟨i.1.natAbs + i.2.natAbs + j.1.natAbs + j.2.natAbs, ?_⟩
      simp only [Set.mem_Icc, south, north, Prod.le_def]; omega
    have le := x.1.trans x.2
    obtain ⟨K, bd, w⟩ := Band.exists_holds b.huge ((Limited.ofNat 24).mul (Limited.natCast P))
    have r := ((g.focus P le_rfl le).padSections Bool w).resolved
      ((g.focus P le le_rfl).padSections Bool w)
      (tutti_mono Bool (g.mono le))
    have boxes {z} (l : Limited (cnorm z)) :=
      canvas_box l ⟨g.mono y.1, g.mono y.2⟩ ⟨g.mono x.1, g.mono x.2⟩
    obtain ⟨p, q⟩ := ‡rep (hW j) (hW i)
    have eq := r.eq_of_near bd (boxes cheap)
      ((canvas_zero ..) ▸ boxes (z := 0) (by simp)) (q z) p near
    exact (play_stack_le (stroke_ne z) _ _).mp eq.le false true ne
  let F : GridFrame (engineK e) (engineArena e) c := {
    toPadCalculus := b.toPadCalculus
    W := W
    node := b.node
    sound := hW
    stepH := step
    dials := dials
    rightX := right
    lowX := low
    speed := speed }
  refine ⟨{
    toGridFrame := F
    marker := ?_
    node_inf := fun i j => (g.exact_cell i j).1.symm
    node_sup := fun i j => (g.exact_cell i j).2.symm
    ht_node := g.weight
    conj_node := g.turn_node
    focused_node := g.focus
    exp_small := hush
    eta_lo := g.eta_lo
    eta_x := g.eta_x
    eta_y := g.eta_y }, rfl, b.sound⟩
  exact ‡marker b _ (g.z_eq ▸ hW (0, 0))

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

/-- `Proof-ProbeGrids` §2: depths tending to infinity are huge at almost every stage
(`PreservesZero` applied to `1 / (1 + n_i)`). -/
theorem eventually_huge_depth (hn : Tendsto n L atTop)
    (hU : Tendsto Stage.world U.toFilter World.good) (hz : PreservesZero U L) :
    ∀ᶠ (s : Stage u v c) in U.toFilter, let : World := s.world
      Huge (depthOf n s.i : ★ ℝ) := by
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
  filter_upwards [hz _ hf, hU.eventually hsamp, hU.eventually hpos] with s hsm hsa hp
  let : World := s.world
  have ht : Tiny (1 + ((depthOf n s.i : ★ ℕ) : ★ ℝ))⁻¹ := hsa s.i ▸ hsm
  have h1 := ht.inv (inv_pos.mpr (hp _))
  rw [inv_inv] at h1
  have h2 := h1.sub_limited (Limited.natCast 1)
  rwa [Nat.cast_one, add_sub_cancel_left] at h2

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
  filter_upwards [hS, hU.eventually hcert, eventually_huge_depth hn hU hz, eventually_engineK hu hU,
    hU.eventually launch, hU.eventually center, hU.eventually forks, hU.eventually build]
    with s hs hc hn' hk hla hce hfo hbu
  let : World := s.world
  have hk' : Huge (engineK (engineOf E s.i)) := hk ▸ s.scale
  obtain ⟨b, hb⟩ := hla (hc s.i hs) hk' hn'
  exact ⟨b, hb, ⟨hce b, hbu b (hfo b)⟩⟩

/-- `Proof-ProbeRate` §5: sequences of errors in `[0, 1]` indexed by the sites, each tending to zero,
have a weighted supremum `sup_j g_i(j) / (1 + |p| + |q|)` tending to zero. -/
theorem tendsto_weighted_iSup {g : ℕ → ℤ × ℤ → ℝ} (h0 : ∀ i j, 0 ≤ g i j) (h1 : ∀ i j, g i j ≤ 1)
    (hg : ∀ j, Tendsto (fun i => g i j) L (𝓝 0)) :
    Tendsto (fun i => ⨆ j : ℤ × ℤ, g i j / (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|)) L (𝓝 0) := by
  have hw (j : ℤ × ℤ) : 1 ≤ 1 + |(j.1 : ℝ)| + |(j.2 : ℝ)| := by
    have := abs_nonneg (j.1 : ℝ); have := abs_nonneg (j.2 : ℝ); linarith
  have hle (i : ℕ) (j : ℤ × ℤ) : g i j / (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le (hw j))).mpr ((h1 i j).trans (hw j))
  have hbdd (i : ℕ) : BddAbove (Set.range fun j : ℤ × ℤ =>
      g i j / (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|)) := ⟨1, by rintro _ ⟨j, rfl⟩; exact hle i j⟩
  have hnn (i : ℕ) : 0 ≤ ⨆ j : ℤ × ℤ, g i j / (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) :=
    (div_nonneg (h0 i 0) (zero_le_one.trans (hw 0))).trans (le_ciSup (hbdd i) 0)
  rw [tendsto_order]
  refine ⟨fun a ha => .of_forall fun i => ha.trans_le (hnn i), fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  let S : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ), -(M : ℤ)) (M, M)
  have hS : ∀ᶠ i in L, ∀ j ∈ S, g i j < ε / 2 :=
    (Filter.eventually_all_finset S).2 fun j _ => (hg j).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hS] with i hi
  refine (ciSup_le fun j => ?_).trans_lt (half_lt_self hε)
  by_cases hj : j ∈ S
  · exact (div_le_self (h0 i j) (hw j)).trans (hi j hj).le
  · have hbig : (M : ℝ) < |(j.1 : ℝ)| + |(j.2 : ℝ)| := by
      simp only [S, Finset.mem_Icc, Prod.le_def, not_and_or, not_le] at hj
      have a1 := abs_nonneg (j.1 : ℝ)
      have a2 := abs_nonneg (j.2 : ℝ)
      rcases hj with (h | h) | (h | h)
      · have : (M : ℝ) < |(j.1 : ℝ)| := by
          rw [abs_of_neg (by exact_mod_cast (show j.1 < 0 by omega))]
          have : (j.1 : ℝ) < -(M : ℝ) := by exact_mod_cast h
          linarith
        linarith
      · have : (M : ℝ) < |(j.2 : ℝ)| := by
          rw [abs_of_neg (by exact_mod_cast (show j.2 < 0 by omega))]
          have : (j.2 : ℝ) < -(M : ℝ) := by exact_mod_cast h
          linarith
        linarith
      · have : (M : ℝ) < |(j.1 : ℝ)| := by
          rw [abs_of_pos (by exact_mod_cast (show 0 < j.1 by omega))]
          exact_mod_cast h
        linarith
      · have : (M : ℝ) < |(j.2 : ℝ)| := by
          rw [abs_of_pos (by exact_mod_cast (show 0 < j.2 by omega))]
          exact_mod_cast h
        linarith
    have hpos : 0 < 1 + |(j.1 : ℝ)| + |(j.2 : ℝ)| := zero_lt_one.trans_le (hw j)
    rw [div_le_iff₀ hpos]
    have h2 : 2 / ε < 1 + |(j.1 : ℝ)| + |(j.2 : ℝ)| := by linarith
    rw [div_lt_iff₀ hε] at h2
    nlinarith [h1 i j]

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
theorem eventually_sound {W W' : ∀ i, LocalScale (E i).arena}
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
  let e : ℕ → ℤ → ℤ → ℝ := fun i p q =>
    (((W i (p, q)).D (W' i (p, q))).toReal + ((W' i (p, q)).D (W i (p, q))).toReal) /
      Real.log (E i).k
  let G : ℕ → ℤ → ℤ → ℝ := fun i p q => min 1 (e i p q)
  let F : ℕ → ℝ := fun i => ⨆ j : ℤ × ℤ, G i j.1 j.2 / (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|)
  have he0 (i : ℕ) (p q : ℤ) : 0 ≤ e i p q :=
    div_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Real.log_nonneg (E i).fuel.k_one)
  have hF : Tendsto F L (𝓝 0) := by
    refine tendsto_weighted_iSup (g := fun i j => G i j.1 j.2)
      (fun i j => le_min zero_le_one (he0 ..)) (fun i j => min_le_left _ _) fun j => ?_
    have h := (hs j).1.add (hs j).2
    rw [add_zero] at h
    have h' : Tendsto (fun i => e i j.1 j.2) L (𝓝 0) := by
      refine h.congr fun i => ?_
      simp only [e, add_div]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h'
  have hGF (i : ℕ) (p q : ℤ) : G i p q ≤ (1 + |(p : ℝ)| + |(q : ℝ)|) * F i := by
    have hw (p q : ℤ) : 1 ≤ 1 + |(p : ℝ)| + |(q : ℝ)| := by
      have := abs_nonneg (p : ℝ); have := abs_nonneg (q : ℝ); linarith
    have hb : BddAbove (Set.range fun j : ℤ × ℤ =>
        G i j.1 j.2 / (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact div_le_one_of_le₀ ((min_le_left _ _).trans (hw j.1 j.2))
        (zero_le_one.trans (hw j.1 j.2))
    have h := le_ciSup hb (p, q)
    rw [div_le_iff₀ (zero_lt_one.trans_le (hw p q))] at h
    linarith
  have hS : ∀ᶠ s in U.toFilter, let : World := s.world
      test {i | ∀ j, (W i j).Localized ∧ (W i j).Maxwell} s.i := by
    have h : {i | ∀ j, (W i j).Localized ∧ (W i j).Maxwell} ∈ indices hU := hl ▸ hv
    exact (mem hU).mp h
  have law : ∀ᵂ M, ∀ i : ★ ℕ, test {i | ∀ j, (W i j).Localized ∧ (W i j).Maxwell} i →
      Tiny (sample F i) → ∀ p q : ℤ,
        (cell (sheetOf E W i) p q).Viable ∧
        Tiny ((cell (sheetOf E W i) p q).D (cell (sheetOf E W' i) p q) /
          sLog (engineK (engineOf E i))) ∧
        Tiny ((cell (sheetOf E W' i) p q).D (cell (sheetOf E W i) p q) /
          sLog (engineK (engineOf E i))) := by
    eventually M =>
    intro i hv hF p q
    unfold test at hv
    have hvi (p q : ★ ℤ) : (cell (sheetOf E W i) p q).Viable := by
      unfold sheetOf at *
      transfer [hv]
      exact hv _
    have hGF' (p q : ★ ℤ) : ☆(G i p q) ≤ (1 + |(p : ★ ℝ)| + |(q : ★ ℝ)|) * sample F i := by
      unfold sample
      transfer
      exact hGF ..
    have hGe (p q : ★ ℤ) : ☆(G i p q) = min 1 (((cell (sheetOf E W i) p q).D
        (cell (sheetOf E W' i) p q) + (cell (sheetOf E W' i) p q).D (cell (sheetOf E W i) p q)) /
          sLog (engineK (engineOf E i))) := by
      unfold sheetOf engineOf
      transfer +merge
      rfl
    have hD0 (p q : ★ ℤ) : 0 ≤ (cell (sheetOf E W i) p q).D (cell (sheetOf E W' i) p q) ∧
        0 ≤ (cell (sheetOf E W' i) p q).D (cell (sheetOf E W i) p q) := by
      unfold sheetOf
      transfer
      exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩
    have hlog : 0 ≤ sLog (engineK (engineOf E i)) := by
      unfold engineOf
      transfer
      exact Real.log_nonneg (E i).fuel.k_one
    have hcp : (((p : ★ ℤ) : ★ ℝ)) = (p : ★ ℝ) := by
      transfer
      simp
    have hcq : (((q : ★ ℤ) : ★ ℝ)) = (q : ★ ℝ) := by
      transfer
      simp
    have hw : Limited ((1 : ★ ℝ) + |((p : ★ ℤ) : ★ ℝ)| + |((q : ★ ℤ) : ★ ℝ)|) := by
      rw [hcp, hcq]
      exact (Limited.one.add (Limited.intCast p).abs).add (Limited.intCast q).abs
    obtain ⟨d1, d2⟩ := hD0 p q
    have hX0 := div_nonneg (add_nonneg d1 d2) hlog
    have hmin := (hw.mul_tiny hF).of_le (le_min zero_le_one hX0) ((hGe p q).symm.trans_le
      (hGF' p q))
    have hX := hmin
    rw [min_eq_right] at hX
    · refine ⟨hvi p q, hX.of_le (div_nonneg d1 hlog) ?_, hX.of_le (div_nonneg d2 hlog) ?_⟩
      · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right d2) hlog
      · exact div_le_div_of_nonneg_right (le_add_of_nonneg_left d1) hlog
    · by_contra h
      rw [min_eq_left (le_of_not_ge h)] at hmin
      exact not_tiny_one hmin
  have hw : ∀ᵂ M, rig.width = 1 / 2 := rig_w
  filter_upwards [hS, hz _ hF, hU.eventually law, hU.eventually hw] with s hs hf hl hw
  intro _ P N hN j
  obtain ⟨hvj, t1, t2⟩ := hl s.i hs hf j.1 j.2
  obtain ⟨X, hX⟩ := P.sound_for Unit hvj
  have key {a b : Roll (engineArena (engineOf E s.i)) rig .unit}
      (h : Tiny (a.D b / sLog (engineK (engineOf E s.i)))) :
      zoom (rig.unit (sLog (engineK (engineOf E s.i)))) (a.D b) = 0 := by
    rw [zoom_zero_iff]
    unfold Temp.unit
    rw [hw, div_mul_eq_div_div_swap, div_div_eq_mul_div, div_one]
    exact h.mul_limited (Limited.ofNat 2)
  have g1 := (hX.gap (hN j)).trans (key t1)
  have g2 := ((hN j).gap hX).trans (key t2)
  have e : X = N j := le_antisymm (gap_zero.mp g1) (gap_zero.mp g2)
  exact e ▸ hX

/-- `Proof-ProbeRate` §5, transfer of the bounds of §4: at an internal index where the transferred
bounds hold, with huge height and huge depth, the transferred sheet has the fields of a grid frame
at every rate `c ≥ 1`. -/
theorem frameFields_of_boundsAt (E : ℕ → Engine) (n : ℕ → ℕ) (W : ∀ i, LocalScale (E i).arena)
    (K : ℝ) {c : ℕ} (hc : 1 ≤ c) :
    ∀ᵂ M, ∀ [BandRules M] (i : ★ ℕ), test {i | BoundsAt (E i) (n i) (W i) K} i →
      Huge (engineK (engineOf E i)) → Huge (depthOf n i : ★ ℝ) →
      FrameFields (engineK (engineOf E i)) (engineArena (engineOf E i)) c (sheetOf E W i) := by
  obtain ⟨N, hN⟩ := exists_nat_ge K
  eventually M =>
  intro _ i hS hk hn
  unfold test at hS
  have step (p q : ℤ) : Tiny (engineK (engineOf E i) * GridRefinement.fee (sheetOf E W i) p q /
      sLog (engineK (engineOf E i))) := by
    let d := Tuning.depth p q
    have s : span p q = d := ‡span_eq p q
    have high : |(p : ★ ℝ)| + d < (depthOf n i : ★ ℝ) :=
      (((Limited.intCast p).abs).add (Limited.natCast d)).lt hn
    have hp := hk.log.pos
    have hNc : ((N : ℕ) : ★ ℝ) = ☆(N : ℝ) := ‡(cast_nat N)
    have t : Tiny ((2 : ★ ℝ) ^ d / ((depthOf n i : ★ ℝ) + 1) +
        (2 : ★ ℝ) ^ d * ☆(N : ℝ) / sLog (engineK (engineOf E i))) := by
      rw [← hNc]
      exact (((Limited.ofNat 2).pow d).div_huge (hn.add_limited Limited.one)).add
        ((((Limited.ofNat 2).pow d).mul (Limited.natCast N)).div_huge hk.log)
    refine t.of_abs_le ?_
    unfold sheetOf engineOf depthOf at *
    transfer [hS, s, high, hp]
    have hk1 := zero_le_one.trans (E i).fuel.k_one
    rename_i p' q' d'
    simp only [Int.cast_id, Nat.cast_id, Nat.cast_ofNat] at *
    have cond : p'.natAbs + Tuning.depth p' q' ≤ n i := by
      have h' : ((p'.natAbs + Tuning.depth p' q' : ℕ) : ℝ) < n i := by
        push_cast
        rw [s, Nat.cast_natAbs, Int.cast_abs, abs_eq_max_neg]
        exact high
      exact_mod_cast h'.le
    have hd := hS.diagonal p' q' cond
    rw [s] at hd
    unfold Tuning.rho at hd
    rw [← abs_eq_max_neg, abs_of_nonneg (div_nonneg (mul_nonneg hk1 (hS.nonneg _ _)) hp.le),
      div_le_iff₀ hp]
    have h2 : (2 : ℝ) ^ d' * (Real.log (E i).k / (n i + 1) + K) ≤
        2 ^ d' * (Real.log (E i).k / (n i + 1) + N) := by gcongr
    refine hd.trans (h2.trans_eq ?_)
    field_simp
  have small (p q : ℤ) : GridRefinement.fee (sheetOf E W i) p q ≤ 1 := by
    have h := step p q
    exact (mul_le_mul_iff_right₀ hk.pos).mp (by
      rw [mul_one]
      exact ((div_le_one hk.log.pos).mp (le_of_abs_le h.abs_lt_one.le)).trans
        (RealAPI.log_le_self hk.pos))
  have x0 (p q u v : ★ ℤ) : 0 ≤ (cell (sheetOf E W i) p q).X (cell (sheetOf E W i) u v) := by
    unfold sheetOf at *
    transfer [hS]
    exact hS.X0 _ _
  have sgn (p q : ℤ) : (cell (sheetOf E W i) p q).X (cell (sheetOf E W i) (p + 1 : ℤ) q) ≤
      threshold := by
    have h := small p q
    have h' := small p (q + 1)
    have h'' := small (p - 1) (q + 1)
    push_cast at *
    unfold sheetOf threshold at *
    transfer [hS, h, h', h'']
    simp only [sub_add_cancel, add_sub_cancel_right] at h' h''
    simpa using hS.signs _ _ h' h h''
  have low (p q u v : ℤ) (a : p ≤ u) (b : q ≤ v) (k : u + v ≤ 1) :
      Limited ((cell (sheetOf E W i) u v).X (cell (sheetOf E W i) p q)) := by
    let d := ((u + v) - (p + q)).toNat
    have l : (d : ★ ℤ) = u + v - ((p : ★ ℤ) + q) := by
      exact_mod_cast (show (d : ℤ) = u + v - (p + q) by dsimp [d]; omega)
    have a' : (p : ★ ℤ) ≤ u := by exact_mod_cast a
    have b' : (q : ★ ℤ) ≤ v := by exact_mod_cast b
    have k' : (u : ★ ℤ) + v ≤ 1 := by exact_mod_cast k
    refine ((Limited.ofNat 2).mul ((((Limited.ofNat 2).pow d).mul
      (Limited.ofNat 100)).pow 2)).of_le (x0 ..) ?_
    unfold sheetOf at *
    transfer [hS, l, a', b', k']
    have r := hS.Xlow k' a' b'
    rw [← l] at r
    simpa using r
  refine ⟨fun p q => ?_, fun j => ?_, fun p q => ?_, fun le wt => low _ _ _ _ le.1 le.2 wt, ?_⟩
  · dsimp only [cellAt]
    push_cast
    exact step p q
  · unfold cellAt sheetOf
    transfer [hS]
    rename_i p' q'
    have d := Vec.Speed.atA.local_dial (hS.good (p', q')).2 (hS.good (p', q')).1
    rwa [rig_width, show (100 : ℝ) * (1 / 2) = 50 by norm_num] at d
  · have t : Limited (threshold : ★ ℝ) :=
      (Limited.ofNat _).mul (Limited.one.add ((Limited.ofNat _).pow _))
    exact t.of_le (x0 ..) (sgn p q)
  · intro I _ y h
    choose j hj using h
    let d := Finset.univ.sup (fun v => Tuning.depth (j v).1 (j v).2)
    have cover (v : I.E) : ∃ p q, span p q ≤ d ∧ cell (sheetOf E W i) p q = y v := by
      have g := ‡span_eq (j v).1 (j v).2
      exact ⟨_, _, g.le.trans (Nat.cast_le.mpr (Finset.le_sup
        (f := fun v => Tuning.depth (j v).1 (j v).2) (Finset.mem_univ v))), hj v⟩
    have big : (I.card : ★ ℝ) ^ 2 * 16 ^ d < sExp (engineK (engineOf E i) / 2) :=
      (((standard_iff_limited.mp I.standard).pow 2).mul ((Limited.ofNat 16).pow d)).lt
        (hk.div_limited (Limited.ofNat 2) two_pos).exp
    have hcc : ((c : ℕ) : ★ ℝ) = ☆(c : ℝ) := ‡(cast_nat c)
    rw [hcc]
    unfold sheetOf engineOf at *
    transfer [hS, cover, big]
    choose p q dep eq using cover
    rw [← funext eq]
    refine Vec.OrbitBound_mono (hS.orbit _ (fun v => (p v, q v)) _ dep) ?_
    have hk1 : (1 : ℝ) ≤ (E i).k := (E i).fuel.k_one
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at big ⊢
    calc _ ≤ Real.exp ((E i).k / 2) * Real.exp ((E i).k / 2) :=
          mul_le_mul_of_nonneg_right big.le (Real.exp_pos _).le
      _ = Real.exp (E i).k := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (c * (E i).k) := Real.exp_le_exp.mpr (by nlinarith)

/-- `Proof-ProbeRate` §5, second part: at almost every stage the transferred bounds of §4 give the
fields of a grid frame at rate `c ≥ 1` on the transferred sheet. The transferred depth is huge, so
at every standard site the normalized diagonal energy is at most
`2^d (1 / (n + 1) + K / log k)`, which is infinitesimal; the raw energies are then at most one,
which gives the rightward `X` bound; the other `X` and the dilation bounds transfer directly; and
for a finite stack, with `d` the largest depth of its standard sites, `m² 16^d exp(k / 2) ≤ exp(k)
≤ exp(c k)` since `m` and `d` are standard. -/
theorem eventually_frameFields (hu : ∀ i, (u i : ℝ) = (E i).k) (hc : 1 ≤ c)
    (hn : Tendsto n L atTop) {W : ∀ i, LocalScale (E i).arena} {K : ℝ}
    (hb : ∀ᶠ i in (L : Filter ℕ), BoundsAt (E i) (n i) (W i) K)
    (hU : Tendsto Stage.world U.toFilter World.good) (hl : indices hU = L)
    (hz : PreservesZero U L) :
    ∀ᶠ (s : Stage u v c) in U.toFilter, let : World := s.world
      FrameFields (engineK (engineOf E s.i)) (engineArena (engineOf E s.i)) c (sheetOf E W s.i) := by
  have hS : ∀ᶠ s in U.toFilter, let : World := s.world
      test {i | BoundsAt (E i) (n i) (W i) K} s.i := by
    have h : {i | BoundsAt (E i) (n i) (W i) K} ∈ indices hU := hl ▸ hb
    exact (mem hU).mp h
  filter_upwards [hS, eventually_huge_depth hn hU hz, eventually_engineK hu hU,
    hU.eventually (frameFields_of_boundsAt E n W K hc)] with s hs hn' hk hf
  let : World := s.world
  exact hf s.i hs (hk ▸ s.scale) hn'

/-- `Proof-ProbeRate`, for the Hodge grids of §23.8, `trsync.tex` 112–116, at every rate: let `x_i`
be certified paths at depths tending to infinity, the heights of the engines the active sizes
`u_i`, and `W'_i` a second ordinary sheet with the bounds of §4 representing the same limiting
objects as `wave(x_i)` at every fixed site. For every rate `c ≥ 1` and every stage ultrafilter with
good worlds, index filter `L` and `PreservesZero`, at almost every stage there is a grid system at
the height `u^*` and rate `c` with raw sheet `W'^*` on which `wave(x)^*` is sound at every
standard site. -/
theorem sound_grids (hu : ∀ i, (u i : ℝ) = (E i).k) (hn : Tendsto n L atTop)
    (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i))
    {W' : ∀ i, LocalScale (E i).arena} {K : ℝ}
    (hb : ∀ᶠ i in (L : Filter ℕ), BoundsAt (E i) (n i) (W' i) K)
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
    eventually_sound (hb.mono fun _ h => h.good) hs' hU hl hz,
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
