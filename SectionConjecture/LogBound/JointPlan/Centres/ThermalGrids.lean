import SectionConjecture.LogBound.Active.Vanishing
import SectionConjecture.LogBound.GridInputs.Assembly
import SectionConjecture.LogBound.JointPlan.Centres.SoundGrids.Stage

/-!
# Thermal grids at every rate

`Proof-ProbeRate` and `Proof-ProbeGrids` §§1–2 (blueprint, #2349), for the Hodge grids of the
geometric choices of §23.8, `trsync.tex` 112–131. The physical engines of a thermal input, their
arenas and sheets at an internal index, and the raw states of a supplied marked layer as one sheet
at each index.

* `GridInputs.Input.engine`, `GridInputs.Input.arenaAt`, `GridInputs.Input.sheetAt`,
  `GridInputs.Layer.sheet`: the engines, their arenas and sheets;
* `GridInputs.Input.exists_certified`: certified paths at depths tending to infinity;
* `GridInputs.Input.exists_sound_grids`: at every rate `c ≥ 1` and the original height, a grid
  system with a second ordinary raw sheet, on which the certified sheet is sound at every standard
  site.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid
open Filter Topology
open Active Active.Stage

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule}

/-- `Proof-ProbeGrids` §1: the physical engine of a thermal input at an index, with the policy, the
matched temperature and the template laws of the sequence. Its arena is that of the batch and its
height `k_i` that of the log scale. -/
def Input.engine (Q : Input sch) (i : ℕ) : Engine where
  fuel := Q.Z.fuel i
  policy := Q.Z.policy i
  flagTemplateLaws := Q.Z.flagTemplateLaws i
  matchedTemperature := Q.Z.matchedTemperature i

/-- `Proof-ProbeGrids` §1: the raw states `G_i (p, q)` of a supplied marked layer, as one sheet on
the arena of the engine at each index. -/
def Layer.sheet {Q : Input sch} {N : ℕ} {vr : Grid.Rates} (G : Layer Q N vr) (i : ℕ) :
    LocalScale (Q.engine i).arena :=
  fun j => G.W.raw j i

section Internal

variable [M : World]

/-- The arena of the transferred engine at an internal index. -/
abbrev Input.arenaAt (Q : Input sch) (i : ★ ℕ) : ★ Arena :=
  engineArena ☆(Q.engine i)

/-- Ordinary sheets on the arenas of the engines, transferred to an internal index. -/
def Input.sheetAt (Q : Input sch) (W : ∀ i, LocalScale (Q.engine i).arena) (i : ★ ℕ) :
    Sheet (engineArena ☆(Q.engine i)) :=
  ☆(W i)

end Internal

variable {u v : ℕ → ℕ}

/-- `Proof-ProbeGrids` §2, for the Hodge grids of §23.8, `trsync.tex` 112–116: there are depths
`n_i` tending to infinity along the ultrafilter of the thermal input, and paths `x_i` certified at
these depths (`Tuning.Ellipse`) at almost every index. For a fixed depth `n` the ellipse
construction (`Tuning.elliptic`) needs `load P n * (n + 1) ≤ (log k_i) ^ (2 / 5)`, which holds
eventually since the height `k_i` tends to infinity; `n_i` is the longest initial segment of depths
at most `i` on which it holds. -/
theorem Input.exists_certified (Q : Input sch) :
    ∃ (n : ℕ → ℕ) (x : ∀ i, Tuning.Path (Q.engine i)), Tendsto n Q.Z.U atTop ∧
      ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i) := by
  classical
  obtain ⟨P, hP⟩ := Tuning.elliptic
  set e := Q.engine
  let ok (i m : ℕ) : Prop := (P : ℝ) ≤ (e i).k ∧ 1 ≤ Tuning.rho (e i) ∧
    Tuning.load P m * Tuning.localShift (e i) ≤ Tuning.rho (e i) / (m + 1)
  have hr : Tendsto (fun i => Tuning.rho (e i)) Q.Z.U atTop := Real.tendsto_log_atTop.comp Q.Z.grows
  have hok (m : ℕ) : ∀ᶠ i in (Q.Z.U : Filter ℕ), ok i m := by
    filter_upwards [Q.Z.grows.eventually_ge_atTop P, hr.eventually_ge_atTop 1,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp hr).eventually_ge_atTop
        (Tuning.load P m * (m + 1))] with i h₁ h₂ h₃
    have h₀ : (0 : ℝ) ≤ Tuning.rho (e i) := by linarith
    have h₄ := mul_le_mul_of_nonneg_right h₃ (Real.rpow_nonneg h₀ (3 / 5 : ℝ))
    rw [Function.comp_apply, ← Real.rpow_add (by linarith)] at h₄
    norm_num at h₄
    exact ⟨h₁, h₂, (le_div_iff₀ (by positivity)).2 (by rw [Tuning.localShift]; linarith)⟩
  have hfree : (Q.Z.U : Filter ℕ) ≤ cofinite := by
    refine Q.Z.U.le_cofinite_or_eq_pure.resolve_right fun ⟨a, ha⟩ => ?_
    have hk := Q.Z.grows
    rw [ha] at hk
    exact lt_irrefl ((e a).k) ((tendsto_pure_left.1 hk) _ (Ioi_mem_atTop _))
  let n (i : ℕ) : ℕ := Nat.findGreatest (fun m => ∀ m' ≤ m, ok i m') i
  have hx (i : ℕ) : ∃ x : Tuning.Path (e i), ok i (n i) → Tuning.Ellipse (e i) (n i) x := by
    by_cases h : ok i (n i)
    · exact (hP (e i) h.1 h.2.1 (n i) h.2.2).imp fun _ hx _ => hx
    · exact ⟨Classical.arbitrary _, fun h' => absurd h' h⟩
  choose x hx using hx
  refine ⟨n, x, tendsto_atTop.2 fun M => ?_, (hok 0).mono fun i h₀ => hx i ?_⟩
  · filter_upwards [(eventually_all_finite (Set.finite_Iic M)).2 fun m' _ => hok m',
      hfree (Nat.cofinite_eq_atTop ▸ eventually_ge_atTop M)] with i h₁ h₂
    exact Nat.le_findGreatest h₂ h₁
  · exact Nat.findGreatest_spec (P := fun m => ∀ m' ≤ m, ok i m') (Nat.zero_le i)
      (fun m' hm' => by rwa [Nat.le_zero.1 hm']) _ le_rfl

/-- `Proof-ProbeRate` (blueprint, #2349), for the Hodge grids of §23.8, `trsync.tex` 112–116, at
every rate of `Tables`: let `x_i` be certified paths at depths tending to infinity, and let the
active size be the height, `u_i = w_i ^ 2`. There is a second ordinary sheet `W'_i` on the same
arenas (the waves of the paths clamped at the height `max(1, k_i / C)`, §§1–3), fixed before the
rate and the stage ultrafilter, such that for every rate `c ≥ 1` and every stage ultrafilter with
good worlds, index filter the ultrafilter of the thermal input and `PreservesZero`, at almost every
stage there is a grid system at the original height `u^*` and rate `c` with raw sheet `W'^*`, on
which the certified sheet `wave x^*` is sound at every standard site. The pad and the nodes are
those of the construction at the pinned rate (openai/math `Grid/Refine/Base.lean` 21–44,
`Grid/Cells/Construction.lean` 25–36); the new raw representatives give the frame's bounds at rate
`c` (§§4–5) and the small actions (§6). On paper: fix the clamp before the rate and the stage
filter, so that only the second raw representative changes, and launch the construction on the
given path; the transferred depth is huge by `PreservesZero` on its reciprocal; the replacement is
sound by `PreservesZero` on the one weighted supremum of §5; the speed bounds transfer over finite
lists. No countable intersection is needed, `hu` identifies the active size with the height, and
the load inequality only serves to produce the certificates.

The proof assembles the steps in `JointPlan/Centres/SoundGrids/`. -/
theorem Input.exists_sound_grids (Q : Input sch) (hu : ∀ i, u i = sch.scale i ^ 2)
    {n : ℕ → ℕ} (hn : Tendsto n Q.Z.U atTop) {x : ∀ i, Tuning.Path (Q.engine i)}
    (hx : ∀ᶠ i in (Q.Z.U : Filter ℕ), Tuning.Ellipse (Q.engine i) (n i) (x i)) :
    ∃ W' : ∀ i, LocalScale (Q.engine i).arena, ∀ c : ℕ, 1 ≤ c →
      ∀ (U : Ultrafilter (Stage u v c)) (hU : Tendsto Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
        ∀ᶠ (q : Stage u v c) in U.toFilter, let : World := q.world
          ∃ m : GridSystem (value u q.i) (Q.arenaAt q.i) c, m.W = Q.sheetAt W' q.i ∧
            ∀ j, m.Sound (I := Unit) (cellAt (Q.sheetAt (fun i => Tuning.wave (x i)) q.i) j)
              (m.node j) := by
  have hu' (i : ℕ) : (u i : ℝ) = (Q.engine i).k := by
    rw [hu i]
    exact (Q.height i).symm
  have hk : Tendsto (fun i => (Q.engine i).k) Q.Z.U atTop := Q.Z.grows
  obtain ⟨D, C, hC, hs⟩ := SoundGrids.exists_clamp_same hk hn hx
  exact ⟨fun i => SoundGrids.clampSheet D C (x i), fun c hc U hU hl hz =>
    SoundGrids.sound_grids hu' hn hx (SoundGrids.bounds hk hx hC) hs hc hU hl hz⟩

end GridInputs

end
end SectionConjecture.LogBound
