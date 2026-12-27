import SectionConjecture.LogBound.JointPlan.Centres.GenericTraces
import SectionConjecture.LogBound.JointPlan.Centres.ThermalGrids

/-!
# One generic exponent for prescribed sheets

#2332, `Proof-GridProfiles` §5 (blueprint), with the original representatives as in
`Proof-ProbeGrids` §4 (#2349): the generic limit of the exponent of §14, `trperiod.tex` 1176–1180,
chosen after the Hodge grids and before the stage ultrafilter, and approximated by the retained
exponents of §23.8, `trsync.tex` 116–118.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid
open Filter Topology
open Active Active.Stage

namespace GridInputs

variable {V : Flags.Survey} {sch : V.Schedule} {u v : ℕ → ℕ}

/-- §14, `trperiod.tex` 1176–1180 (a generic limit of the exponent; the exceptional set is
countable for each grid), with §23.8, `trsync.tex` 116–118 (generic interior limits, approximated
by the retained exponents), in the form of #2332, `Proof-GridProfiles` §5: let `W_i` be ordinary
sheets on the arenas of the engines. In every open interval `(a, b)` inside `[0, 1]` there is an
exponent `s` outside any given countable set such that, for every sequence `σ_i → s` along the
ultrafilter of the thermal input and every stage ultrafilter with good worlds, index filter that
ultrafilter and `PreservesZero`, at almost every stage the standard part of `σ^*` lies in `(a, b)`
and `σ^*` is generic for every grid system (at the height `u^*`, on the engine's arena, of any
rate) on which the transferred sheet is sound at the nodes `(P, P)` and `(-P, -P)` for every `P`.
The traces of such a grid are standard parts of transferred ordinary defects of `W` at the height
`u_i`; a Lipschitz bound at `s` for their weighted running suprema and one use of `PreservesZero`
on the excess along `σ` rule out the cuts in `m.bad`, which depend only on the standard part of
the exponent. The defects can be read as ordinary functions of `u_i`, zero when `u_i < 2`; two
rational bounds around `s` put the standard part of `σ^*` in `(a, b)`.

The point `s` and the slope bound come from `GenericExponent.exists_slope`, the comparison with the
traces from `GenericExponent.generic_of_slope`. -/
theorem Input.exists_generic (Q : Input sch) (W : ∀ i, LocalScale (Q.engine i).arena)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {E : Set ℝ} (hE : E.Countable) :
    ∃ s ∈ Set.Ioo a b, s ∉ E ∧ ∀ σ : ℕ → ℝ, Tendsto σ Q.Z.U (𝓝 s) →
      ∀ {c : ℕ} (U : Ultrafilter (Stage u v c))
        (hU : Tendsto Stage.world U.toFilter World.good),
        indices hU = Q.Z.U → PreservesZero U Q.Z.U →
        ∀ᶠ (q : Stage u v c) in U.toFilter, let : World := q.world
          q.read σ ∈ Set.Ioo a b ∧
          ∀ {c' : ℕ} (m : GridSystem (value u q.i) (Q.arenaAt q.i) c'),
            (∀ P : ℕ, m.Sound (I := Unit) (cellAt (Q.sheetAt W q.i) (north P)) (m.hi P) ∧
              m.Sound (I := Unit) (cellAt (Q.sheetAt W q.i) (south P)) (m.lo P)) →
            m.Generic (sample σ q.i) := by
  have hmem (i P : ℕ) (x : ℝ) : GenericExponent.envelope (W i) (u i) P x ∈ Set.Icc (0 : ℝ) 1 :=
    GenericExponent.upperEnv_mem (GenericExponent.unitDefect_mem (W i) (u i) P) x
  have hanti (i P : ℕ) : Antitone (GenericExponent.envelope (W i) (u i) P) :=
    GenericExponent.upperEnv_antitone (GenericExponent.unitDefect_mem (W i) (u i) P)
  obtain ⟨s, hs, hsE, K, hK⟩ := GenericExponent.exists_slope (L := Q.Z.U)
    (T := fun i => GenericExponent.weighted (GenericExponent.envelope (W i) (u i)))
    (fun i => GenericExponent.weighted_antitone (hmem i) (hanti i))
    (fun i => GenericExponent.weighted_mem (hmem i)) hab hE
  refine ⟨s, hs, hsE, fun σ hσ c U hU hind hzero => ?_⟩
  obtain ⟨δ, hδ, hslope⟩ := hK σ hσ
  have hstar := GenericExponent.star_slope W u K σ δ fun i P x =>
    (GenericExponent.abs_sub_le_weighted (hmem i) (hanti i) P x (σ i)).trans <| by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (hslope i x) (by positivity)
  filter_upwards [hzero δ hδ, hU.eventually hstar, hU.eventually GenericExponent.generic_of_slope,
    (of_limit hU (hind ▸ hσ)).2.eventually (isOpen_Ioo.mem_nhds hs)] with q hδq hstar hgen hread
  let : World := q.world
  exact ⟨hread, fun m hm => hgen m (Q.sheetAt W q.i) hm K (ha.trans_lt hread.1)
    (hread.2.trans_le hb) hδq (hstar q.i)⟩

end GridInputs

end
end SectionConjecture.LogBound
