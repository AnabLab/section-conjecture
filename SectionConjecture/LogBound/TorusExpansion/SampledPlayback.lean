import SectionConjecture.LogBound.TorusExpansion.ChartPlayback
import SectionConjecture.LogBound.TorusExpansion.PlaybackBudget
import SectionConjecture.LogBound.TorusExpansion.ArcConvergence

/-!
# The two time expansions at the issued sample

The cutoff precedes the embedding, the interpolation, and the mesh
angles. The global and translated series are expansions of the same
function. They use the same disc as the two truncation estimates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence VolumeComparison.Puiseux
open OAI.NumberTheory.RankCircuits.EC InverseChart ComplexGraph Scales PriceBounds

attribute [local instance] completedAlgebra FixedField.number

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {R a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}

set_option maxHeartbeats 400000 in
/-- Apply to the point and displacement identities of the arc sample.
The multiplier bound is needed only for the divided equation. -/
theorem eventually_sampled_playback (A : OnTower Q.ground hv hw z b a)
    (c : ℕ) (D : Band) {charge r : ℝ} (hc : 0 < charge) (hr : 0 < r) :
    ∀ᶠ κ : ℝ in atTop, ∀ {α s : ℝ}, D.admits α s →
    ∀ {J : Type} (e : J → ℕ+) (S : J → ℝ) (ξ : J → Circle) (j : J),
      charge * κ ^ α ≤ S j →
    ∀ {m : l.Multiple} {d : LocalData W z I m} (Y : Interpolation A c d)
      (ψ : Q.ground.F →+* ℂ) (n : ℕ),
      let t := tint e S ξ j ^ (e j : ℕ)
      let v := playbackShrink D κ
      let radius := 1 / 2 * (v * r)
      ∀ (pt : Slots σ ρ P.a ⊕ τ → ℂ) (δ : Slots σ ρ P.a ⊕ τ → PowerSeries ℂ),
        (∀ i, pt i = w∞.sum (PowerSeries.map ψ (Y.arc n i)) (fun _ => t)) →
        δ = shift (displacement ψ (Y.arc n)) (fun _ => t) →
        (0 < v ∧ v < 1 ∧ 0 < v ^ 2 ∧ ‖t‖ + v ^ 2 ≤ radius) ∧
        (∃ U : (Slots σ ρ P.a ⊕ τ) → (Unit → ℂ) → ℂ,
          (∀ i, w∞.HasSeries (fun _ : Unit => radius) (U i) (PowerSeries.map ψ (Y.arc n i))) ∧
          ∀ i, w∞.HasSeriesAt (U i) (fun _ => t)
            (δ i + algebraMap ℂ (PowerSeries ℂ) (pt i))) ∧
        ∀ {M : ℝ} {θ : ℂ}, 0 ≤ M → M ≤ Real.exp κ →
          (radius + ‖θ‖) ^ (2 * R - 1) ≤ Real.exp κ →
          ∀ i : ℕ, i < R →
            let tail := M * v ^ (⌊ramp D κ⌋₊ + 1) * 2
            tail ≤ playbackError D κ * (v ^ 2) ^ i ∧
              (radius + ‖θ‖) ^ (2 * R - 1) * tail ≤ playbackError D κ * (v ^ 2) ^ i := by
  have hlo : 0 < D.lower := by
    unfold Band.lower Band.upper
    have := D.gamma.1
    positivity
  have lim : Tendsto (playbackShrink D) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_rpow_atTop (show 0 < 3 * D.lower / 4 by positivity))
  have small : ∀ᶠ κ : ℝ in atTop,
      1 / 2 * (playbackShrink D κ * r) < complexRadius Q A c := by
    have limit : Tendsto (fun κ => 1 / 2 * (playbackShrink D κ * r)) atTop (𝓝 0) := by
      simpa using (lim.mul_const r).const_mul (1 / 2 : ℝ)
    exact limit.eventually (gt_mem_nhds (complexRadius_pos Q A c))
  filter_upwards [small, eventually_playback_radius D hc hr, eventually_playback_error D R]
    with κ inside room err
  intro α s adm J e S ξ j time m d Y ψ n t v radius pt δ hp hd
  obtain ⟨pos, lt, pos', fit⟩ := room adm e S ξ j time
  have ht : ‖t‖ < radius := (lt_add_of_pos_right _ pos').trans_le fit
  refine ⟨⟨pos, lt, pos', fit⟩, chart_playback ψ (Y.arc n) ht ?_ hp hd, ?_⟩
  · exact fun i => (Y.arc_coeffBound ψ n i).converges.restrict (fun _ => inside.le)
  · intro M θ nonneg bounded factor
    exact err nonneg bounded factor

end SectionConjecture.LogBound.TorusExpansion
