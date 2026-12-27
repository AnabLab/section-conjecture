import SectionConjecture.LogBound.JointPlan.Centres.PageAgreement
import SectionConjecture.LogBound.SeedEstimates.SampledFlags
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.HodgeFlag

/-!
# Uniform cost of reading the same Hodge markings on the issued sheet

Use a common polarized frame for the two assignments. The entries of
the frame may depend on all the angles and the marking. Only its fixed
number of weights and their common range enter the estimate.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Transport HodgeBounds Schanuel.Circuit
open Filter Topology SweepEstimates Grid
open scoped Grid Alphabet

attribute [local instance] StateLaws.holds FullBandLaws.holds Arena.Facts.holds

variable {I : Type} [Fintype I] [DecidableEq I] {L : ℕ}

/-- Each occurrence contributes one squared distance per frame index. -/
theorem recenter_on_sheets {a : Arena} [a.FlagInterpolation] [a.Fold] {t : Therm}
    {w w' : ℤ → ComplexState a t Unit} {δ : ℝ}
    (h : ∀ j : ℤ, |j| ≤ L → (w' j).Maxwell ∧ dist (w j) (w' j) ^ 2 ≤ δ)
    (x : Smooth I) (hx : x.Regular) (hl : x.B.L ≤ L) (r : Region) :
    dist (recenter x w r) (recenter x w' r) ^ 2 ≤ Fintype.card I * δ := by
  have bound : dist (recenter x w r) (recenter x w' r) ≤ dist (x.roll w) (x.roll w') := by
    rw [recenter, recenter, Arena.dist_shift_shift, Smooth.rawSong, Smooth.rawSong]
    erw [dist_run]
    exact AmbientSpace.dist_restrict _ (StateSpace.lives _) (StateSpace.lives _)
  refine (sq_le_sq₀ dist_nonneg dist_nonneg |>.2 bound).trans ?_
  obtain ⟨q, g, frame, he⟩ := chosen w hx
  have step (i : I) : |q i| ≤ L :=
    (abs_le.mpr (frame.step_bounds i)).trans (by exact_mod_cast hl)
  have he' : x.roll w' = (StateSpace.cfamily (w' ∘ q)).wire g := by
    apply Vec.assign_eq _ frame
    intro j hj
    obtain ⟨i, rfl⟩ := (Vec.occurs frame j).mp hj
    exact (h _ (step i)).1
  rw [he, he', (StateSpace.isometry_wire (Vec.vet.mp frame.isUnit)).dist_eq,
    StateSpace.cfamily, StateSpace.cfamily, (StateSpace.isometry_creindex _).dist_eq,
    StateSpace.sq_cpile]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => (h _ (step i)).2)

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch}
    {W : ∀ i, LocalScale (Q.engine i).arena} {N : ℕ} {vr : Grid.Rates}

/-- One event controls the cost at every weight on the antidiagonal.
Both representatives are kept at their original temperature. -/
theorem sheet_sites (rep : Q.Represents W) (G : GridInputs.Layer Q N vr)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in Q.Z.U.toFilter, ∀ j : ℤ, |j| ≤ ((N - 1 : ℕ) : ℤ) →
      (G.sheet i (j, -j)).Maxwell ∧
      dist (W i (j, -j)) (G.sheet i (j, -j)) ^ 2 ≤ δ * Real.log (Q.Z.K.height i) := by
  have good (j : ℤ) (hj : |j| ≤ ((N - 1 : ℕ) : ℤ)) :
      ∀ᶠ i in Q.Z.U.toFilter, (G.sheet i (j, -j)).Maxwell ∧
        dist (W i (j, -j)) (G.sheet i (j, -j)) ^ 2 ≤ δ * Real.log (Q.Z.K.height i) := by
    have a := abs_le.mp hj
    have j₀ : PeriodBounds.Grid.In (N - 1) (j, -j) := ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    have j₁ : PeriodBounds.Grid.In N (j, -j) := ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    let y : ComplexBandFamily Q.Z.B GridInputs.cap Unit := fun i => W i (j, -j)
    obtain ⟨hy, eq⟩ := rep G _ j₀
    have hg := G.data.good j₁
    have hsq : y.sq (G.W.raw (j, -j)) = Q.Z.B.eval (fun _ => 0) := by
      rw [hy.shows.sq hg.shows, eq, Scale.eval_zero]
      exact FullBand.sq_self _
    have hk : Soil Q.Z.B Q.Z.K.height := Soil.of_trace Q.Z.trace
    have small := hk.eval.1 hsq
    simp only [sub_zero] at small
    filter_upwards [hg.maxwell, small.eventually (gt_mem_nhds hd),
      Q.Z.grows.eventually (eventually_gt_atTop 1)] with i hm hi hlog
    exact ⟨hm, ((div_lt_iff₀ (Real.log_pos hlog)).mp hi).le⟩
  let s := Finset.Icc (-((N - 1 : ℕ) : ℤ)) ((N - 1 : ℕ) : ℤ)
  filter_upwards [eventually_all.mpr fun j : s =>
      good _ (abs_le.mpr (Finset.mem_Icc.mp j.property))] with i hi j hj
  exact hi ⟨j, Finset.mem_Icc.mpr (abs_le.mp hj)⟩

end SectionConjecture.LogBound.SeedEstimates.HodgeState
