import SectionConjecture.LogBound.SeedEstimates.StepPrice

/-!
# One displacement tolerance for the elementary steps

Keep the action, the number of labels, the mode count and the two
vertices arbitrary. Use the analytic extension of the full gate
entries for Taylor estimates and return to the original palette
at both ends of the displacement.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter MatrixApprox
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open scoped Grid Alphabet Matrix.Norms.L2Operator

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

/-- The rank coefficient is chosen once for the frame of the wire. -/
theorem step_clip :
    ∃ M : ℕ, ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : p.M.G →* Equiv.Perm X)
      (d : ℕ) (i j : Fin (p.r.n + 1)) (γ : ℂ → Bool → ℂ), AnalyticAt ℂ γ 0 →
      Annular p.radii (p.extend (γ 0)) →
      let T := p.atRoots ρ d i j ∘ γ
      AnalyticAt ℂ T 0 ∧ ∀ (t : ℕ) (z : ℂ),
        (∑ k ∈ Finset.Icc 1 t, z^k • tcoeff T 0 k).rank ≤ M * (1+t) * Fintype.card X := by
  obtain ⟨M,h⟩ := clip_full p.laws
  refine ⟨M, ?_⟩
  intro X _ _ ρ d i j γ an ha
  exact h σ (p.usable i) (p.usable j) (p.base_eq i j) ρ d (p.C * d)
    (p.extend ∘ γ) (p.extend_analytic an) ha

/-- Translate the parameter of the arc before applying the estimate at zero. -/
theorem step_analytic {X : Type} [Fintype X] [DecidableEq X] (ρ : p.M.G →* Equiv.Perm X)
    (d : ℕ) (i j : Fin (p.r.n + 1)) (γ : ℂ → Bool → ℂ) (z : ℂ)
    (an : AnalyticAt ℂ γ z) (ha : Annular p.radii (p.extend (γ z))) :
    AnalyticAt ℂ (p.atRoots ρ d i j ∘ γ) z := by
  obtain ⟨_,h⟩ := p.step_clip
  have shifted : AnalyticAt ℂ (γ ∘ (· + z)) 0 :=
    an.comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add _)
  have a := (h ρ d i j _ shifted (by simpa using ha)).1
  have b := a.comp_of_eq (f := (· - z)) (analyticAt_id.sub analyticAt_const) (sub_self z)
  simpa [Function.comp_def] using b

/-- Bounds required of every pair of phases, including both orientations
of each step and all choices of the permutation representation. -/
def StepBound (H D s K : ℝ) (d : ℕ) (θ φ : Spin) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : p.M.G →* Equiv.Perm X)
    (i j : Fin (p.r.n + 1)),
    let F := p.atRoots ρ d i j
    let A := F (Puiseux.tint ℓ.e ℓ.S θ)
    let B := F (Puiseux.tint ℓ.e ℓ.S φ)
    ‖A‖ ≤ Real.exp (H * D) ∧ ‖B‖ ≤ Real.exp (H * D) ∧
      ∃ E, RankErr s (B - A) E ∧ ‖E‖ ≤ Real.exp (-K * D)

theorem displacement (room : p.Room) {α β : ℝ} (ha : 0 < α) (hb : 0 < β) :
    ∃ H ≥ 0, ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ δ > 0, ∀ᶠ D : ℝ in atTop,
      ∀ d : ℕ, α * D ≤ d → (d : ℝ) ≤ β * D → ∀ θ φ : Spin, dist θ φ ≤ δ →
        p.StepBound H D s K d θ φ := by
  obtain ⟨r,hr,H,hH,pay⟩ := p.step_price room hb
  obtain ⟨M,clip⟩ := p.step_clip
  refine ⟨H,hH,fun s hs K => ?_⟩
  obtain ⟨ε,he,thin⟩ := thin_disk_loss hs ha hr M H K
  obtain ⟨δ,hδ,ph⟩ := phase_tolerance ℓ he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [thin, eventually_ge_atTop 1] with D hh hD d hd du θ φ near X _ _ ρ i j
  have price := pay D hD d du ρ i j
  refine ⟨(price θ _ (by simpa using hr.le)).2, (price φ _ (by simpa using hr.le)).2,
    hh d hd _ _ _ (ph θ φ near) ?_ ?_⟩
  · intro γ z an hx
    have h := price θ _ hx
    exact ⟨p.step_analytic ρ d i j γ z an h.1, h.2⟩
  · intro γ hγ an
    exact (clip ρ d i j γ an (by rw [hγ,p.extend_tint]; exact p.annular room θ)).2

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
