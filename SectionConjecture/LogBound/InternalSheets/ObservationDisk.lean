import SectionConjecture.LogBound.InternalSheets.CommonAxes
import SectionConjecture.LogBound.TraceCharts.CommonMargin

/-!
# The period displacement on the actual common axes

Trmean 316–323. The independent argument after fitting uses the
actual mesh at the observation. All labels and phases use the same
threshold for the depth of the common axes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples TraceRows
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

open SAV TraceCharts PeriodBoxes Trace Metric

namespace CommonAxes

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n g : ℕ} {q : ℝ} {c : Parameters} {A : Type}
    {m : A → MarkedRows hk b j n q (c.ordinary + c.privateDim)} {K : ℝ}
    (p : CommonAxes m g K)

/-- Use the winding of each actual slot to move its observed value. -/
def ray (o : p.slots.Outer b) (t : UnitAddTorus (Fin g)) (a : A) (z : ℂ) : Space g :=
  fun i => z ^ ((m a).e (p.axis a i) : ℕ) * p.vector o t a i

@[simp] theorem ray_one (o : p.slots.Outer b) (t : UnitAddTorus (Fin g)) (a : A) :
    p.ray o t a 1 = p.vector o t a := by
  funext i
  simp [ray]

/-- The endpoint norm ignores the local windings and phases. -/
theorem norm_vector (o : p.slots.Outer b) (t : UnitAddTorus (Fin g)) (a : A) :
    ‖p.vector o t a‖ ≤ Real.exp (-K) := by
  rw [p.perturbation]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  simp [Trace.angle, torusMap, Complex.norm_exp]

variable {F : Type} [Field F] [Algebra F ℂ] {G : AbVar F}

/-- One disk for each actual row works at every accepted lift before
the inner and outer angle variables are chosen. -/
theorem observation_disk (r : Region g) (u : Origin G g) :
    ∃ L₀ K₀ : ℝ, ∀ {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {c : Parameters} {A : Type}
      {m : A → MarkedRows hk b j n q (c.ordinary + c.privateDim)} {K : ℝ}
      (p : CommonAxes m g K), K₀ ≤ K → ∀ a : A, ∃ ρ > 1,
        ∀ L ≥ L₀, ∀ x ∈ r.D, ∀ o : p.slots.Outer b, ∀ t : UnitAddTorus (Fin g),
          let path := fun z => x + u.κ (p.ray o t a z)
          DifferentiableOn ℂ path (ball 0 ρ) ∧ Set.MapsTo path (ball 0 ρ) (r.domain L) ∧
            path 0 = x ∧ path 1 = x + u.κ (p.vector o t a) := by
  obtain ⟨L₀, ε, hε, h⟩ := common_period_margin r u 0
  obtain ⟨K₀, hK⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds hε)).exists
  refine ⟨L₀, K₀, ?_⟩
  intro κ hk b j n q c A m K p hk' a
  obtain ⟨ρ, hρ, h'⟩ := h ((m a).e ∘ p.axis a)
  refine ⟨ρ, hρ, fun L hL x hx o t => ?_⟩
  exact h' L hL x (.inl hx) (p.vector o t a)
    ((p.norm_vector o t a).trans ((Real.exp_le_exp.mpr (neg_le_neg hk')).trans (le_of_lt hK)))

end CommonAxes
end
end SectionConjecture.LogBound.InternalSheets
