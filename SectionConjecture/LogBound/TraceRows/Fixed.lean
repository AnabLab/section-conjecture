import SectionConjecture.LogBound.Trace.Internal

/-!
# Uniform trace bounds before drawing the label

Lemma 22.4 and Theorem 22.3. At each fixed value of the
other complex data, take a single envelope of the mean over
all markings in the internal term.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open MeasureTheory Filter Set Trace

/-- Fixed geometry for one complex trace estimate. D contains
the working points. C contains the other endpoints. -/
structure Region (g : ℕ) where
  positive : 0 < g
  B : Trace.Basis g
  D : Set (Space g)
  U : Set (Space g)
  C : Set (Space g)
  b : Space g → ℝ
  κ : Space g → Space g
  depth : Depth B U b
  compact : IsCompact D
  inside : D ⊆ U
  endpoints : IsCompact C
  live : C ⊆ U
  nonempty : C.Nonempty
  analytic : AnalyticAt ℂ κ 0
  center : κ 0 = 0
  inverse : Function.Bijective (fderiv ℂ κ 0)

variable {g m : ℕ} (r : Region g) {K L M A : ℝ}

/-- Uniform mean of the internal contribution before
conditioning on any event. -/
def fee (m : ℕ) (K L M A : ℝ) :=
  M * (A / L * (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2))

/-- The estimate for every chart over the given region. The
point w can be maximized before drawing a label or an angle. -/
def Region.Controls (m : ℕ) (K L M A : ℝ) : Prop :=
  ∀ T : Internal r.B r.D r.U r.b L M m, ∃ w ∈ r.C,
    (∀ (x : Index g m × (Fin g → ℝ)) y, (x.1 ∈ T.good → y ∈ r.C) →
      T.error r.κ K x y ≤ T.error r.κ K x w) ∧
    (∀ i, IntegrableOn (fun θ => T.error r.κ K (i, θ) w) (angles g)) ∧
    fullMean (fun i θ => T.error r.κ K (i, θ) w) ≤ fee m K L M A

/-- The three constants are uniform in the order, the replica,
the thermal parameters and the entire atlas. -/
theorem Region.constants : ∃ A K₀ L₀ : ℝ, 0 < A ∧ 0 < K₀ ∧ 0 < L₀ ∧
    ∀ K ≥ K₀, ∀ L ≥ L₀, ∀ m : ℕ, 1 ≤ m → ∀ M > 0, r.Controls m K L M A := by
  obtain ⟨A, K₀, L₀, hA, hk, hl, hf⟩ := volume_bound r.positive r.depth r.compact
    r.inside r.endpoints r.live r.nonempty r.analytic r.center r.inverse
  obtain ⟨J, hJ⟩ := r.endpoints.bddAbove_image (r.depth.continuous.mono r.live)
  refine ⟨A, K₀, max L₀ (J + 1), hA, hk, hl.trans_le (le_max_left ..), ?_⟩
  intro K hK L hL m hm M hM T
  have hCL : r.C ⊆ {z | z ∈ r.U ∧ r.b z < L} :=
    fun _ h => ⟨r.live h, (hJ (mem_image_of_mem _ h)).trans_lt
      ((lt_add_one _).trans_le ((le_max_right ..).trans hL))⟩
  obtain ⟨w, hw, he⟩ := T.envelope r.endpoints r.nonempty hCL
  exact ⟨w, hw, he r.κ K, hf K hK L ((le_max_left ..).trans hL) m hm T.a T.R
    M T.pos hM T.F T.bound T.good (fun _ _ => w) T.compact
      (fun _ _ => ⟨measurable_const, fun _ => hw⟩)⟩

end
end SectionConjecture.LogBound.TraceRows
