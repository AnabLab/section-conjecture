import SectionConjecture.LogBound.InverseChart.UniformGerm

/-!
# Identifying the designated point on the left

Trperiod 981–1013. A single neighbourhood bound on the initial point
suffices for the variable and frozen cases. Only the selected slots
are compared on the germ. The initial bound works before the choice
of the embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open Filter Topology

variable {k R σ K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [CommRing R] [Algebra k R] [NormedField K] [CharZero K] [Algebra k K]
  {q : R →ₐ[k] k} {u : σ → R} [Finite σ]

/-- Near a shared initial point in the separation disk, the readings
are determined by the selected arguments of the ordinary chart. -/
theorem Parameters.eq_germ_of_slots (ν : Parameters q u)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) {Y : Type} [TopologicalSpace Y] {y : Y}
    (v w : Y → R →ₐ[k] K) (hv : ∀ r, ContinuousAt (fun z => v z r) y)
    (hw : ∀ r, ContinuousAt (fun z => w z r) y) (h : v y = w y)
    (h₀ : ∀ i, ‖v y (u i) - algebraMap k K (q (u i))‖ < (ν.uniform_eq hu K).choose)
    (he : ∀ᶠ z in 𝓝 y, ∀ i, v z (u (ν.index i)) = w z (u (ν.index i))) :
    ∀ᶠ z in 𝓝 y, v z = w z := by
  have close (f : Y → R →ₐ[k] K) (hf : ∀ r, ContinuousAt (fun z => f z r) y)
      (hfy : f y = v y) :
      ∀ᶠ z in 𝓝 y, ∀ i, ‖f z (u i) - algebraMap k K (q (u i))‖ ≤ (ν.uniform_eq hu K).choose := by
    apply eventually_all.mpr
    intro i
    have hlt : ‖f y (u i) - algebraMap k K (q (u i))‖ < (ν.uniform_eq hu K).choose := by
      rw [hfy]
      exact h₀ i
    exact (((hf (u i)).sub continuousAt_const).norm.eventually (gt_mem_nhds hlt)).mono
      fun _ hx => le_of_lt hx
  filter_upwards [he, close v hv rfl, close w hw h.symm] with z he hv hw
  have hz := (ν.uniform_eq hu K).choose_spec.2 (algebraMap k K) (v z).toRingHom (w z).toRingHom
    (v z).comp_algebraMap (w z).comp_algebraMap hv hw he
  exact AlgHom.ext (RingHom.congr_fun hz)

end SectionConjecture.LogBound.InverseChart
