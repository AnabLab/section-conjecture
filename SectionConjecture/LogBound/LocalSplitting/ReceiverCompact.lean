import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback
import OAI.NumberTheory.Transcendence.Geo.An.SolDense

/-!
# Compact families of lifts of the two arguments

Trmark 93–141 and trchoice 46–60. A compact set of complex points
of the pair chart suffices for uniform estimates on its full cover.
No selection of a single component or continuous section is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open OAI.NumberTheory.Transcendence

variable {k A D : Type} [Field k] [CommRing A] [Algebra k A] [CommRing D]
  (m : D →+* A) (E : Type) [CommRing E] [Algebra D E] [Module.Finite D E]
  (σ : k →+* ℂ)

/-- All lifts over a compact subset of the pair chart, in a single
compact family with continuous evaluation of each regular function. -/
theorem compact_family {P : Set (Sol σ A)} (hP : IsCompact P) :
    ∃ (T : Type) (_ : TopologicalSpace T) (x : T → Cover m E →+* ℂ) (Q : Set T),
      IsCompact Q ∧ (∀ a, ContinuousOn (fun t => x t a) Q) ∧
      ∀ (y : Cover m E →+* ℂ) (b : Sol σ A), b ∈ P →
        y.comp (algebraMap A (Cover m E)) = b.toRingHom → ∃ t ∈ Q, y = x t := by
  let := m.toAlgebra
  let R := Cover m E
  have : Module.Finite A R := by unfold R Cover; infer_instance
  let : Algebra k R := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  let f : A →ₐ[k] R := ⟨algebraMap A R, fun _ => rfl⟩
  have hi : f.toRingHom.IsIntegral := fun a => Algebra.IsIntegral.isIntegral (R := A) a
  have hp := Sol.proper_comp σ f hi
  refine ⟨Sol σ R, inferInstance, fun t => t.toRingHom, _, hp.isCompact_preimage hP,
    fun a => (Sol.continuous_apply a).continuousOn, ?_⟩
  intro y b hb hy
  let t : Sol σ R := ⟨y, fun c =>
    (RingHom.congr_fun hy (algebraMap k A c)).trans (b.commutes c)⟩
  have he : t.comp f = b := Sol.ext fun a => RingHom.congr_fun hy a
  exact ⟨t, show t.comp f ∈ P from he.symm ▸ hb, rfl⟩

/-- At the fixed algebraic origin, the complex embedding too can vary
arbitrarily. Over the rationals all its conjugates form a compact set. -/
theorem compact_origin [CharZero k] [Algebra.IsAlgebraic ℚ k] (p : A →ₐ[k] k) :
    ∃ (T : Type) (_ : TopologicalSpace T) (x : T → Cover m E →+* ℂ) (Q : Set T),
      IsCompact Q ∧ (∀ a, ContinuousOn (fun t => x t a) Q) ∧
      ∀ (y : Cover m E →+* ℂ) (v : k →+* ℂ),
        y.comp (algebraMap A (Cover m E)) = v.comp p.toRingHom → ∃ t ∈ Q, y = x t := by
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  let σ₀ := algebraMap ℚ ℂ
  have h : IsCompact (Set.univ : Set (Sol σ₀ k)) := by
    let f : ℚ →ₐ[ℚ] k := Algebra.ofId ℚ k
    have hi : f.toRingHom.IsIntegral := fun a => Algebra.IsIntegral.isIntegral (R := ℚ) a
    have := Sol.finite (A := ℚ) σ₀
    exact (Sol.proper_comp σ₀ f hi).isCompact_preimage (Set.finite_univ.isCompact)
  obtain ⟨T, t, x, Q, hQ, hx, hmem⟩ :=
    compact_family m E σ₀ (h.image (Sol.continuous_comp p.toRingHom.toRatAlgHom))
  refine ⟨T, t, x, Q, hQ, hx, fun y v e => ?_⟩
  exact hmem y _ ⟨Sol.equivAlgHom.symm v.toRatAlgHom, Set.mem_univ _, rfl⟩ e

open Topology

/-- Shrink a neighbourhood of a base point into the given open chart.
When the base change is proper, the same compact set works over that
whole neighbourhood, simultaneously for all choices of extension. -/
theorem compact_patch {Y Z : Type} [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace Z] {j : Sol σ A → Z} {f : Z → Y} (hj : IsOpenEmbedding j)
    (hf : IsProperMap f) (y : Y) (hy : f ⁻¹' {y} ⊆ Set.range j) :
    ∃ P : Set (Sol σ A), IsCompact P ∧
      ∀ᶠ u in 𝓝 y, ∀ z, f z = u → ∃ b ∈ P, j b = z := by
  have h : ∀ᶠ u in 𝓝 y, ∀ z ∈ f ⁻¹' {u}, z ∈ Set.range j :=
    hf.isClosedMap.eventually_nhds_fiber y fun _ hz => hj.isOpen_range.mem_nhds (hy hz)
  obtain ⟨K, hyK, hK, hc⟩ := local_compact_nhds h
  have hsub : f ⁻¹' K ⊆ Set.range j := fun z hz => hK (show f z ∈ K from hz) z rfl
  refine ⟨j ⁻¹' (f ⁻¹' K), hj.isEmbedding.isCompact_iff.mpr ?_, ?_⟩
  · rw [Set.image_preimage_eq_of_subset hsub]
    exact hf.isCompact_preimage hc
  filter_upwards [hyK] with u hu
  rintro z rfl
  obtain ⟨b, rfl⟩ := hsub (show z ∈ f ⁻¹' K from hu)
  exact ⟨b, hu, rfl⟩

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
