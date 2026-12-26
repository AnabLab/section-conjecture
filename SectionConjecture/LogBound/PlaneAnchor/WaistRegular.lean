import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Regularity of the waist circles and integral cohomology of the nodes -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence.Betti

/-- Use local angle coordinates from the covering by the real line. -/
theorem circle_regular : BettiRegular Circle := by
  refine BettiRegular.of_local fun z => ?_
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨e, ht, he⟩ := isLocalHomeomorph_circleExp t
  refine ⟨e.target, e.open_target, ?_,
    (BettiRegular.normed.isOpen e.open_source).homeomorph e.toHomeomorphSourceTarget⟩
  rw [congrFun he t]
  exact e.map_source ht

variable (E : Type) [TopologicalSpace E] [DiscreteTopology E]

/-- The waist space in the excision square. -/
theorem waist_regular : BettiRegular (E × Circle) :=
  BettiRegular.discrete.prod circle_regular

/-- This applies to both the nodes and the branches of the normalization. -/
theorem discrete_integral {i : ℤ} (hi : 0 < i) : Subsingleton (cohom ℤ E i) :=
  cohom_vanish_discrete ℤ hi.ne'

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
