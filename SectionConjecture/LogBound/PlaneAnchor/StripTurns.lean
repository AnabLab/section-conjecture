import SectionConjecture.LogBound.PlaneAnchor.RayStrip
import SectionConjecture.LogBound.CurveAnchor.Ray

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Topology
open scoped unitInterval

/-- Join two short rays by a strip which stays inside the given open
near the face for every position and every angle of a full turn. -/
theorem uniform_turn_strip {X : Type} [TopologicalSpace X] (x y : C(I, X))
    (p : Path (x 0) (y 0)) (U : Set (X × ℂ)) (ho : IsOpen U)
    (h : ∀ i, (p i, 0) ∈ U)
    (a b : I → ℂ) (ca : ContinuousOn a (Set.Ioi 0)) (cb : ContinuousOn b (Set.Ioi 0))
    (ha : Tendsto (stripQ ∘ a) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (stripQ ∘ b) (𝓝[>] 0) (𝓝 0)) :
    Continuous (stripTime a b) ∧
    ∃ (p' : Path (x 0) (y 0)) (u : C(I × I, X)), p.Homotopic p' ∧
      Set.range p' ⊆ Set.range p ∧
      (∀ i, u (i, 0) = p' i) ∧ (∀ t, u (0, t) = x t) ∧ (∀ t, u (1, t) = y t) ∧
      ∀ᶠ t in 𝓝 (0 : I), ∀ i, ∀ r : I,
        (u (i, t), stripTime a b (i, t) * Puiseux.q (r : ℝ)) ∈ U := by
  let turn : (X × ℂ) × I → X × ℂ := fun v => (v.1.1, v.1.2 * Puiseux.q (v.2 : ℝ))
  have ct : Continuous turn := by unfold turn; fun_prop
  let W := {v : X × ℂ | ∀ r : I, turn (v, r) ∈ U}
  have hw : W = (Prod.fst '' (turn ⁻¹' Uᶜ))ᶜ := by
    ext v
    constructor
    · rintro hv ⟨⟨v, r⟩, hn, rfl⟩
      exact hn (hv r)
    · intro hv r
      by_contra hn
      exact hv ⟨(v, r), hn, rfl⟩
  have wo : IsOpen W := by
    rw [hw]
    exact (isClosedMap_fst_of_compactSpace _ (ho.isClosed_compl.preimage ct)).isOpen_compl
  exact strip x y p W wo (fun i r => by simpa [turn] using h i) a b ca cb ha hb

end SectionConjecture.LogBound.PlaneAnchor.Transport
