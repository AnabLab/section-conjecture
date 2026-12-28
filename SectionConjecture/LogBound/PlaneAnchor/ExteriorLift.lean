import Mathlib.Topology.Maps.Proper.Basic
import SectionConjecture.LogBound.PlaneAnchor.MoveOnCompact
import SectionConjecture.LogBound.PlaneAnchor.PrescribedMove

/-!
# A common exterior lift over all small parameter pairs

A single motion suffices both for turning the nearby fibre and
for lifting the exterior return from the central fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Topology OAI.NumberTheory.Transcendence.Betti

variable {X : Type} [TopologicalSpace X] [T4Space X]

/-- On a closed exterior K the motion lifts the parameter, and on
the closed bands A it agrees with the chart formula. Points of the
outer part V stay in the open region U where the turn ends at the
identity. The three requirements are uniform in both parameters. -/
theorem exterior_lift (π : X → ℂ) (hp : IsProperMap π)
    {K A V U : Set X} (hK : IsClosed K) (hA : IsClosed A)
    (hV : IsClosed V) (hU : IsOpen U) (hVK : V ⊆ K) (hVU : V ⊆ U)
    (move : ∀ x ∈ K, π x = 0 → CanMove π ∅ x)
    (G : X × ℂ → X) (hG : ∀ x ∈ A, π x = 0 → ∀ᶠ z in 𝓝 (x, π x),
      ContinuousAt G z ∧ π (G z) = z.2 ∧ (π z.1 = z.2 → G z = z.1)) :
    ∃ H : X × ℂ → X, (∀ x, H (x, π x) = x) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)), ∀ x, π x = p.1 →
        (x ∈ K → ContinuousAt H (x, p.2) ∧ π (H (x, p.2)) = p.2) ∧
        (x ∈ A → H (x, p.2) = G (x, p.2)) ∧
        (x ∈ V → H (x, p.2) ∈ U) := by
  let S := π ⁻¹' {(0 : ℂ)}
  have hs : IsCompact S := hp.isCompact_preimage isCompact_singleton
  obtain ⟨F, hf, hF⟩ := move_on_compact π hp.continuous (S ∩ K)
    (hs.inter_right hK) (fun x hx => move x hx.2 hx.1)
  obtain ⟨H, he, hH, hg⟩ := prescribed_move π hp.continuous (S ∩ K) (S ∩ A)
    (hs.isClosed.inter hA) F G hf hF fun x hx => hG x hx.2 hx.1
  refine ⟨H, he, ?_⟩
  let P := fun z : X × ℂ =>
    (z.1 ∈ K → ContinuousAt H z ∧ π (H z) = z.2) ∧
    (z.1 ∈ A → H z = G z) ∧ (z.1 ∈ V → H z ∈ U)
  suffices h : ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℂ)),
      ∀ z ∈ (Prod.map π id) ⁻¹' {p}, P z by
    filter_upwards [h] with p hnear
    intro x hx
    exact hnear (x, p.2) (show (π x, p.2) = p by rw [hx])
  apply (hp.prodMap isProperMap_id).isClosedMap.eventually_nhds_fiber
  rintro ⟨x, t⟩ (hxt : (π x, t) = (0, 0))
  have hx := congrArg Prod.fst hxt
  have ht := congrArg Prod.snd hxt
  change π x = 0 at hx
  change t = 0 at ht
  rw [ht, ← hx]
  have skip {B : Set X} (hB : IsClosed B) (hb : x ∉ B) :
      ∀ᶠ z in 𝓝 (x, π x), z.1 ∉ B :=
    (continuous_fst.continuousAt (x := (x, π x))).eventually
      (hB.isOpen_compl.eventually_mem (show x ∈ Bᶜ from hb))
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
  · by_cases h : x ∈ K
    · exact (hH x ⟨hx, h⟩).mono fun _ h' _ => h'
    · exact (skip hK h).mono fun _ h' h'' => (h' h'').elim
  · by_cases h : x ∈ A
    · exact (hg x ⟨hx, h⟩).mono fun _ h' _ => h'
    · exact (skip hA h).mono fun _ h' h'' => (h' h'').elim
  · by_cases h : x ∈ V
    · have cont := (hH x ⟨hx, hVK h⟩).self_of_nhds.1
      have hmem : H (x, π x) ∈ U := (he x).symm ▸ hVU h
      exact (cont.eventually (hU.eventually_mem hmem)).mono fun _ h' _ => h'
    · exact (skip hV h).mono fun _ h' h'' => (h' h'').elim

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
