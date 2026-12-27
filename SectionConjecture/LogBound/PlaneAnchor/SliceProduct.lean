import SectionConjecture.LogBound.PlaneAnchor.ExteriorSeamsAt

/-!
# The exterior and affine charts in an embedded fibre

Lift both kinds of parametrizations through the same inclusion of the
Cartesian fibre. The identities in the total space retain the original
parametrizations, including the values on the marked seams.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Set

variable {B X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → B}

/-- An injective chart over one parameter lifts to the corresponding fibre. -/
theorem lift_to_fibre {b : B} {T : Type*} [TopologicalSpace T]
    (f : C(Y, X)) (hf : Topology.IsEmbedding f) (hr : range f = {x | p x = b})
    (j : C(T, X)) (hi : Function.Injective j) (hp : ∀ t, p (j t) = b) :
    ∃ k : C(T, Y), Function.Injective k ∧ ∀ t, f (k t) = j t := by
  have h : ∀ t, ∃ y, f y = j t := by
    intro t
    change j t ∈ range f
    rw [hr]
    exact hp t
  choose k hk using h
  have hc : Continuous k := by
    apply hf.continuous_iff.mpr
    exact j.continuous.congr fun t => (hk t).symm
  refine ⟨⟨k, hc⟩, ?_, hk⟩
  intro t u e
  exact hi ((hk t).symm.trans ((congrArg f e).trans (hk u)))

/-- Specialize the exterior product to one fibre. Membership in its image
can be checked in the total space using only the exterior condition. -/
theorem slice_product [TopologicalSpace B] {U : Set B} {D : Set X}
    {O : Type*} [TopologicalSpace O] (M : C(↥U × O, X))
    (base : ∀ s o, p (M (s, o)) = s.val)
    (inj : ∀ s, Function.Injective (fun o => M (s, o)))
    (hits : ∀ s x, (∃ o, M (s, o) = x) ↔ x ∈ D ∧ p x = s.val)
    (s : ↥U) (f : C(Y, X)) (hf : Topology.IsEmbedding f)
    (hr : range f = {x | p x = s.val}) :
    ∃ old : C(O, Y), Function.Injective old ∧
      (∀ o, f (old o) = M (s, o)) ∧ ∀ y, y ∈ range old ↔ f y ∈ D := by
  let j : C(O, X) := ⟨fun o => M (s, o),
    M.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨old, hi, he⟩ := lift_to_fibre f hf hr j (inj s) (base s)
  refine ⟨old, hi, he, fun y => ?_⟩
  constructor
  · rintro ⟨o, rfl⟩
    exact ((hits s (f (old o))).mp ⟨o, (he o).symm⟩).1
  · intro hy
    have hp : p (f y) = s.val := by
      have h : f y ∈ range f := ⟨y, rfl⟩
      rw [hr] at h
      exact h
    obtain ⟨o, ho⟩ := (hits s (f y)).mpr ⟨hy, hp⟩
    exact ⟨o, hf.injective ((he o).trans ho)⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
