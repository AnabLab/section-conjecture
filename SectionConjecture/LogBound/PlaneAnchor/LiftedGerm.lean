import SectionConjecture.LogBound.PlaneAnchor.SmoothCoordinates

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
open scoped unitInterval

/-- Retain a specified lifted path, using the analytic coordinate germs to
make it smooth on the closed interval, including its two endpoints. -/
theorem lifted_germ {Y : SchFT ℂ} [IsAffine Y.X]
    (X W : Γ(Y.X, ⊤))
    (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π) ![X, W]))
    (p : I → Y.pt (Sp.pt (RingHom.id ℂ))) (x y : ℝ → ℂ)
    (read : ∀ t, (p t).val.evalΓ X = x t ∧ (p t).val.evalΓ W = y t)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ x t ∧ AnalyticAt ℝ y t)
    (live : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 t,
      ∃ q : Y.pt (Sp.pt (RingHom.id ℂ)), q.val.evalΓ X = x u ∧ q.val.evalΓ W = y u) :
    ∃ f : ℝ → Y.pt (Sp.pt (RingHom.id ℂ)), SmoothOn f (Set.Icc 0 1) ∧ (∀ t : I, f t = p t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 t,
        (f u).val.evalΓ X = x u ∧ (f u).val.evalΓ W = y u := by
  classical
  let f (t : ℝ) : Y.pt (Sp.pt (RingHom.id ℂ)) :=
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then p ⟨t, ht⟩
    else if h : ∃ q : Y.pt (Sp.pt (RingHom.id ℂ)),
        q.val.evalΓ X = x t ∧ q.val.evalΓ W = y t then h.choose
    else p 0
  have keep (t : I) : f t = p t := dite_eq_left t.property
  have germs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᶠ u in 𝓝 t, (f u).val.evalΓ X = x u ∧ (f u).val.evalΓ W = y u := by
    filter_upwards [live t ht] with u hu
    by_cases h : u ∈ Set.Icc (0 : ℝ) 1
    · rw [show f u = p ⟨u, h⟩ from keep ⟨u, h⟩]
      exact read ⟨u, h⟩
    · rw [show f u = hu.choose by unfold f; rw [dite_eq_right h, dite_eq_left hu]]
      exact hu.choose_spec
  refine ⟨f, ?_, keep, germs⟩
  intro t ht
  have smooth {z : ℝ → ℂ} (hz : AnalyticAt ℝ z t) : SmoothAt z t :=
    smoothAt_iff.mpr (hz.eventually_analyticAt.mono fun _ h => h.contDiffAt)
  exact smoothAt_plane X W gen
    ((smooth (ha t ht).1).congr ((germs t ht).mono fun _ h => h.1.symm))
    ((smooth (ha t ht).2).congr ((germs t ht).mono fun _ h => h.2.symm))

end SectionConjecture.LogBound.PlaneAnchor.Clock
