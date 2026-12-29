import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# Proper excision for the collapsing waist circles

This proves the collapse injection and identifies its image with the classes restricting to zero
on the waist circles, for any additive coefficient group. This is C2 step 5 of the plan on
issue #2721, in the form specified by issue #3341.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti

/-- X is the central fibre and Y the smooth one. The labelled union W
of the collapsing circles sits over the discrete node set E. -/
theorem pull_eq_waist_kernel {X Y E W : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace W]
    [CompactSpace Y] [CompactSpace W] [Finite E] [DiscreteTopology E]
    (hx : BettiRegular X) (hy : BettiRegular Y)
    (he : BettiRegular E) (hw : BettiRegular W)
    (g : C(W, E)) (j : C(W, Y)) (i : C(E, X)) (f : C(Y, X))
    (sq : Excises g j i f)
    (s : C(E, W)) (hs : ∀ e, g (s e) = e) (hc : ∀ w, Joined w (s (g w)))
    (A : Type) [AddCommGroup A] :
    Function.Injective ((pull A f).H 1) ∧
      ∀ u : cohom A Y 1, (∃ v, (pull A f).H 1 v = u) ↔ (pull A j).H 1 u = 0 := by
  have : T2Space X := hx.t2
  have : T2Space Y := hy.t2
  have cart := pull_proper_excision A hx he hy hw sq
    i.continuous.isProperMap j.continuous.isProperMap f.continuous.isProperMap
    (T2Space.isSeparatedMap f)
  have hg0 (z : cohom A W 0) : (pull A g).H 0 ((pull A s).H 0 z) = z := by
    apply value_ext
    intro w
    simp only [value_pull]
    exact (value_joined z (hc w)).symm
  have he1 (a : cohom A E 1) : a = 0 := by
    apply loopValue_ext
    intro e p
    have hp : p = Path.refl e := by
      ext t
      exact (PreconnectedSpace.constant inferInstance p.continuous
        (x := t) (y := 0)).trans p.source
    rw [hp]
    simp
  have hd0 (z : cohom A W 0) : cart.δ (show (0 : ℤ) + 1 = 1 from rfl) z = 0 := by
    apply (cart.right_exact rfl z).mpr
    exact ⟨(pull A s).H 0 z, 0, by simpa using hg0 z⟩
  constructor
  · intro v₁ v₂ hv
    apply sub_eq_zero.mp
    obtain ⟨z, hz⟩ := (cart.left_exact (i := 0) (j := 1) rfl (v₁ - v₂)).mp
      ⟨he1 _, by rw [map_sub, hv, sub_self]⟩
    exact hz.symm.trans (hd0 z)
  · intro u
    constructor
    · rintro ⟨v, rfl⟩
      have h := (cart.mid_exact ((pull A i).H 1 v) ((pull A f).H 1 v)).mpr
        ⟨v, rfl, rfl⟩
      rw [he1 ((pull A i).H 1 v), map_zero] at h
      exact h.symm
    · intro hu
      obtain ⟨v, _, hv⟩ := (cart.mid_exact (0 : cohom A E 1) u).mp (by
        rw [map_zero, hu])
      exact ⟨v, hv⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
