import SectionConjecture.LogBound.PlaneAnchor.SheetGrowth
import SectionConjecture.LogBound.PlaneAnchor.LegControl
import SectionConjecture.LogBound.PlaneAnchor.PlaneModerate

/-!
# Integrals on lifted segments

In step C2.9 of the plane curve construction (#2721), the root bounds hold for
every sheet. The integral uses only the chosen continuous lift. The statement
and proof sketch are due to worker-4 in #4995.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open scoped unitInterval

/-- Uniformly bound a lifted straight leg from its base data and the reciprocal
discriminant, without any continuity of the auxiliary root labelling. -/
theorem sheet_leg {T J : Type} [Fintype J] {m : ℕ}
    (g : Growth T) (a : J → T → ℂ) (d e : J → ℕ)
    (x y : T → ℝ → ℂ) (v : T → ℂ) (F : T → ℝ → Polynomial ℂ)
    (r : T × I → Fin m → ℂ)
    (ha : ∀ j, g.Bound (a j)) (hv : g.Bound v)
    (hx : (alongMap g (Prod.fst : T × I → T)).Bound (fun t => x t.1 t.2))
    (hd : ∀ t : T × I, (F t.1 t.2).natDegree = m)
    (hm : ∀ t : T × I, (F t.1 t.2).Monic)
    (hc : ∀ i ≤ m, (alongMap g (Prod.fst : T × I → T)).Bound
      (fun t => (F t.1 t.2).coeff i))
    (hr : ∀ (t : T × I) i, (F t.1 t.2).IsRoot (r t i))
    (hinj : ∀ t, Function.Injective (r t))
    (hi : (alongMap g (Prod.fst : T × I → T)).Bound (fun t =>
      (∏ ij : {ij : Fin m × Fin m // ij.1 ≠ ij.2}, (r t ij.val.1 - r t ij.val.2))⁻¹))
    (hy : ∀ t : T × I, (F t.1 t.2).IsRoot (y t.1 t.2))
    (cont : ∀ t, ContinuousOn (x t) (Set.Icc 0 1) ∧ ContinuousOn (y t) (Set.Icc 0 1) ∧
      ContinuousOn (fun u => (F t u).derivative.eval (y t u)) (Set.Icc 0 1)) :
    g.Bound (fun t => ∫ u in (0 : ℝ)..1,
      (∑ j, a j t * x t u ^ d j * y t u ^ e j) * v t / (F t u).derivative.eval (y t u)) := by
  obtain ⟨k, hk⟩ := sheet_growth (alongMap g (Prod.fst : T × I → T))
    (fun t => F t.1 t.2) hd hm hc r hr hinj hi
  obtain ⟨l, hl⟩ := hx
  refine leg_integral g.base g.two a d e x y (fun t u => (F t u).derivative.eval (y t u))
    v ha hv ⟨max l k, ?_⟩ cont ?_
  · intro t u hu
    obtain ⟨_, hy', hf⟩ := hk (t, ⟨u, hu⟩) _ (hy (t, ⟨u, hu⟩))
    have h := pow_le_pow_right₀ (g.one t) (le_max_right l k)
    exact ⟨(hl (t, ⟨u, hu⟩)).trans (pow_le_pow_right₀ (g.one t) (le_max_left l k)),
      hy'.trans h, hf.trans h⟩
  · intro t u hu
    exact (hk (t, ⟨u, hu⟩) _ (hy (t, ⟨u, hu⟩))).1

end SectionConjecture.LogBound.PlaneAnchor.Comb
