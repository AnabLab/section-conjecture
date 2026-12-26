import SectionConjecture.LogBound.AbelianPanel.Frame

/-!
# Uniqueness of the period of a relative lift

The absolute restriction together with one normalized path evaluation
determines the period, even when evaluation on the base ring has a kernel.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open Cell Module

namespace SectionConjecture.LogBound.AbelianPanel

namespace Framed

variable {H : Hall} {G : AGp (Sp H.E)} {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)} (F : Framed Y a d)

lemma period_ext (h : G.AbVar) (v : H.Mark)
    (q : (relative Y).HB (Sp.pt (H.eval v)) ℂ 1 →ₗ[ℂ] ℂ)
    (hq : q ((relative Y).periodN (H.eval v) 1 (F.c (.inl ()))) = 1)
    {x y : (relative Y).HN 1}
    (hr : restrictN (sectionOf G 0) (sectionOf G Y) x =
      restrictN (sectionOf G 0) (sectionOf G Y) y)
    (he : q ((relative Y).periodN (H.eval v) 1 x) = q ((relative Y).periodN (H.eval v) 1 y)) :
    (relative Y).periodN (H.eval v) 1 x = (relative Y).periodN (H.eval v) 1 y := by
  obtain ⟨b, hb⟩ := pointFrame H
  have hs := (abelian_exact Y h).2.1
  obtain ⟨w, hw⟩ := (hs (x - y)).mp (by rw [map_sub, hr, sub_self])
  rw [← b.sum_repr w, Fintype.sum_unique, map_smul, hb, ← F.firstN] at hw
  have zero : q ((relative Y).periodN (H.eval v) 1 (x - y)) = 0 := by
    rw [map_sub, map_sub, he, sub_self]
  rw [← hw, LinearMap.map_smulₛₗ, map_smul, hq, smul_eq_mul, mul_one] at zero
  apply sub_eq_zero.mp
  rw [← map_sub, ← hw, LinearMap.map_smulₛₗ, zero, zero_smul]

end Framed

end SectionConjecture.LogBound.AbelianPanel
