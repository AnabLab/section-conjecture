/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.AffineForms
import SectionConjecture.Ported.OAI.PlotDifferential

/-! # Integrals on the two plane charts

On a smooth affine equation F(x,y) = 0 put p = F_y and q = -F_x.
The two fractions dx/p and dy/q represent one differential. Along a
parametrized path switch to the second fraction whenever p vanishes.
No condition on the time spent at a branch point is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Analytic Geo LogFam PlotDifferential

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- The relation p dy = q dx and a Bézout identity give a regular
representative, unique even at the zeros of either partial derivative. -/
theorem plane_generator {p q : R} (cop : IsCoprime p q)
    {dx dy : M} (rel : p • dy = q • dx) :
    ∃! w : M, dx = p • w ∧ dy = q • w := by
  obtain ⟨a, b, h⟩ := cop
  refine ⟨a • dx + b • dy, ⟨?_, ?_⟩, ?_⟩
  · rw [smul_add, smul_comm p a, smul_comm p b, rel, ← mul_smul, ← mul_smul,
      ← add_smul, h, one_smul]
  · rw [smul_add, smul_comm q b, smul_comm q a, ← rel, ← mul_smul, ← mul_smul,
      ← add_smul, h, one_smul]
  · rintro y ⟨rfl, rfl⟩
    rw [← mul_smul, ← mul_smul, ← add_smul, h, one_smul]

variable {Y : SchFT ℂ}

/-- A pointwise formula, including on a path which stops at ramification. -/
def chartDensity (f : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))) (x y p q A : Γ(Y.X, ⊤))
    (t : ℝ) : ℂ := by
  classical
  exact (f t).val.evalΓ A *
    if (f t).val.evalΓ p = 0 then
      deriv (fun u => (f u).val.evalΓ y) t / (f t).val.evalΓ q
    else deriv (fun u => (f u).val.evalΓ x) t / (f t).val.evalΓ p

theorem density_on_charts {f : ℝ → Y.pt (Sp.pt (RingHom.id ℂ))} {t : ℝ}
    (hf : SmoothAt f t) (x y p q A : Γ(Y.X, ⊤)) (cop : IsCoprime p q)
    (w : (rd (Sp.adj Y.π)).cdga.Piece 1)
    (hx : (rd (Sp.adj Y.π)).dx₁ x = p • w)
    (hy : (rd (Sp.adj Y.π)).dx₁ y = q • w) :
    density f t (A • w) = chartDensity f x y p q A t := by
  classical
  rw [density_smul hf, chartDensity]
  congr 1
  split
  next h =>
    have hq : (f t).val.evalΓ q ≠ 0 := by
      intro e
      obtain ⟨a, b, hab⟩ := cop
      have u := congrArg (f t).val.evalΓ hab
      simp [e, h] at u
    rw [← density_diff hf, hy, density_smul hf, mul_div_cancel_left₀ _ hq]
  next h =>
    rw [← density_diff hf, hx, density_smul hf, mul_div_cancel_left₀ _ h]

variable {n : Type} [DecidableEq n] {H : Hall} {X U : Cell (SchFT H.A)}
  {j : U ⟶ X} {m : Marking H n X 1} {a : n → U.HN 1}
  {C : Cycles j m} {s : H.Mark} {k : n}

/-- Read the integral on the very same fibre and plot used in the comparison. -/
theorem value_on_charts (F : Fibre j m C s) (r : FormAt j m a C F k) (i : n)
    (x y p q A : Γ(F.Y.X, ⊤)) (cop : IsCoprime p q)
    (w : (rd (Sp.adj F.Y.π)).cdga.Piece 1)
    (hx : (rd (Sp.adj F.Y.π)).dx₁ x = p • w)
    (hy : (rd (Sp.adj F.Y.π)).dx₁ y = q • w)
    (hw : r.ω = (toNΓ F.Y).f 1 (A • w)) :
    value j m a C F r i =
      ∫ t in (0 : ℝ)..1, chartDensity (F.path i) x y p q A t := by
  rw [value, hw]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact density_on_charts (F.hs i ht) x y p q A cop w hx hy

end SectionConjecture.LogBound.PlaneTest
