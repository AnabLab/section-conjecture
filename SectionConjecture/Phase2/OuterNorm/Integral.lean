import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import SectionConjecture.Phase2.OuterNorm.Interpolation

/-!
# Polynomials over the relative algebraic closure of the residue field

The interpolation step gives integral coefficients. They remain integral
under the operations recovering the other variables of the norm identity,
in particular division by the monic polynomial of the remaining nodes.
-/

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable (k L : Type*) [Field k] [Field L] [Algebra k L]

/-- Polynomials whose coefficients are integral over the constants. -/
noncomputable def integralPolys : Subring L[X] :=
  liftsRing (integralClosure k L).val.toRingHom

variable {k L} {p D : L[X]} {a : L}

private theorem mem_iff_lifts :
    p ∈ integralPolys k L ↔ p ∈ lifts (integralClosure k L).val.toRingHom :=
  (lifts_iff_liftsRing _ _).symm

/-- Coefficient criterion for belonging to the subring. -/
theorem mem_integralPolys : p ∈ integralPolys k L ↔ ∀ n, IsIntegral k (p.coeff n) := by
  rw [mem_iff_lifts, lifts_iff_coeff_lifts]
  constructor
  · rintro h n
    obtain ⟨x, hx⟩ := h n
    rw [← hx]
    exact (mem_integralClosure_iff k L).mp x.property
  · exact fun h n ↦ ⟨⟨_, (mem_integralClosure_iff k L).mpr (h n)⟩, rfl⟩

/-- A linear factor at an integral point has integral coefficients. -/
theorem linear_mem (ha : IsIntegral k a) : X - C a ∈ integralPolys k L :=
  sub_mem (mem_iff_lifts.mpr (X_mem_lifts _))
    (mem_iff_lifts.mpr (C'_mem_lifts ⟨⟨a, (mem_integralClosure_iff k L).mpr ha⟩, rfl⟩))

/-- Evaluation at an integral element preserves integrality. -/
theorem eval_integral (hp : p ∈ integralPolys k L) (ha : IsIntegral k a) :
    IsIntegral k (p.eval a) := by
  obtain ⟨f, rfl⟩ := (mem_lifts _).mp (mem_iff_lifts.mp hp)
  let b : integralClosure k L := ⟨a, (mem_integralClosure_iff k L).mpr ha⟩
  let φ := (integralClosure k L).val.toRingHom
  change IsIntegral k ((f.map φ).eval (φ b))
  rw [eval_map_apply]
  exact (mem_integralClosure_iff k L).mp (f.eval b).property

/-- The derivative used at a simple zero still has integral coefficients. -/
theorem derivative_mem (hp : p ∈ integralPolys k L) : derivative p ∈ integralPolys k L := by
  obtain ⟨f, rfl⟩ := (mem_lifts _).mp (mem_iff_lifts.mp hp)
  exact mem_iff_lifts.mpr ((mem_lifts _).mpr ⟨_, (derivative_map f _).symm⟩)

/-- Recover a factor by division by a monic polynomial. -/
theorem of_monic_mul_mem (hD : D.Monic) (hd : D ∈ integralPolys k L)
    (hp : D * p ∈ integralPolys k L) : p ∈ integralPolys k L := by
  obtain ⟨f, hf⟩ := (mem_lifts _).mp (mem_iff_lifts.mp hp)
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_degree_eq_and_monic (mem_iff_lifts.mp hd) hD
  refine mem_iff_lifts.mpr ((mem_lifts _).mpr ⟨f /ₘ g, ?_⟩)
  rw [map_divByMonic _ hgm, hf, hg, mul_divByMonic_cancel_left _ hD]

end SectionConjecture.Phase2.OuterNorm
