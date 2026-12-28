import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Polar
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic

/-!
# Pulling the Poincaré bundle back along an isogeny

For an isogeny `u : B ⟶ D` to the dual of `A`, the Euler characteristic of
`(1 × u)^*P ⊗ p₂^*M` on `A × B` is `(-1) ^ A.dim * u.degree` for every line bundle `M` on `B`.
The degree is the length of the scheme-theoretic kernel, even when it is nonreduced.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace SectionConjecture.Standard.Rosati

variable {k : Type} [Field k] [IsAlgClosed k] {A B D : AGp (Sp k)}
  {P : AGp.Bi A D} {u : B ⟶ D}

/-- **Standard result.** Cohomology of the Poincaré bundle pulled back along an isogeny
and twisted by a line bundle from the base. See van der Geer–Moonen, *Abelian Varieties*,
Chapter IX, Theorem (9.1) and the proof of Theorem (9.11), equations (8)–(10).
This gives the isogeny calculation in the polarization degree formula used for Rosati
positivity in §2, `lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture*
(24 September 2026).

The derived pushforward of `P` to `D` is the length-one skyscraper at zero in degree
`A.dim`. Flat base change along `u` gives the structure sheaf of the full kernel in that
degree. The projection formula tensors it with the restriction of `M`. Since the kernel
is finite, Leray leaves only the space of sections of this restriction in degree `A.dim`.
This space has dimension `u.degree` since an invertible module over each local Artin
factor is free of rank one.

Searched Mathlib, TauCeti, Stacks, openai/math and this project. In openai/math,
`AbelianModuli.HilbertConstruction.Poincare.FiniteFlatGlobalCohomology` and
`FiniteFlatTopDimension` use coefficient cohomology with polarized full level data in
positive dimension and omit the twist by `M`. This needs further decomposition. -/
theorem h_poincare_isogeny (hP : AGp.IsDual A D P) (hB : B.AbVar) (hu : AGp.Isogeny u)
    (M : B.alg.X.Line) (n : ℕ) :
    (P.pull (𝟙 A) u + (AGp.snd A B).alg.hom.picMap (B.alg.X.pic M)).rep.toMod.h
      (A.prod B).alg.π n = if n = A.dim then u.degree else 0 := by
  sorry

/-- The twisted Poincaré bundle contributes only in degree `A.dim` to the Euler
characteristic in van der Geer–Moonen, *Abelian Varieties*, proof of (9.11). -/
theorem euler_poincare_isogeny (hP : AGp.IsDual A D P) (hB : B.AbVar) (hu : AGp.Isogeny u)
    (M : B.alg.X.Line) :
    (P.pull (𝟙 A) u + (AGp.snd A B).alg.hom.picMap (B.alg.X.pic M)).euler
      (A.prod B).alg.π = (-1 : ℤ) ^ A.dim * (u.degree : ℤ) := by
  unfold Scheme.Pic.euler LineBundle.euler ModSh.euler
  rw [finsum_eq_single _ A.dim]
  · rw [h_poincare_isogeny hP hB hu M, ite_eq_left rfl]
  · intro n hn
    rw [h_poincare_isogeny hP hB hu M, ite_eq_right hn, Nat.cast_zero, mul_zero]

end SectionConjecture.Standard.Rosati
