import OAI.NumberTheory.Transcendence.Henselian.SmoothAlgebra
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Approximation of maps to a henselian local ring

The proof of the Stacks Project, Lemma 58.9.1 (Tag 0A48), needs to preserve the closed
fibre when descending a finite étale cover from a completion. This is why approximation
modulo the maximal ideal suffices.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open IsLocalRing

/-- **Standard result.** Artin approximation on a pointed étale neighbourhood modulo the
maximal ideal (needs further decomposition).

By the Stacks Project, Tag 07PX, a localization of a finitely generated ℤ-algebra is a
G-ring. Since `R` is Noetherian, `B` has a finite presentation. Apply Theorem 16.13.2
(Tag 07QZ) with `N = 1` to the polynomial relations satisfied by the images of its generators
under `p`. The solution defines `q`, and the residue point `ε` recovers their reductions.

This is the approximation input to Tag 0A48 for manuscript §5, `splitglobal.tex` lines 103–108.
Searched this project, Mathlib, TauCeti, `pi1` and openai/math. The latter's
`OAI.PD4Tensor.Spreading.polynomial_artin` treats power series over a characteristic-zero
field and does not cover general local rings essentially of finite type over ℤ. -/
theorem exists_etale_approximation {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra.EssFiniteType ℤ R] {B : Type} [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] (p : B →ₐ[R] AdicCompletion (maximalIdeal R) R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (q : B →ₐ[R] S) (ε : S →ₐ[R] R ⧸ maximalIdeal R),
      ε.comp q = (AdicCompletion.evalOneₐ (maximalIdeal R)).comp p := by
  sorry

/-- For the descent of covers in manuscript §5 (`splitglobal.tex` lines 103–108, Tag 0A48),
a local map to a henselian ring extends to each finitely generated subalgebra of the
completion with the prescribed reduction on the residue field. -/
theorem exists_approximation_of_henselian {R A : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra.EssFiniteType ℤ R] [CommRing A] [HenselianLocalRing A]
    (φ : R →+* A) [IsLocalHom φ] (B : Subalgebra R (AdicCompletion (maximalIdeal R) R))
    (hB : B.FG) :
    ∃ ψ : B →+* A, ψ.comp (algebraMap R B) = φ ∧ (residue A).comp ψ =
      ((ResidueField.map φ).comp (AdicCompletion.evalOneₐ (maximalIdeal R)).toRingHom).comp
        B.val.toRingHom := by
  have : Algebra.FiniteType R B := B.fg_iff_finiteType.mp hB
  obtain ⟨S, _, _, _, q, ε, hq⟩ := exists_etale_approximation B.val
  let := φ.toAlgebra
  let φ₀ : R ⧸ maximalIdeal R →ₐ[R] A ⧸ maximalIdeal A :=
    { toRingHom := ResidueField.map φ
      commutes' := ResidueField.map_residue φ }
  obtain ⟨g, hg⟩ := OAI.NumberTheory.Transcendence.Henselian.smooth_lift
    (maximalIdeal A) (φ₀.comp ε)
  refine ⟨(g.comp q).toRingHom, RingHom.ext (g.comp q).commutes, RingHom.ext fun b => ?_⟩
  exact (hg (q b)).trans (congrArg φ₀ (DFunLike.congr_fun hq b))

end SectionConjecture.Standard.CoverSpecialization
