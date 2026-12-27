import SectionConjecture.LogBound.TorusCharts.GenericData
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Nonvanishing tests on all lifts

Trmark 95–109. Postcompose the chosen sections by any ring map,
including the map into the translated cover and evaluation at any
point of that cover. All generic identities survive. For a tested
polynomial, vanishing is equivalent to generic vanishing.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.GenericData.Reading

noncomputable section

open MvPolynomial

variable {R K Ω I B : Type} [CommRing R] [Field K] [Field Ω] [Algebra K Ω]
    {ρ : R →+* K} {x : I → Ω} [CommRing B] {base : R →+* B}
    {e : B →+* markingField K x} {tests : Set (MvPolynomial I R)}
    (v : Reading ρ x base e tests)

/-- The original reading, followed by the specified pullback. -/
def atMap {D : Type} [CommRing D] (ψ : B →+* D) : MvPolynomial I R →+* D :=
  ψ.comp (eval₂Hom base v.coord)

variable {D : Type} [CommRing D] (ψ : B →+* D)

theorem atMap_X (i : I) : v.atMap ψ (X i) = ψ (v.coord i) := by
  simp [atMap]

theorem atMap_C (r : R) : v.atMap ψ (C r) = ψ (base r) := by
  simp [atMap]

/-- A polynomial relation need not be in the list of tests. -/
theorem relation {f g : MvPolynomial I R} (h : generic ρ x f = generic ρ x g) :
    v.atMap ψ f = v.atMap ψ g := by
  apply congrArg ψ
  apply v.injective
  rw [v.correct, v.correct]
  apply Subtype.ext
  simpa only [valued_apply] using h

theorem vanishes {f : MvPolynomial I R} (h : generic ρ x f = 0) :
    v.atMap ψ f = 0 := by
  rw [← map_zero (v.atMap ψ)]
  exact v.relation ψ (h.trans (map_zero _).symm)

theorem invertible {f : MvPolynomial I R} (hf : f ∈ tests)
    (hne : generic ρ x f ≠ 0) : IsUnit (v.atMap ψ f) :=
  (v.unit f hf hne).map ψ

variable [Nontrivial D]

/-- The complete vanishing pattern of the chosen tests is preserved
without selecting a component of the translated cover. -/
theorem zero_iff {f : MvPolynomial I R} (hf : f ∈ tests) :
    v.atMap ψ f = 0 ↔ generic ρ x f = 0 :=
  ⟨fun h => Classical.byContradiction fun ne => (v.invertible ψ hf ne).ne_zero h, v.vanishes ψ⟩

/-- Apply to any chosen square submatrix of a rectangular frame. -/
theorem minor {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n (MvPolynomial I R)) (h : A.det ∈ tests) :
    ((v.atMap ψ).mapMatrix A).det = 0 ↔ ((generic ρ x).mapMatrix A).det = 0 := by
  rw [← RingHom.map_det, ← RingHom.map_det]
  exact v.zero_iff ψ h

/-- The leading exponent stays fixed. Only the one leading
coefficient needs a nonvanishing test, even for infinitely many
terms or fractional exponents. -/
theorem leading {Γ : Type} [Preorder Γ] (a : Γ → MvPolynomial I R) (i : Γ)
    (test : a i ∈ tests)
    (h : IsLeast {j | generic ρ x (a j) ≠ 0} i) :
    IsLeast {j | v.atMap ψ (a j) ≠ 0} i :=
  ⟨(v.invertible ψ test h.1).ne_zero, fun _ hj =>
    h.2 (fun eq => hj (v.vanishes ψ eq))⟩

/-- An inverse in the generic calculation can be used on the
whole cover. The chosen inverse works at every specialization. -/
theorem denominator {f : MvPolynomial I R} (hf : f ∈ tests) (h : generic ρ x f ≠ 0) :
    ∃ b : B, ∀ {A : Type} [CommRing A] (q : B →+* A),
      v.atMap q f * q b = 1 := by
  obtain ⟨u, hu⟩ := v.unit f hf h
  refine ⟨↑u⁻¹, fun q => ?_⟩
  rw [atMap, RingHom.comp_apply, ← hu, ← map_mul, Units.mul_inv, map_one]

/-- A rational section has a single regular representative that
can be chosen before the embedding or the lift. -/
theorem quotient (f : MvPolynomial I R) {g : MvPolynomial I R}
    (hg : g ∈ tests) (ng : generic ρ x g ≠ 0) :
    ∃ b : B, ∀ {A : Type} [Field A] (q : B →+* A),
      q b = v.atMap q f / v.atMap q g := by
  obtain ⟨u, hu⟩ := v.denominator hg ng
  refine ⟨eval₂Hom base v.coord f * u, fun q => ?_⟩
  rw [map_mul, eq_div_iff (v.invertible q hg ng).ne_zero, mul_assoc,
    mul_comm (q u), hu, mul_one]
  rfl

/-- Rational identities can be checked generically. Only the
two denominators require nonvanishing tests. -/
theorem quotient_eq {f g a b : MvPolynomial I R}
    (hg : g ∈ tests) (ng : generic ρ x g ≠ 0)
    (hb : b ∈ tests) (nb : generic ρ x b ≠ 0)
    (h : generic ρ x f / generic ρ x g = generic ρ x a / generic ρ x b)
    {A : Type} [Field A] (q : B →+* A) :
    v.atMap q f / v.atMap q g = v.atMap q a / v.atMap q b := by
  rw [div_eq_div_iff (v.invertible q hg ng).ne_zero (v.invertible q hb nb).ne_zero,
    ← map_mul, ← map_mul]
  apply v.relation q
  rw [map_mul, map_mul]
  exact (div_eq_div_iff ng nb).mp h

end
end SectionConjecture.LogBound.TorusCharts.GenericData.Reading
