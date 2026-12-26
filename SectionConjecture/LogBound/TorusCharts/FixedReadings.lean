import SectionConjecture.LogBound.TorusCharts.PolynomialLine
import SectionConjecture.LogBound.TorusCharts.ListedHoles

/-!
# The fixed vertex tests on the generic reading

Trmark 175–186. Ordinary endpoints need the indicated nonvanishing
tests before spreading. The cusp endpoint needs its identity with
the named cusp and the line tests alone.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre.Paths

open AV Vertical MvPolynomial MarkedCharts GenericData

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} (D : B.Paths J I H)
  {R F Ω A : Type} [CommRing R] [Field F] [Field Ω] [Algebra F Ω]
  {ρ : R →+* F} {x : A → Ω} {base : R →+* B.ring}
  {e : B.ring →+* markingField F x} {tests : Set (MvPolynomial A R)}
  (v : GenericData.Reading ρ x base e tests)

/-- The endpoint condition for `translate_line` follows from the same
reading, for every lift of the given torsion point. -/
theorem fixedClear_of_reading (P : Finset (MvPolynomial A R)) (a c : MvPolynomial A R)
    (ha : generic ρ x a ∉ generic ρ x '' (P : Set (MvPolynomial A R)))
    (sub : lineTests P a ⊆ tests) (hc : c ∈ P) (w : J → MvPolynomial A R)
    (h₀ : ∀ z : B.Fibre, ∀ j ∉ D.move, v.atMap z.toRingHom (w j) = D.fixed z j)
    (hw : ∀ j ∉ D.move, generic ρ x (w j) = generic ρ x c ∨
      (generic ρ x (w j) ∉ generic ρ x '' (P : Set (MvPolynomial A R)) ∧
        ∀ i ∈ P, w j - i ∈ tests)) :
    D.FixedClear (v.line P a ha sub) (eval₂Hom base v.coord c)
      (fun j => eval₂Hom base v.coord (w j)) := by
  refine D.fixedClear_of_units _ _ _ (v.line_mem P a ha sub hc) h₀ fun j hj => ?_
  rcases hw j hj with h | ⟨h, ht⟩
  · exact .inl (v.relation (RingHom.id _) h)
  · exact .inr (v.line_clear P a ha sub _ h ht)

end SectionConjecture.LogBound.TorusCharts.Centre.Paths
