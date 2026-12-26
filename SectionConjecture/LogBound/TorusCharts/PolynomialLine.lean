import SectionConjecture.LogBound.TorusCharts.GenericTests
import SectionConjecture.LogBound.MarkedCharts.LineTests

/-!
# The central punctured line from polynomial tests

In the construction of trperiod 1129–1155, trmark 95–119, choose the
polynomials before the marking field. The generic values are read in
the ambient algebraic extension. A reading of all blocks at once
recovers each line on the very same spread.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems MvPolynomial

/-- In particular this applies to renaming the variables of a block
inside the common index of the marking spread. -/
theorem MarkedCharts.lineTests_image {A B : Type} [CommRing A] [CommRing B] [DecidableEq B]
    (f : A →+* B) (P : Finset A) (a : A) :
    lineTests (P.image f) (f a) ⊆ f '' lineTests P a := by
  have pull {z} (h : z ∈ insert (f a) (↑(P.image f) : Set B)) :
      ∃ x ∈ insert a (P : Set A), f x = z := by
    rcases h with rfl | h
    · exact ⟨a, .inl rfl, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact ⟨x, .inr hx, rfl⟩
  rintro z (hz | ⟨x, hx, y, hy, hn, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := pull hz
    exact ⟨x, .inl hx, rfl⟩
  · obtain ⟨x, hx0, rfl⟩ := pull hx
    obtain ⟨y, hy0, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x - y, .inr ⟨x, hx0, y, hy0, fun h => hn (congrArg f h), rfl⟩, map_sub f _ _⟩

namespace TorusCharts.GenericData.Reading

open MarkedCharts

variable {R K Ω I B : Type} [CommRing R] [Field K] [Field Ω] [Algebra K Ω]
    {ρ : R →+* K} {x : I → Ω} [CommRing B] {base : R →+* B}
    {e : B →+* markingField K x} {tests : Set (MvPolynomial I R)}
    (v : Reading ρ x base e tests)

/-- The embedding into the ambient extension, through the common marking field. -/
def ambient (e : B →+* markingField K x) : B →+* Ω :=
  (markingField K x).val.toRingHom.comp e

include v in
theorem ambient_injective : Function.Injective (ambient e) :=
  (markingField K x).val.injective.comp v.injective

theorem ambient_eval (p : MvPolynomial I R) :
    ambient e (eval₂Hom base v.coord p) = generic ρ x p := by
  rw [ambient, RingHom.comp_apply, v.correct]
  exact valued_apply ρ x p

variable (P : Finset (MvPolynomial I R)) (a : MvPolynomial I R)
  (ha : generic ρ x a ∉ generic ρ x '' (P : Set (MvPolynomial I R)))
  (sub : lineTests P a ⊆ tests)

open scoped Classical in
/-- Evaluate the actual section polynomials of one block. -/
def line : PuncturedLineData B where
  holes := P.image (eval₂Hom base v.coord)
  aux := eval₂Hom base v.coord a
  sep := by
    intro i hi j hj hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    rw [← map_sub]
    refine v.unit _ (sub (.inr ⟨p, .inr hp, r, hr, ?_, rfl⟩)) ?_
    · exact fun h => hn (congrArg _ h)
    · rw [map_sub, sub_ne_zero]
      exact fun h => hn (v.relation (RingHom.id B) h)
  clear := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    have hn : generic ρ x a ≠ generic ρ x p := fun h => ha ⟨p, hp, h.symm⟩
    rw [← map_sub]
    refine v.unit _ (sub (.inr ⟨a, .inl rfl, p, hp, fun h => hn (congrArg _ h), rfl⟩)) ?_
    rwa [map_sub, sub_ne_zero]

theorem line_holes :
    ambient e '' ((v.line P a ha sub).holes : Set B) =
      generic ρ x '' (P : Set (MvPolynomial I R)) := by
  classical
  change ambient e '' (↑(P.image (eval₂Hom base v.coord)) : Set B) = _
  rw [Finset.coe_image, Set.image_image]
  simp only [v.ambient_eval]

theorem line_aux : ambient e (v.line P a ha sub).aux = generic ρ x a :=
  v.ambient_eval _

theorem line_mem {p : MvPolynomial I R} (hp : p ∈ P) :
    eval₂Hom base v.coord p ∈ (v.line P a ha sub).holes := by
  classical
  exact Finset.mem_image.mpr ⟨p, hp, rfl⟩

/-- An ordinary fixed endpoint stays clear of every moving puncture on
the whole spread once its nonzero differences are included as tests. -/
theorem line_clear (z : MvPolynomial I R)
    (hz : generic ρ x z ∉ generic ρ x '' (P : Set (MvPolynomial I R)))
    (ht : ∀ i ∈ P, z - i ∈ tests) :
    ∀ y ∈ (v.line P a ha sub).holes, IsUnit (eval₂Hom base v.coord z - y) := by
  classical
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  rw [← map_sub]
  apply v.unit _ (ht i hi)
  rw [map_sub, sub_ne_zero]
  exact fun h => hz ⟨i, hi, h.symm⟩

end TorusCharts.GenericData.Reading
end SectionConjecture.LogBound
