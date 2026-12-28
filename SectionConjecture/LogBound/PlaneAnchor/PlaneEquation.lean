import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen

/-!
# The plane family in the coordinates of the labelled projection

Use all homogeneous monomials of degree `d` for both the pencil and the smooth
coefficient space. In the coordinates of `JoiningSection.Nodes.coords_rep`,
the vector is `![y, z, x]` and the joining line has equation `y = 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink

/-- The same indices label the free coefficients and the universal polynomial. -/
abbrev Terms (d : ℕ) := {m : Fin 3 →₀ ℕ // m.degree = d}

instance termsFintype (d : ℕ) : Fintype (Terms d) :=
  (Finsupp.finite_of_degree_eq d (σ := Fin 3)).fintype

variable {d : ℕ} {R : Type} [CommRing R] (a : Terms d → R)

/-- Form the homogeneous equation with the given coefficient vector. -/
def form : MvPolynomial (Fin 3) R := ∑ m, monomial m.val (a m)

/-- The monomials in the universal indexing all have the same degree. -/
theorem homogeneous : (form a).IsHomogeneous d := by
  exact IsHomogeneous.sum _ _ _ fun m _ => isHomogeneous_monomial (a m) m.property

/-- Read back all coefficients of a homogeneous form on that same index set. -/
theorem form_coeff {F : MvPolynomial (Fin 3) R} (h : F.IsHomogeneous d) :
    form (fun m : Terms d => F.coeff m.val) = F := by
  classical
  apply MvPolynomial.ext
  intro i
  rw [form, coeff_sum]
  by_cases hi : i.degree = d
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Terms d)]
    · simp
    · intro j _ hne
      exact (coeff_monomial ..).trans (ite_eq_right (fun h => hne (Subtype.ext h)))
    · simp
  · rw [h.coeff_eq_zero hi]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial, ite_eq_right (show j.val ≠ i from
      fun hji => hi (hji ▸ j.property))]

/-- The relative projective curve cut out by the one homogeneous equation. -/
def model : PSpace.Embedded (Sp R) (Fin 3) :=
  (PSpace.Embedded.exists_equations (fun _ : Unit => form a)
    (fun _ => ⟨d, homogeneous a⟩)).choose

/-- Point criterion over arbitrary coefficient rings in homogeneous coordinates. -/
theorem point_iff {K : Type} [CommRing K] (s : (Sp R).pt K)
    {y : (PSpace (Fin 3)).pt K} {v : Fin 3 → K} (h : PSpace.Rep y v) :
    y ∈ (model a).image s ↔ eval₂ s.toRingHom v (form a) = 0 :=
  ((PSpace.Embedded.exists_equations (fun _ : Unit => form a)
    (fun _ => ⟨d, homogeneous a⟩)).choose_spec s h).trans ⟨fun e => e (), fun e _ => e⟩

/-- Specialization acts entrywise on the coefficients. -/
theorem map_form {B : Type} [CommRing B] (f : R →+* B) :
    MvPolynomial.map f (form a) = form (f ∘ a) := by
  simp [form, map_monomial]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (A : Plain E (Terms d))

/-- The universal family over the chosen principal open of forms. -/
abbrev universal : SchFT A.H.A := (model A.X).sft

/-- The family and the rotations read the very same complex coefficients. -/
theorem mem_fibre (s : A.H.Pt) {y : (PSpace (Fin 3)).pt ℂ} {v : Fin 3 → ℂ}
    (h : PSpace.Rep y v) :
    y ∈ (model A.X).image (A.H.seat s) ↔ eval v (form (A.coord s)) = 0 := by
  rw [point_iff A.X _ h]
  change eval₂ (Sp.pt s.toRingHom).toRingHom v (form A.X) = 0 ↔ _
  rw [Sp.toRingHom_pt, eval₂_eq_eval_map, map_form]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
