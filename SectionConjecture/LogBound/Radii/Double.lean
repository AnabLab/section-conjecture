import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import Mathlib.RingTheory.Etale.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Unimodular
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# A unit equation for a double cover

Lemma C.1 (`lem:onedisk`), closed disk step. We need a single
generator on the entire disk, including the value at its centre.
The algebra may be split. Ring maps with prescribed restriction let
us use the same presentation for evaluation and for restriction.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

variable {A B T : Type} [CommRing A] [CommRing B] [CommRing T] [Algebra A B]

/-- A point of the cover above a specified base map. -/
def Over (r : A →+* T) (g : B →+* T) : Prop :=
  ∀ a, g (algebraMap A B a) = r a

/-- A presentation by one square root, expressed by its universal property. -/
def SquarePresentation (f : A) (y : B) : Prop :=
  y ^ 2 = algebraMap A B f ∧
  ∀ (S : Type) [CommRing S] (r : A →+* S) (z : S), z ^ 2 = r f →
    ∃! g : B →+* S, Over r g ∧ g y = z

open QuadraticAlgebra

/-- Complete `1` to a basis and read the multiplication law in this basis. -/
private theorem exists_quadratic_equiv [Nontrivial A] [Module.Free A B]
    (rank : Module.finrank A B = 2) :
    ∃ a b : A, Nonempty (QuadraticAlgebra A a b ≃ₐ[A] B) := by
  have : Nontrivial B := Module.nontrivial_of_finrank_eq_succ rank
  obtain ⟨e, he⟩ := Module.IsUnimodular.exists_basis_zero_eq rank Module.Free.isUnimodular_one
  have decomp (x : B) : e.repr x 0 • 1 + e.repr x 1 • e 1 = x := by
    simpa only [Fin.sum_univ_two, he] using e.sum_repr x
  let a := e.repr (e 1 * e 1) 0
  let b := e.repr (e 1 * e 1) 1
  have h : e 1 * e 1 = a • 1 + b • e 1 := (decomp _).symm
  refine ⟨a, b, ⟨AlgEquiv.ofBijective (QuadraticAlgebra.lift ⟨e 1, h⟩) ⟨?_, ?_⟩⟩⟩
  · rw [lift_injective_iff]
    have hb : ![(1 : B), e 1] = ⇑e := by
      funext i
      fin_cases i <;> simp [he]
    rw [hb]
    exact e.linearIndependent
  · intro x
    exact ⟨⟨e.repr x 0, e.repr x 1⟩, decomp x⟩

/-- For the equation `ω² = f`, the trace pairing in the standard basis has
diagonal entries `2` and `2f`. -/
private theorem isUnit_of_etale_square (f : A) [Algebra.Etale A (QuadraticAlgebra A f 0)] :
    IsUnit f := by
  have hd := OAI.NumberTheory.Transcendence.EtaleTrace.isUnit_discr (basis f 0)
  have he : Algebra.discr A (basis f 0) = 4 * f := by
    simp [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace (basis f 0),
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul]
    ring
  rw [he] at hd
  exact isUnit_of_mul_isUnit_right hd

/-- Transport the universal property of a quadratic algebra to the cover.
The target ring can carry any prescribed map from the base. -/
private theorem squarePresentation_of_equiv (f : A) (e : QuadraticAlgebra A f 0 ≃ₐ[A] B) :
    SquarePresentation f (e ω) := by
  constructor
  · rw [← map_pow, omega_pow_two_eq_add, zero_smul, add_zero,
      ← Algebra.algebraMap_eq_smul_one, e.commutes]
  intro S _ r z hz
  let := r.toAlgebra
  have h : z * z = f • (1 : S) + (0 : A) • z := by
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, ← sq]
    exact hz
  let q : QuadraticAlgebra A f 0 →ₐ[A] S := QuadraticAlgebra.lift ⟨z, h⟩
  have hq : q ω = z := by simp [q]
  refine ⟨(q.comp e.symm.toAlgHom).toRingHom, ⟨fun a => (q.comp e.symm.toAlgHom).commutes a,
    ?_⟩, ?_⟩
  · change q (e.symm (e ω)) = z
    rw [e.symm_apply_apply, hq]
  · rintro g ⟨hg, hy⟩
    let g' : B →ₐ[A] S := ⟨g, hg⟩
    have hg' : g'.comp e.toAlgHom = q := algHom_ext (hy.trans hq.symm)
    apply RingHom.ext
    intro x
    change g' x = q (e.symm x)
    rw [← hg', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.apply_symm_apply]

/-- Lemma C.1 (`lem:onedisk`), the Kummer equation of a double cover
over a principal ideal domain with 2 invertible. One can take a basis
of the trace-zero summand. Étaleness makes its square a unit. -/
theorem double_cover [IsDomain A] [IsPrincipalIdealRing A] (h₂ : IsUnit (2 : A))
    [Module.Finite A B] [Module.Free A B] [Algebra.Etale A B]
    (rank : Module.finrank A B = 2) :
    ∃ f : A, IsUnit f ∧ ∃ y : B, SquarePresentation f y := by
  obtain ⟨a, b, ⟨e⟩⟩ := exists_quadratic_equiv rank
  -- The new generator 2ω − b has square b² + 4a.
  let f := b ^ 2 + 4 * a
  let d : QuadraticAlgebra A f 0 ≃ₐ[A] B :=
    (changeGeneratorEquiv a b h₂.unit (-b) (by simp [f]; ring) (by simp)).trans e
  have : Algebra.Etale A (QuadraticAlgebra A f 0) := Algebra.Etale.of_equiv d.symm
  exact ⟨f, isUnit_of_etale_square f, d ω, squarePresentation_of_equiv f d⟩

end
end SectionConjecture.LogBound.Radii
