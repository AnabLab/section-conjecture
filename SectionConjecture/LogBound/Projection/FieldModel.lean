import SectionConjecture.LogBound.Projection.Selection
import SectionConjecture.LogBound.Projection.TateCuts
import SectionConjecture.LogBound.Kummer.FixedImage

/-!
# Fixed number field models in Proposition 11.1 (`prop:kummer2`)

The field used to invoke the fixed theorems can be enlarged before
approximation. Work over a field of definition of the variety, all
its geometric endomorphisms and all its four-torsion. The point
isomorphism is recorded on the actual ambient algebraically closed field.
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.LogBound.Projection

open AV Kummer Kummer.Two Counterexample.Coordinates

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G A : AbVar k}

/-- A number field form with the four-torsion rational. The ring
isomorphism records descent of the geometric endomorphisms. -/
structure Form (A : AbVar k) (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)] where
  target : Projector A p
  injective : Function.Injective target.point
  dimension : A.dim = (target.a : WithBot ℕ∞)
  change : ring A ℂ_[p] ≃+* ring target.A ℂ_[p]
  compat : ∀ (φ : ring A ℂ_[p]) x, (change φ).val (target.point x) = target.point (φ.val x)
  four : ∀ (σ : ℂ_[p] ≃ₐ[target.F] ℂ_[p]) (x : target.A.Point ℂ_[p]),
    (4 : ℕ) • x = 0 → target.A.map σ.toAlgHom x = x

section Endos

variable {F L : Type} [Field F] [Field L] [Algebra F L] {B : AbVar F}

theorem represented_commutes {φ : B.Point L →+ B.Point L} (hφ : Represented φ)
    (σ : L ≃ₐ[F] L) (x : B.Point L) :
    B.map σ.toAlgHom (φ x) = φ (B.map σ.toAlgHom x) := by
  obtain ⟨g, hg⟩ := hφ
  apply Additive.toMul.injective
  rw [hg]
  change specMap σ.toAlgHom ≫ Additive.toMul (φ x) =
    (specMap σ.toAlgHom ≫ Additive.toMul x) ≫ g
  rw [hg, Category.assoc]

def integral (B : AbVar F) (L : Type) [Field L] [Algebra F L] :
    Order (absolute (K := L) B) where
  lattice := endos B L
  defined _ hf := represented_commutes hf

end Endos

namespace Form

variable (M : Form A p)

/-- Proposition 11.1 (`prop:kummer2`), transfer of the finite
idempotents through the integral ring isomorphism. Use the inverse
isomorphism on each map and apply injectivity to the identities. -/
theorem cuts (h : HasCuts (ring M.target.A ℂ_[p])) : HasCuts (ring A ℂ_[p]) := by
  obtain ⟨n, f, N, hf, hc⟩ := h
  refine ⟨n, fun i => M.change.symm (f i), N, fun i => ⟨(hf i).1, ?_, ?_⟩, fun x hx => ?_⟩
  · exact (map_ne_zero_iff _ M.change.symm.injective).mpr (hf i).2.1
  · rw [← map_mul, (hf i).2.2, map_nsmul]
  · obtain ⟨i, u, m, hm, h⟩ := hc (M.change x)
      ((map_ne_zero_iff _ M.change.injective).mpr hx)
    refine ⟨i, M.change.symm u, m, hm, M.change.injective ?_⟩
    simpa using h

/-- Proposition 11.1 (`prop:kummer2`), injectivity of evaluation on
the number field order follows from generation over the geometric
base. Use `M.change.symm` and `M.compat`. -/
theorem faithful {x : A.Point ℂ_[p]} (hx : Generates x) :
    (integral M.target.A ℂ_[p]).Faithful (M.target.point x) := by
  intro φ hφ m hm h
  have he := hx (M.change.symm ⟨φ, hφ⟩) m hm (M.injective ?_)
  · have h0 := (map_eq_zero_iff _ M.change.symm.injective).mp he
    exact congrArg Subtype.val h0
  · rw [map_nsmul, ← M.compat, RingEquiv.apply_symm_apply, map_zero]
    exact h

/-- Precompose the arithmetic realization with a geometric quotient. -/
def compose (q : Map G A ℂ_[p]) : Projector G p where
  F := M.target.F
  A := M.target.A
  a := M.target.a
  dim := M.target.dim
  incl := M.target.incl
  compatible := M.target.compatible
  morphism := q.algebraic.choose.left ≫ M.target.morphism
  «over» := by rw [Category.assoc, M.target.over, ← Category.assoc, Over.w]
  point := M.target.point.comp q.point
  surj := M.target.surj.comp q.onto
  interp x := by
    rw [AddMonoidHom.comp_apply, M.target.interp, q.algebraic.choose_spec]
    exact Category.assoc _ _ _

end Form
end
end SectionConjecture.LogBound.Projection
