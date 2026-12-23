import SectionConjecture.LogBound.Division.Compare
import SectionConjecture.LogBound.Equations.Slice

/-!
# Evaluating the equations at the centre of a jet

In the ambient algebra of Lemma 12.2 the given centre supplies the
reduction map to the residue field. When the equations vanish at
that centre the reduction descends to the quotient.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Division

open Equations.Jet Equations.Jet.Ambient

noncomputable section

namespace Evaluation

variable {ι τ : Type} (i : ℕ) (c : ι → ℂ) (g : τ → MvPolynomial ι ℂ)

/-- The constant term of a displacement. -/
theorem constant_delta (j : ι) : constant ι i (delta ℂ ι (i + 1) j) = 0 := by
  change aeval (0 : ι → ℂ) (X j : MvPolynomial ι ℂ) = 0
  rw [aeval_X]
  rfl

/-- Reduction modulo the displacement ideal. -/
def centre (ι : Type) (i : ℕ) : Centre ℂ (Space ℂ ι (i + 1)) (origin ℂ ι (i + 1)) where
  eval := constant ι i
  reduce := by
    let I := origin ℂ ι (i + 1)
    let q := Ideal.Quotient.mkₐ ℂ I
    have he : q = (Algebra.ofId ℂ _).comp (constant ι i) := by
      apply AlgHom.ext_of_adjoin_eq_top (generators ℂ ι (i + 1))
      rintro _ ⟨j, rfl⟩
      rw [AlgHom.comp_apply, constant_delta, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (member ℂ ι _ j)
    intro z
    apply Ideal.Quotient.eq.mp
    change q z = q (algebraMap ℂ _ _)
    rw [AlgHom.commutes, he]
    rfl

/-- Evaluating the Taylor expansion at zero gives evaluation at c. -/
theorem eval (p : MvPolynomial ι ℂ) :
    constant ι i (Ambient.taylor (i + 1) c p) = aeval c p := by
  have he : constant ι i ∘ coord (i + 1) c = c := by
    funext j
    rw [Function.comp_apply, coord, map_add, constant_delta, zero_add, AlgHom.commutes]
    rfl
  rw [Ambient.taylor, comp_aeval_apply]
  exact congrArg (fun z => aeval z p) he

/-- The unmultiplied equations in the ambient space. -/
abbrev rows := Ambient.taylor (i + 1) c ∘ g

/-- The truncated local ring after imposing the equations. -/
abbrev Ring := Pullback.ring (rows i c g)

/-- The map imposing the equations. -/
abbrev project := Pullback.quotient ℂ (rows i c g)

/-- The original coordinates in the truncated local ring. -/
def input := project i c g ∘ coord (i + 1) c

variable {c g} (hg : ∀ j, aeval c (g j) = 0)

/-- Constant coefficient after imposing the equations. -/
def residue (hg : ∀ j, aeval c (g j) = 0) : Ring i c g →ₐ[ℂ] ℂ := by
  have hk : Ideal.span (Set.range (rows i c g)) ≤ RingHom.ker (constant ι i) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact (eval i c (g j)).trans (hg j)
  exact Ideal.Quotient.liftₐ _ (constant ι i) (fun _ hx => hk hx)

theorem residue_project (z) : residue i hg (project i c g z) = constant ι i z := rfl

theorem residue_input : residue i hg ∘ input i c g = c := by
  funext j
  rw [input, Function.comp_apply, Function.comp_apply, residue_project, coord, map_add,
    constant_delta, zero_add, AlgHom.commutes]
  rfl

/-- Every source equation holds at the tautological point. -/
theorem holds (j : τ) : aeval (input i c g) (g j) = 0 := by
  rw [input, Function.comp_def, ← comp_aeval_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))

end Evaluation

end
end SectionConjecture.LogBound.Division
