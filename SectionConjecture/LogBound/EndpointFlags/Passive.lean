import SectionConjecture.LogBound.TorusCovariance.Parallel

/-!
# Adding the terminal modes to the matrix square

Theorem 19.1 (`thm:pair5`), part (2). Place both of the
fresh mode slots last as in the tapped presentation.
-/

namespace SectionConjecture.LogBound.EndpointFlags

noncomputable section
open Matrix TorusCovariance Equiv
open scoped Classical Kronecker
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- On a new passive register the input and output
permutations both act with the same identity factor. -/
theorem extra_modes (A B : GL X ℂ) (g f : Perm X)
    (h : A * matrix g = matrix f * B) :
    (A.val ⊗ₖ (1 : Matrix Y Y ℂ)) * (g.prodCongr (Equiv.refl Y)).pmat ℂ =
      (f.prodCongr (Equiv.refl Y)).pmat ℂ * (B.val ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have eq : A.val * g.pmat ℂ = f.pmat ℂ * B.val := congrArg Units.val h
  rw [Equiv.pmat_prodCongr, Equiv.pmat_prodCongr, Equiv.pmat_refl,
    ← mul_kronecker_mul, ← mul_kronecker_mul, eq]

end
end SectionConjecture.LogBound.EndpointFlags
