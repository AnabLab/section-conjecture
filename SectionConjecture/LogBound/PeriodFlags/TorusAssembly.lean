import SectionConjecture.LogBound.PeriodFlags.JetBuilt
import SectionConjecture.LogBound.PeriodFlags.KummerSum
import SectionConjecture.LogBound.PeriodFlags.PathRelations

/-!
# One boundary line for the prescribed Kummer logarithms

Trperiod 1035–1157, ordinary diagram step 7a. Quotient the direct sum
by the differences of path columns. The quotient retains every loop
coordinate, and all path coordinates map to the same boundary vector.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open KummerPanel

variable {H : Hall} {h : ℕ} {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}

/-- The same rational quotient matrix gives the Betti and de Rham
columns of each coordinate arrow. The kernel description holds for
every reference coordinate, independently of the one used to form it. -/
theorem torus_assembly (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)) :
    TorusAssembly hz := by
  intro hh
  let a : Fin h := ⟨0, hh⟩
  obtain ⟨X, _, incl⟩ := kummer_sum hz
  obtain ⟨f, hf, ker⟩ := path_relations hz a X incl
  have onto := (torus_boundary_kernel a).1
  obtain ⟨B, q, hq, hq', _⟩ := constant_panel_quotient f hf (torusTotal h) onto ker
  have boundary : CommonBoundary hz B := by
    refine ⟨?_, onto, fun i => (torus_boundary_kernel i).2⟩
    intro j
    obtain ⟨u, hβ, hdR⟩ := incl j
    have col : torusTotal h * u.β = torusColumn j := by
      ext i l
      simp only [Matrix.mul_apply, hβ, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq',
        torusTotal, Matrix.of_apply]
    refine ⟨q.comp u, ?_, ?_⟩
    · rw [Panel.Map.comp_β, hq, col]
    · rw [Panel.Map.comp_dR, hq', hdR, ← Matrix.map_mul, col]
  exact ⟨B, boundary, boundary.sound hh⟩

end SectionConjecture.LogBound.PeriodFlags
