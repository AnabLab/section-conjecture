import SectionConjecture.AbelianVarieties.Logarithm
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Standard smooth presentations of origin charts

For draft Theorem 7.5 (`thm:cutoff`, "The twists"), local constancy of point sections needs
divisibility of small local points. The analytic input is the inverse function theorem on a
chart, and its algebraic input is a submersive presentation near the origin.

An abelian variety is smooth (`smooth_of_grpObj`), so the coordinate ring of every chart is
smooth over `k` (`Chart.smooth`). Mathlib's local structure theorem for smooth algebras
(`Algebra.IsSmoothAt.exists_notMem_isStandardSmooth`) then gives `f` with `f(0) ≠ 0` and a
submersive presentation of the localization `O.R[1/f]` (`OriginChart.exists_submersive`).
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

/-- **The coordinate ring of a chart is smooth** (draft Theorem 7.5, `thm:cutoff`): an
abelian variety is a smooth group scheme. -/
theorem Chart.smooth (C : Chart G) : Algebra.Smooth k C.R := by
  have : GrpObj (Over.mk G.sch.hom) := G.group
  have : Smooth G.sch.hom := smooth_of_grpObj _
  have hs : Smooth (spec k C.R).hom := by
    rw [← C.inclusion.w]
    infer_instance
  exact RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hs)

/-- **A submersive presentation at the origin** (draft Theorem 7.5, `thm:cutoff`): some
`f` with `f(0) ≠ 0` has `O.R[1/f]` standard smooth over `k`. -/
theorem OriginChart.exists_submersive (O : OriginChart G) :
    ∃ f : O.R, O.origin f ≠ 0 ∧ ∃ (ι σ : Type) (_ : Finite σ), Finite ι ∧
      Nonempty (Algebra.SubmersivePresentation k (Localization.Away f) ι σ) := by
  have := O.toChart.smooth
  have hp : (RingHom.ker O.origin).IsPrime := RingHom.ker_isPrime _
  have : Algebra.IsSmoothAt k (RingHom.ker O.origin) := by
    have h : (⟨RingHom.ker O.origin, hp⟩ : PrimeSpectrum O.R) ∈ Algebra.smoothLocus k O.R := by
      rw [Algebra.smoothLocus_eq_univ]
      trivial
    exact h
  obtain ⟨f, hf, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k
    (RingHom.ker O.origin)
  exact ⟨f, fun h => hf (RingHom.mem_ker.mpr h), hstd.out⟩

end

end SectionConjecture.AV
