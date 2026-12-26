import SectionConjecture.LogBound.InverseChart.Unique
import SectionConjecture.AbelianVarieties.Points
import Mathlib.AlgebraicGeometry.Group.Smooth

/-!
# The inverse at the origin of the given abelian variety

Trperiod 779–795. Use smoothness of the group scheme on the
original affine chart, without changing its generators or open.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open SAV AV CategoryTheory AlgebraicGeometry

variable {k σ : Type} [Field k] {G : AbVar k} (O : OriginChart G) (u : σ → O.R)

/-- The affine coordinate ring of the given chart is smooth over the ground field. -/
theorem smooth : Algebra.Smooth k O.R := by
  have : GrpObj (Over.mk G.sch.hom) := inferInstanceAs (GrpObj G.sch)
  have : Smooth G.sch.hom := smooth_of_grpObj G.sch.hom
  have hs : Smooth (spec k O.R).hom := by
    rw [← O.inclusion.w]
    infer_instance
  exact RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hs)

/-- Select actual parameter slots and the unique inverse through the origin. -/
theorem at_origin [Finite σ] (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ b : Parameters O.origin u, ∃! f : O.R →ₐ[k] b.Series, b.IsInverse f := by
  have := smooth O
  obtain ⟨b⟩ := Parameters.exists_for O.origin u hu
  obtain ⟨f, hf⟩ := b.exists_inverse
  exact ⟨b, f, hf, fun _ hg => hg.unique hf⟩

end SectionConjecture.LogBound.InverseChart
