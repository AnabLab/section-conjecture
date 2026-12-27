import SectionConjecture.LogBound.SeedCategory.DetectorOpen

/-!
# Marked returns on the common detector open

Trmark 95–111. A return over the source restricts whenever
its target is in the open. Its source then belongs to it too.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs.DetectorOn

open Matrix
open scoped Classical
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Period

variable [Tangent.Current]
variable {A : Hall} {I : Type} [Fintype I] (x : A.Mark) (B : I → DetectorOn A)

abbrev RingAt := Localization.Away (product x B)

abbrev Return := {v : EmbeddingReturn A // IsUnit (A.eval v.y (product x B))}

def baseAt : A.A →+* RingAt x B := algebraMap _ _

theorem unitAt : IsUnit (baseAt x B (product x B)) :=
  IsLocalization.Away.algebraMap_isUnit (product x B)

theorem nonempty : Nonempty (Return x B) :=
  ⟨⟨⟨x, x, RingHom.id _, rfl⟩, regular_product x B⟩⟩

/-- The finite list of variables and surjection required by the
ordinary diagram. -/
theorem presentation :
    ∃ n : ℕ, ∃ π : MvPolynomial (Fin n) ℚ →+* RingAt x B, Function.Surjective π := by
  have ht : Algebra.FiniteType ℚ A.A :=
    Algebra.FiniteType.trans (S := A.E) inferInstance inferInstance
  have hl : Algebra.FiniteType ℚ (RingAt x B) :=
    Algebra.FiniteType.trans (S := A.A) ht inferInstance
  obtain ⟨n, π, h⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hl
  exact ⟨n, π.toRingHom, h⟩

variable {x B} (p : Return x B)

def target : RingAt x B →+* ℂ :=
  IsLocalization.Away.lift _ p.property

theorem target_base : (target p).comp (baseAt x B) = A.eval p.val.y :=
  IsLocalization.Away.lift_comp (product x B) p.property

theorem unit_source : IsUnit (A.eval p.val.x (product x B)) := by
  refine isUnit_iff_ne_zero.mpr fun hz => p.property.ne_zero ?_
  rw [← p.val.via, RingHom.comp_apply, hz, map_zero]

def source : RingAt x B →+* ℂ :=
  IsLocalization.Away.lift _ (unit_source p)

theorem source_base : (source p).comp (baseAt x B) = A.eval p.val.x :=
  IsLocalization.Away.lift_comp (product x B) (unit_source p)

theorem via : p.val.φ.comp (source p) = target p := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (product x B))
  change (p.val.φ.comp (source p)).comp (baseAt x B) = (target p).comp (baseAt x B)
  rw [RingHom.comp_assoc, source_base, target_base, p.val.via]

end SectionConjecture.LogBound.SeedCategory.GenericArcs.DetectorOn
