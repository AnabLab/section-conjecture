import SectionConjecture.LogBound.MarkedTransfer.Tests

/-!
# A finite test for the arithmetic projection

In (12.4) the recorded division point takes values in the
arithmetic abelian variety. Work over its field of definition
before lifting to the base-changed chart.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open CategoryTheory AlgebraicGeometry Limits SAV AV Projection Projection.Geometry
open Counterexample.Coordinates
open scoped MonObj
attribute [local instance] Counterexample.Coordinates.completedAlgebra pullbackGrpObj

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p)

/-- The map from the origin chart to the arithmetic variety is
determined by finitely many elements of the chart algebra once
the two embeddings agree over the field of definition. -/
theorem chart (C : Chart (target P)) :
    ∃ s : Finset C.R, ∀ (u v : C.R →+* ℂ_[p]),
      (∀ a : P.F, u (algebraMap k C.R (P.incl a)) = v (algebraMap k C.R (P.incl a))) →
      (∀ z ∈ s, u z = v z) →
      Spec.map (CommRingCat.ofHom u) ≫ C.inclusion.left ≫ pullback.fst P.A.sch.hom (ground P) =
        Spec.map (CommRingCat.ofHom v) ≫ C.inclusion.left ≫
          pullback.fst P.A.sch.hom (ground P) := by
  let : Algebra P.F C.R := ((algebraMap k C.R).comp P.incl).toAlgebra
  have : LocallyOfFinitePresentation P.A.sch.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let d := C.inclusion.left ≫ pullback.fst P.A.sch.hom (ground P)
  have hd : d ≫ P.A.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap P.F C.R)) := by
    unfold d
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have h : C.inclusion.left ≫ pullback.snd P.A.sch.hom (ground P) =
        Spec.map (CommRingCat.ofHom (algebraMap k C.R)) := Over.w C.inclusion
    rw [h]
    exact spec_map_comp_eq (f := P.incl) (g := algebraMap k C.R) rfl
  obtain ⟨s, hs⟩ := controls P.A.sch.hom d hd
  exact ⟨s, fun u v h => hs u v (RingHom.ext h)⟩

end
end SectionConjecture.LogBound.MarkedTransfer
