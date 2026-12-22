import SectionConjecture.AbelianVarieties.Cyclic
import OAI.AlgebraicGeometry.Albanese.Construction.ReducedFactor
import OAI.AlgebraicGeometry.Albanese.Construction.GroupLifts
import OAI.AlgebraicGeometry.Stratification.Basic

/-!
# The reduced scheme of a connected closed subgroup

Over an algebraically closed field the rational subgroup condition
suffices for smoothness. We restrict the reflections x ↦ p + q − x
and use transitivity at closed points. This gives the geometric input
to the tangent dimension bound in Proposition 7.4 (`prop:omit`).
-/

open SAV CategoryTheory AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.AlgebraicGeometry.Stratification.Basic
open OAI.AlgebraicGeometry.Albanese.Construction
open scoped MonObj

namespace SectionConjecture.AV.Subvariety

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} (A : Subvariety G)

def support : Closeds G.sch.left := ⟨A.carrier, A.closed⟩

/-- The reduced structure on the given carrier. -/
def model : Over (Spec (.of k)) :=
  Over.mk (reducedClosedSubschemeι A.support ≫ G.sch.hom)

def inclusion : A.model ⟶ G.sch :=
  Over.homMk (reducedClosedSubschemeι A.support) rfl

instance inclusion_closed : IsClosedImmersion A.inclusion.left :=
  reducedClosedSubschemeι_isClosedImmersion _

instance inclusion_mono : Mono A.inclusion := Over.mono_of_mono_left _

instance model_reduced : IsReduced A.model.left :=
  reducedClosedSubscheme_isReduced _

instance model_proper : IsProper A.model.hom := by
  rw [← A.inclusion.w]
  infer_instance

@[simp] theorem range_inclusion : Set.range A.inclusion.left = A.carrier :=
  Scheme.IdealSheafData.range_subschemeι _

def modelHomeomorph : A.model.left ≃ₜ A.carrier :=
  (IsClosedImmersion.isClosedEmbedding A.inclusion.left).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr A.range_inclusion)

instance model_connected : ConnectedSpace A.model.left := by
  have : ConnectedSpace A.carrier := isConnected_iff_connectedSpace.mp A.connected
  exact A.modelHomeomorph.connectedSpace_iff.mpr this

theorem model_dim : topologicalKrullDim A.model.left = A.dim :=
  IsHomeomorph.topologicalKrullDim_eq _ A.modelHomeomorph.isHomeomorph

theorem inclusion_mem (x : A.model.left) : A.inclusion.left x ∈ A.carrier :=
  A.range_inclusion.le (Set.mem_range_self _)

theorem in_points {X : Over (Spec (.of k))} (p : spec k k ⟶ X) (g : X ⟶ A.model) :
    (Additive.ofMul (p ≫ g ≫ A.inclusion) : G.Point k) ∈ A.points :=
  A.inclusion_mem _

/-- A morphism with reduced source maps to the subgroup if its
image is contained there set-theoretically. -/
theorem lift_of_range {X : Over (Spec (.of k))} [IsReduced X.left] (f : X ⟶ G.sch)
    (h : Set.range f.left ⊆ A.carrier) :
    ∃ g : X ⟶ A.model, g ≫ A.inclusion = f := by
  rw [← A.range_inclusion] at h
  let g := ReducedFactor.factorThroughClosed A.inclusion.left f.left h
  have hg : g ≫ A.inclusion.left = f.left := ReducedFactor.factorThroughClosed_comp _ _ _
  exact ⟨Over.homMk g (by rw [← A.inclusion.w, ← Category.assoc, hg, f.w]),
    by ext1; exact hg⟩

variable [IsAlgClosed k]

theorem range_of_points {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] (f : X ⟶ G.sch)
    (h : ∀ p : spec k k ⟶ X, (Additive.ofMul (p ≫ f) : G.Point k) ∈ A.points) :
    Set.range f.left ⊆ A.carrier := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hp : closedPoints X.left ⊆ f.left ⁻¹' A.carrier := by
    intro x hx
    change IsClosed {x} at hx
    let p : spec k k ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
      ((pointOfClosedPoint_comp X.hom x hx).trans (spec_self k).symm)
    have hh := h p
    change f.left (pointOfClosedPoint X.hom x hx (default : PrimeSpectrum k)) ∈ A.carrier at hh
    exact (congrArg (fun z => f.left z ∈ A.carrier)
      (pointOfClosedPoint_apply X.hom x hx (default : PrimeSpectrum k))).mp hh
  rintro _ ⟨x, rfl⟩
  exact closure_minimal hp (A.closed.preimage f.left.continuous)
    (show x ∈ closure (closedPoints X.left) from by rw [closure_closedPoints]; trivial)

theorem lift_of_points {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [IsReduced X.left] (f : X ⟶ G.sch)
    (h : ∀ p : spec k k ⟶ X, (Additive.ofMul (p ≫ f) : G.Point k) ∈ A.points) :
    ∃ g : X ⟶ A.model, g ≫ A.inclusion = f :=
  A.lift_of_range f (A.range_of_points f h)

end
end SectionConjecture.AV.Subvariety
