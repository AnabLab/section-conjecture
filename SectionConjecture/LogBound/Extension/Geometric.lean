import SectionConjecture.LogBound.Extension.Hom
import SectionConjecture.LogBound.Projection.BaseChange

/-!
# The geometric target of a fixed arithmetic projection

For the transition from Proposition 11.1 to (12.1) the lifted map must
act over k, but its effect on points in the completion must be the one
used by Kummer theory. Use the pullback of the number field model and
retain the comparison on all points of the completion.
-/

open SAV CategoryTheory AlgebraicGeometry Limits
open OAI.NumberTheory.Transcendence
open scoped MonObj

namespace SectionConjecture.LogBound.Projection.Geometry

open AV Counterexample.Coordinates Vertical

attribute [local instance] completedAlgebra pullbackGrpObj

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p) {n : ℕ}

def ground : Spec (.of k) ⟶ Spec (.of P.F) :=
  Spec.map (CommRingCat.ofHom P.incl)

/-- The actual target after extending constants to k. -/
abbrev target : AbVar k where
  sch := (Over.pullback (ground P)).obj P.A.sch
  proper := by
    change IsProper (pullback.snd _ _)
    infer_instance
  integral := by
    change GeometricallyIntegral (pullback.snd _ _)
    infer_instance
  group := pullbackGrpObj (ground P) P.A.sch

theorem target_dim : topologicalKrullDim (target P).sch.left = (P.a : WithBot ℕ∞) := by
  let := P.incl.toAlgebra
  rw [← P.dim]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field P.A.sch.hom

def morphism : G.sch ⟶ (target P).sch :=
  Over.homMk (pullback.lift P.morphism G.sch.hom P.over) (pullback.lift_snd _ _ _)

theorem morphism_fst : (morphism P).left ≫ pullback.fst P.A.sch.hom (ground P) = P.morphism :=
  pullback.lift_fst _ _ _

def specHom : spec P.F ℂ_[p] ⟶ (Over.map (ground P)).obj (spec k ℂ_[p]) :=
  Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    exact spec_map_comp_eq (RingHom.ext P.compatible))

/-- Compare the group on completed points with the fixed arithmetic
one via the adjunction for pullback. -/
def down : (target P).Point ℂ_[p] →+ P.A.Point ℂ_[p] :=
  AddMonoidHom.mk' (fun y => Additive.ofMul
    (specHom P ≫ ((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm (Additive.toMul y)))
    fun a b => by
      change specHom P ≫ ((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm
        (Additive.toMul a * Additive.toMul b) = _
      rw [pullbackGrpObj_mul, MonObj.comp_mul]
      rfl

theorem down_left (y : (target P).Point ℂ_[p]) :
    (Additive.toMul (down P y)).left =
      (Additive.toMul y).left ≫ pullback.fst P.A.sch.hom (ground P) := by
  change (specHom P ≫ _).left = _
  rw [Over.comp_left, pullback_homEquiv_symm_left]
  exact Category.id_comp _

theorem down_injective : Function.Injective (down P) := by
  intro a b hab
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [← down_left, ← down_left, hab]
  · exact (Over.w (Additive.toMul a)).trans (Over.w (Additive.toMul b)).symm

def point (x : G.Point ℂ_[p]) : (target P).Point ℂ_[p] :=
  Additive.ofMul (Additive.toMul x ≫ morphism P)

theorem recover (x : G.Point ℂ_[p]) :
    down P (point P x) = P.point x := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [down_left, P.interp]
  change (Additive.toMul x ≫ morphism P).left ≫ _ = _
  rw [Over.comp_left, Category.assoc, morphism_fst]

/-- The projector over k induces the prescribed additive map over the
completion. -/
def action : G.Point ℂ_[p] →+ (target P).Point ℂ_[p] :=
  AddMonoidHom.mk' (point P)
    fun x y => down_injective P (by rw [map_add, recover, recover, recover, map_add])

theorem action_down (x : G.Point ℂ_[p]) : down P (action P x) = P.point x := recover P x

/-- The lift to the two universal extensions. Record the actual
algebraic map as well as its identification on completed points. -/
structure Lifted (V : Universal G n) where
  W : Universal (target P) P.a
  map : model G ⟶ model (target P)
  scheme : map.asOver = morphism P
  completed : (V.hom W map).base ℂ_[p] = action P

theorem lift_exists [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    (V : Universal G n) : Nonempty (Lifted P V) := by
  obtain ⟨W⟩ := Universal.exists_of_dim (target_dim P)
  obtain ⟨g, hg, he⟩ := exists_hom V W (morphism P) (action P) (fun _ => rfl)
  exact ⟨⟨W, g, hg, he⟩⟩

namespace Lifted

variable {P} {V : Universal G n} (u : Lifted P V)

/-- The single map, acting on all k-algebras. -/
def hom := V.hom u.W u.map

theorem project (x : G.Point ℂ_[p]) : down P (u.hom.base ℂ_[p] x) = P.point x := by
  rw [hom, u.completed, action_down]

/-- Compare the point used in the local logarithm with the one used
in the arithmetic graph, including the embedding into the completion. -/
theorem complete (x : G.Point (PadicAlgCl p)) :
    down P ((target P).map (completion k p) (u.hom.base _ x)) =
      P.point (G.map (completion k p) x) := by
  rw [u.hom.base_map, u.project]

theorem surjective : Function.Surjective (u.hom.base ℂ_[p]) := by
  intro z
  obtain ⟨x, hx⟩ := P.surj (down P z)
  exact ⟨x, down_injective P ((u.project x).trans hx)⟩

end Lifted

end
end SectionConjecture.LogBound.Projection.Geometry
