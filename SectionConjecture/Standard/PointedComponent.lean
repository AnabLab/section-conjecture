import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.PullbackCarrier
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.Proper
import OAI.AlgebraicGeometry.FormalGeometry.Completion.NoetherianComponents
import OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.ConnectedFunctions
import OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.FieldGeometricConnectedness

/-! Connected components through rational points of proper schemes over a field. -/

open AlgebraicGeometry CategoryTheory Limits
open OAI.AlgebraicGeometry.FormalGeometry.Completion

namespace SectionConjecture.Standard

/-- A connected reduced proper scheme with a rational point is geometrically connected. The
point splits the structure map on global functions, which are a field. Flat base change then
identifies the global functions after extension of scalars with the extension field. -/
theorem geometricallyConnected_of_proper_reduced_pointed {k : Type} [Field k]
    {X : Scheme} (f : X ⟶ Spec (.of k)) [IsProper f] [IsReduced X] [ConnectedSpace X]
    (p : Spec (.of k) ⟶ X) (hp : p ≫ f = 𝟙 _) : GeometricallyConnected f := by
  let : Field Γ(X, ⊤) :=
    (Proper.ConnectedFunctions.Construction.proper_connected_reduced_globalFunctions_isField k f).toField
  have : Mono p.appTop := ConcreteCategory.mono_of_injective _ p.appTop.hom.injective
  have hfp : f.appTop ≫ p.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hp, Scheme.Hom.id_appTop]
  have hpf : p.appTop ≫ f.appTop = 𝟙 _ := by
    rw [← cancel_mono p.appTop, Category.assoc, hfp, Category.comp_id, Category.id_comp]
  have : IsIso f.appTop := ⟨⟨p.appTop, hfp, hpf⟩⟩
  exact Proper.FieldGeometricConnectedness.Construction.proper_field_geometricallyConnected_of_appTop_isIso k f

/-- The connected component through a rational point of a proper reduced scheme is open, closed,
and geometrically connected. The point factors through the open subscheme of that component. -/
theorem exists_geometricallyConnected_component {k : Type} [Field k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsReduced C.left]
    (p : Spec (.of k) ⟶ C.left) (hp : p ≫ C.hom = 𝟙 _) :
    ∃ U : C.left.Opens,
      (↑U : Set C.left) = connectedComponent (p (IsLocalRing.closedPoint k)) ∧
      IsClosed (↑U : Set C.left) ∧ GeometricallyConnected (U.ι ≫ C.hom) ∧
      ∃ q : Spec (.of k) ⟶ U.toScheme, q ≫ U.ι = p := by
  let x := p (IsLocalRing.closedPoint k)
  have : IsNoetherian C.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian C.hom
      __ := QuasiCompact.compactSpace_of_compactSpace C.hom }
  have hx := NoetherianComponents.Construction.noetherian_connectedComponent_isClopen C.left x
  let U : C.left.Opens := ⟨connectedComponent x, hx.isOpen⟩
  have hU : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    rw [Subsingleton.elim z (IsLocalRing.closedPoint k)]
    exact mem_connectedComponent
  let q := IsOpenImmersion.lift U.ι p hU
  have hq : q ≫ U.ι = p := IsOpenImmersion.lift_fac U.ι p hU
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact hx.isClosed)
  have : IsProper (U.ι ≫ C.hom) := inferInstance
  have : IsReduced U.toScheme := isReduced_of_isOpenImmersion U.ι
  have : ConnectedSpace U.toScheme := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  exact ⟨U, rfl, hx.isClosed, geometricallyConnected_of_proper_reduced_pointed _ q
    (by rw [← Category.assoc, hq, hp]), q, hq⟩

/-- If an open subscheme is saturated for a morphism and its composite to the target is
surjective, then its geometric connectedness is inherited by the whole scheme. -/
theorem geometricallyConnected_of_saturated_open {S : Scheme} {C X U : Over S}
    (e : U ⟶ C) [GeometricallyConnected U.hom]
    (c : C ⟶ X) [Surjective (e ≫ c).left]
    (h : ∀ {V : Over S} (y : V ⟶ U) (w : V ⟶ C),
      y ≫ e ≫ c = w ≫ c → ∃ z : V ⟶ U, z ≫ e = w) :
    GeometricallyConnected C.hom := by
  obtain ⟨z, hz⟩ := h (pullback.fst (e ≫ c) c) (pullback.snd (e ≫ c) c) pullback.condition
  have hs : Surjective (pullback.snd (e ≫ c) c).left :=
    MorphismProperty.of_isPullback (P := @Surjective)
      ((IsPullback.of_hasPullback (e ≫ c) c).map (Over.forget S)) ‹Surjective (e ≫ c).left›
  have : Surjective (z.left ≫ e.left) := by
    rw [← Over.comp_left, hz]
    exact hs
  have : Surjective e.left := Surjective.of_comp z.left e.left
  have : GeometricallyConnected (e.left ≫ C.hom) := by rw [Over.w]; infer_instance
  exact OAI.AlgebraicGeometry.Quotients.FiniteDescent.Proper.Construction.Geometry.geometricallyConnected_of_comp
    e.left C.hom

end SectionConjecture.Standard
