import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.PullbackCarrier
import OAI.AlgebraicGeometry.FormalGeometry.Completion.GlobalDomainConnected
import OAI.AlgebraicGeometry.FormalGeometry.Completion.NoetherianComponents
import OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.ConnectedFunctions
import OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.FlatSections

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
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ g ↦ ?_⟩
  have : Flat g := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective g
    apply Flat.SpecMap_iff.mpr
    let := φ.hom.toAlgebra
    exact inferInstanceAs (Module.Flat k L)
  have : IsIso (pullback.snd f g).appTop :=
    (Proper.FlatSections.Construction.proper_flat_affine_sections_isPushout f g).isIso_inr_of_isIso
  have : IsDomain Γ(Spec (.of L), ⊤) :=
    (Scheme.ΓSpecIso (.of L)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  have : IsDomain Γ(pullback f g, ⊤) :=
    (asIso (pullback.snd f g).appTop).symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  exact GlobalDomainConnected.Construction.scheme_connected_of_globalFunctionDomain _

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
    (e : U ⟶ C) [IsOpenImmersion e.left] [GeometricallyConnected U.hom]
    (c : C ⟶ X) [Surjective (e ≫ c).left]
    (h : ∀ {V : Over S} (y : V ⟶ U) (w : V ⟶ C),
      y ≫ e ≫ c = w ≫ c → ∃ z : V ⟶ U, z ≫ e = w) :
    GeometricallyConnected C.hom := by
  let V := Over.mk (pullback.snd (e.left ≫ c.left) c.left ≫ C.hom)
  let y : V ⟶ U := Over.homMk (pullback.fst (e.left ≫ c.left) c.left) (by
    change pullback.fst (e.left ≫ c.left) c.left ≫ U.hom =
      pullback.snd (e.left ≫ c.left) c.left ≫ C.hom
    rw [← Over.w (e ≫ c), ← Over.w c]
    change pullback.fst (e.left ≫ c.left) c.left ≫ (e.left ≫ c.left) ≫ X.hom =
      pullback.snd (e.left ≫ c.left) c.left ≫ c.left ≫ X.hom
    rw [← Category.assoc, pullback.condition, Category.assoc])
  let w : V ⟶ C := Over.homMk (pullback.snd (e.left ≫ c.left) c.left)
  have hyw : y ≫ e ≫ c = w ≫ c := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  obtain ⟨z, hz⟩ := h y w hyw
  have : Surjective (e.left ≫ c.left) := ‹Surjective (e ≫ c).left›
  have : Surjective w.left := by
    change Surjective (pullback.snd (e.left ≫ c.left) c.left)
    infer_instance
  have : Surjective (z.left ≫ e.left) := by
    change Surjective (z ≫ e).left
    rw [hz]
    infer_instance
  have : Surjective e.left := Surjective.of_comp z.left e.left
  have : Epi e.left.base := (TopCat.epi_iff_surjective _).mpr e.left.surjective
  have : IsIso e.left := IsOpenImmersion.isIso _
  constructor
  intro L _ i Z a b hp
  have hp' : IsPullback (a ≫ inv e.left) b U.hom i :=
    hp.of_iso' (.refl _) (asIso e.left) (.refl _) (.refl _)
      (by simp) (by simp) (by simp) (by simp)
  exact GeometricallyConnected.geometrically_connectedSpace i _ _ hp'

end SectionConjecture.Standard
