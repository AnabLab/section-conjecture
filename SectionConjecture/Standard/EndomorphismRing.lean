import SectionConjecture.Standard.Projective
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.NumberTheory.Transcendence.MixedTate.AV.AV
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation
import OAI.AlgebraicGeometry.Picard.ThetaConstruction.CountableProjectiveAbelianModel
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FieldEndomorphismDescent

/-!
# Finite generation of the endomorphism ring

For Proposition 11.1 (`prop:kummer2`) we need a finite integral basis even when
the given ground field is too large to embed in the complex numbers. Use a
countable algebraically closed model of the geometric abelian variety.
Rigidity descends all geometric endomorphisms to this model, and the period
lattice bounds the group of homomorphisms there.
-/

open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj CategoryTheory.Obj
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective

namespace SectionConjecture.Standard

noncomputable section

namespace IntegralEnd

variable {F K : Type} [Field F] [Field K]

/-- A finite span in the additive group of morphisms which contains all group
endomorphisms. This formulation lets us transport the span under base change. -/
private def HasFiniteSpan {S : Scheme} (X : Over S) [GrpObj X] [IsCommMonObj X] : Prop :=
  ∃ U : Submodule ℤ (Additive (X ⟶ X)), U.FG ∧
    ∀ f : X ⟶ X, IsMonHom f → Additive.ofMul f ∈ U

private theorem realize {S : Scheme} (X : Over S) [grp : GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] : ∃ (G : AGp S) (e : G.over = X), (e ▸ G.overGrp : GrpObj X) = grp := by
  have : IsSFT X.hom := ⟨⟩
  exact ⟨.fromCommOver X, rfl, AGp.overGrp_fromCommOver X⟩

/-- On a field embedded in ℂ, use the action on the integral period lattice. -/
private theorem complex_span [CharZero F] (i : F →+* ℂ) (X : Over (Sp F))
    [GrpObj X] [IsCommMonObj X] [IsProper X.hom]
    [Smooth X.hom] [GeometricallyConnected X.hom] (hp : IsProjective X.hom) :
    HasFiniteSpan X := by
  obtain ⟨G, rfl, rfl⟩ := realize X
  have : AGp.ExpTheory := AGp.ExpTheory.assembled
  have h : G.AbVar := ⟨⟨inferInstanceAs (Smooth G.over.hom),
    inferInstanceAs (GeometricallyConnected G.over.hom)⟩, hp⟩
  have := h.finite_hom (Sp.pt i) G
  let e : (G ⟶ G) →+ Additive (G.over ⟶ G.over) := AddMonoidHom.mk'
    (fun f => Additive.ofMul f.asOver) fun f g => congrArg Additive.ofMul (AGp.asOver_add f g)
  refine ⟨e.toIntLinearMap.range, Submodule.fg_range _, ?_⟩
  intro f hf
  obtain ⟨g, hg⟩ := AGp.exists_asOver f
  exact ⟨g, congrArg Additive.ofMul hg⟩

private theorem span_iso {S : Scheme} {X Y : Over S} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] (e : X ≅ Y) [IsMonHom e.hom]
    (h : HasFiniteSpan Y) : HasFiniteSpan X := by
  obtain ⟨U, hU, hmem⟩ := h
  let p : Additive (Y ⟶ Y) →+ Additive (X ⟶ X) :=
    AddMonoidHom.mk' (fun f => Additive.ofMul (e.hom ≫ f.toMul ≫ e.inv)) (by
      intro f g
      apply Additive.toMul.injective
      change e.hom ≫ (f.toMul * g.toMul) ≫ e.inv = _
      rw [MonObj.mul_comp, MonObj.comp_mul]
      rfl)
  refine ⟨U.map p.toIntLinearMap, hU.map _, ?_⟩
  intro f hf
  refine ⟨_, hmem (e.inv ≫ f ≫ e.hom) inferInstance, ?_⟩
  change Additive.ofMul (e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv) = Additive.ofMul f
  simp

open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.FieldEndomorphismDescent.FieldDescent

/-- Rigidity over an algebraically closed field makes base change surjective on
group endomorphisms, so the base-changed generators still suffice. -/
private theorem span_of_model [IsAlgClosed F] [Algebra F K] {g : ℕ}
    (B : AbelianScheme g (Sp F)) (h : HasFiniteSpan B.scheme) :
    HasFiniteSpan (B.pullback (spec F K).hom).scheme := by
  obtain ⟨U, hU, hmem⟩ := h
  let T := Over.pullback (spec F K).hom
  let p : Additive (B.scheme ⟶ B.scheme) →+ Additive (T.obj B.scheme ⟶ T.obj B.scheme) :=
    AddMonoidHom.mk' (fun f => Additive.ofMul (T.map f.toMul)) fun f g =>
      congrArg Additive.ofMul (T.map_mul f.toMul g.toMul)
  refine ⟨U.map p.toIntLinearMap, hU.map _, ?_⟩
  intro f hf
  obtain ⟨u, hu, he⟩ := field_endomorphism_descends F K B f
  exact ⟨_, hmem u hu, congrArg Additive.ofMul he⟩

open OAI.AlgebraicGeometry.Picard.ThetaConstruction.CountableProjectiveAbelianModel.Geometric
open OAI.AlgebraicGeometry.FormalGeometry.Completion OAI.AlgebraicGeometry.PELModuli.IntegralModel

private theorem presentation [CharZero F] (X : Over (Sp F)) [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [Smooth X.hom] [GeometricallyConnected X.hom] :
    Nonempty (ProjectivePresentations.ProjectivePresentation X) := by
  have : GeometricallyIntegral X.hom :=
    SmoothGeometricIntegrality.Construction.proper_smooth_geometricallyIntegral_of_geometricallyConnected
      X.hom
  obtain ⟨L, hL, -⟩ :=
    GroundGeometricallyAmple.Construction.exists_ground_geometrically_ample_symmetric_lineBundle
      F X
  have hL' : L.IsAmple := GeometricAmpleNeighborhood.proper_isAmple_of_field_baseChange
    X.hom L _ _ _ (IsPullback.of_hasPullback _ _) hL
  exact hL'.exists_projectivePresentation X.hom

private theorem geometric_span [CharZero K] [IsAlgClosed K] {g : ℕ}
    (B : AbelianScheme g (Sp K)) : HasFiniteSpan B.scheme := by
  obtain ⟨P⟩ := presentation B.scheme
  obtain ⟨k, _, hk, ⟨i⟩, C, e, he⟩ := exists_countable_projective_abelian_model B P
  obtain ⟨Q⟩ := presentation C.scheme
  apply span_iso e
  exact span_of_model (K := K) C (complex_span i C.scheme
    (isProjective_of_projectivePresentation C.scheme.hom Q))

/-- A finite span for geometric group endomorphisms, with no restriction on
the cardinality of the ground field (Proposition 11.1, `prop:kummer2`). -/
theorem exists_finite_span [CharZero K] [IsAlgClosed K] (X : Over (Sp K))
    [GrpObj X] [IsCommMonObj X] [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom] :
    ∃ U : Submodule ℤ (Additive (X ⟶ X)), U.FG ∧
      ∀ f : X ⟶ X, IsMonHom f → Additive.ofMul f ∈ U := by
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  obtain ⟨x⟩ := (inferInstance : Nonempty X.left)
  let g := X.hom.rdim x
  have hd : SmoothOfRelativeDimension g X.hom := by
    refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun y => ?_⟩
    have h := (X.hom.rdim_eq_dim y).trans (X.hom.rdim_eq_dim x).symm
    exact_mod_cast h
  exact geometric_span (K := K) (g := g)
    ⟨X, inferInstance, inferInstance, inferInstance, hd, inferInstance⟩

end IntegralEnd
end
end SectionConjecture.Standard
