import SectionConjecture.AbelianVarieties.PoincareRepresentable
import OAI.AlgebraicGeometry.Picard.PoincareBundle.Field.GroupRigidity

/-!
# Comparing dual abelian varieties

The Poincaré line of the homogeneous Picard sheaf is neutral because its
parameter scheme is geometrically connected and its zero fibre is trivial.
Thus the universal class of the homogeneous Picard sheaf already comes
from the Picard identity component. This gives a two-sided inverse.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledDualData.Construction.UnbundledPicard
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous.Construction.UnbundledPicard

namespace SectionConjecture.AV.Bridge

variable {k : Type} [Field k] {A E : AGp (Sp k)} {P : AGp.Bi A E}

/-- The family of the homogeneous dual passes through the trivial bundle
at its zero section. Its parameter scheme is geometrically connected. -/
theorem neutral_dual_family (D : DualData A.over) (c : Lines A.alg D.abelian)
    (hc : picClass ((tensorSwap A D.abelian).picMap c) = LineBundle.classOf D.poincare) :
    Neutral A.alg c := by
  have := AGp.isSFT_of_over_field D.abelian
  let B := AGp.fromCommOver D.abelian
  have h₀ : (toOver B.zeroHom : 𝟙_ (Over (Sp k)) ⟶ D.abelian) = η[D.abelian] :=
    congrArg (fun G : GrpObj D.abelian ↦ G.toMonObj.one) (AGp.overGrp_fromCommOver D.abelian)
  apply @neutral_of_conn k _ A.alg B.alg D.connected B.zeroHom c
  change fiber (SFT.Cart.id A.alg) (toOver B.zeroHom) c = 0
  rw [h₀]
  let i := lift (1 : A.over ⟶ D.abelian) (𝟙 A.over)
  have he : i.left ≫ tensorSwap A D.abelian = fiberObj (SFT.Cart.id A.alg) η[D.abelian] := by
    apply Limits.pullback.hom_ext
    · erw [Category.assoc, tensorSwap_fst, ← Over.comp_left, fiberObj_fst]
      dsimp only [i]
      rw [lift_snd]
      rfl
    · erw [Category.assoc, tensorSwap_snd, ← Over.comp_left, fiberObj_snd]
      dsimp only [i]
      rw [lift_fst]
      rfl
  apply picClass_injective
  unfold fiber
  erw [← he, ← Scheme.Hom.picMap_picMap, picClass_picMap, hc, picClass_zero]
  exact Quotient.sound D.normalizedAtDualZero

/-- The two duals are isomorphic by an origin-preserving map.
Only the Poincaré family on the given dual needs to be compared. -/
theorem exists_dual_iso (h : AGp.IsDual A E P) (D : DualData A.over) :
    ∃ e : E.over ≅ D.abelian, η[E.over] ≫ e.hom = η[D.abelian] := by
  let hP := poincareBundle_homogeneous h.bi
  let f : E.over ⟶ D.abelian := D.representable.homEquiv.symm (poincareSheafClass hP (𝟙 E.over))
  have hf (T : Over (Sp k)) (u : T ⟶ E.over) :
      D.representable.homEquiv (u ≫ f) = poincareSheafClass hP u := by
    rw [D.representable.homEquiv_comp, show D.representable.homEquiv f =
      poincareSheafClass hP (𝟙 E.over) from D.representable.homEquiv.apply_symm_apply _,
      map_poincareSheafClass, Category.comp_id]
  obtain ⟨c, hc⟩ := exists_lines (A := A) (T := D.abelian) (LineBundle.classOf D.poincare)
  obtain ⟨g, hg⟩ := exists_poincareSheafClass_of_neutral h.rep h.bi
    ⟨LineBundle.classOf D.poincare, D.poincareHomogeneous⟩ c hc (neutral_dual_family D c hc)
  have hgf : g ≫ f = 𝟙 _ := D.representable.homEquiv.injective
    ((hf _ g).trans (hg.trans D.universalClass.symm))
  have hfg : f ≫ g = 𝟙 _ := by
    apply poincareSheafClass_injective h.rep hP
    change poincareSheafClass hP (f ≫ g) = poincareSheafClass hP (𝟙 E.over)
    rw [← hf, ← hf, Category.assoc, hgf, Category.comp_id, Category.id_comp]
  refine ⟨⟨f, g, hfg, hgf⟩, ?_⟩
  have hz : (1 : 𝟙_ (Over (Sp k)) ⟶ E.over) ≫ f = 1 :=
    D.representable.homEquiv.injective ((hf _ 1).trans
      ((poincareSheafClass_one h.rep hP _).trans (D.origin _).symm))
  simpa only [CategoryTheory.Hom.one_def, toUnit_unit, Category.id_comp] using hz

/-- Compose the isogeny to the Picard identity component with the pointed
comparison isomorphism. Rigidity makes the latter a group homomorphism. -/
theorem exists_isogeny_of_agp (hA : A.AbVar) (D : DualData A.over) :
    ∃ f : A.over ⟶ D.abelian, IsMonHom f ∧ IsFinite f.left ∧ Surjective f.left := by
  obtain ⟨E, P, h⟩ := AGp.DualTheory.exists_dual hA
  obtain ⟨f, hf⟩ := AGp.DualTheory.isogenous h
  obtain ⟨e, he⟩ := exists_dual_iso h D
  have : Smooth E.over.hom := h.right.smooth
  have : IsProper E.over.hom := h.right.proper
  have : GeometricallyConnected E.over.hom := h.right.geo
  have : IsMonHom e.hom :=
    OAI.AlgebraicGeometry.Picard.PoincareBundle.Field.GroupRigidity.pointed_isMonHom
      E.over D.abelian e.hom he
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsFinite f.asOver.left := hf.finite
  have : Surjective f.asOver.left := hf.surj
  refine ⟨f.asOver ≫ e.hom, inferInstance, ?_, ?_⟩
  · rw [Over.comp_left]
    infer_instance
  · rw [Over.comp_left]
    infer_instance

end SectionConjecture.AV.Bridge
