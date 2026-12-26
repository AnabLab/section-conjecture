import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Polynomial.Reindex
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Projective.PresentationAmpleBundle
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneousBaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension
import SectionConjecture.AbelianVarieties.PoincareParameter

/-!
# A homogeneous class on the base-changed abelian scheme

Present the geometric fibre in the form required by the ample difference theorem
and transport the universal translation identities to this scheme.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles

namespace SectionConjecture.Standard.HomogeneousLine

noncomputable section

variable {k K : Type} [Field k] [Field K]

private def abelian (G : AGp (Sp k)) (hG : G.AbVar) : AbelianScheme G.dim (Sp k) where
  scheme := G.over
  group := inferInstance
  commutative := inferInstance
  proper := hG.proper
  smoothDimension := by
    change SmoothOfRelativeDimension G.dim G.alg.π
    let : Smooth G.alg.π := hG.smooth
    let : GeometricallyConnected G.alg.π := hG.geo
    let : ConnectedSpace G.alg.X :=
      GeometricallyConnected.connectedSpace_of_subsingleton G.alg.π
    refine Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨hG.smooth, fun x ↦ ?_⟩
    have he := (G.alg.π.rdim_eq_dim x).trans hG.toGood.topologicalKrullDim
    exact_mod_cast he
  connected := hG.geo

/-- The abelian scheme of the base change, with its underlying pullback group scheme. -/
def baseChangeAbelian (G : AGp (Sp k)) (hG : G.AbVar) (i : Sp K ⟶ Sp k) :
    AbelianScheme G.dim (Sp K) := (abelian G hG).pullback i

private theorem exists_ample_of_projective {X S : Scheme.{0}} [Nonempty X] [IsAffine S]
    (f : X ⟶ S) [IsProjective f] : ∃ L : LineBundle X, L.IsAmple := by
  classical
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨j, _⟩ := PSpace.exists_mem_chart (g (Classical.ofNonempty : X))
  let : Nonempty ι := ⟨j⟩
  let n := Fintype.card ι - 1
  let coord : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by
    dsimp [n]
    have h := Fintype.card_pos (α := ι)
    omega)
  let e : PSpace ι ≅ (Projective.ProjectivePresentations.affineProjectiveSpace ℤ n).left :=
    Polynomial.Reindex.polynomialProjectiveReindexIso ℤ coord
  let : IsAffineHom (prod.snd : S ⨯ PSpace ι ⟶ PSpace ι) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasBinaryProduct' _ _) (by infer_instance)
  let : IsAffineHom g := by
    rw [← prod.lift_snd f g]
    infer_instance
  have hL := Projective.PresentationAmpleBundle.affineProjectiveTwistingBundle_isAmple ℤ n
  exact ⟨_, hL.pullback_of_isAffineHom (g ≫ e.hom)⟩

private theorem exists_ampleLine (G : AGp (Sp k)) (hG : G.AbVar) (i : Sp K ⟶ Sp k) :
    ∃ L : LineBundle ((Over.pullback i).obj G.over).left, L.IsAmple := by
  let V := (Over.pullback i).obj G.over
  let : GeometricallyConnected V.hom := (baseChangeAbelian G hG i).connected
  let : ConnectedSpace V.left := GeometricallyConnected.connectedSpace_of_subsingleton V.hom
  let : IsProjective G.over.hom := hG.projective
  let : IsProjective V.hom := inferInstanceAs (IsProjective (pullback.snd G.over.hom i))
  exact exists_ample_of_projective V.hom

/-- An ample line bundle on the pullback of a projective abelian variety. -/
def ampleLine (G : AGp (Sp k)) (hG : G.AbVar) (i : Sp K ⟶ Sp k) :
    LineBundle ((Over.pullback i).obj G.over).left := (exists_ampleLine G hG i).choose

/-- The chosen bundle on the pullback is ample. -/
theorem ampleLine_isAmple (G : AGp (Sp k)) (hG : G.AbVar) (i : Sp K ⟶ Sp k) :
    (ampleLine G hG i).IsAmple := (exists_ampleLine G hG i).choose_spec

end

end SectionConjecture.Standard.HomogeneousLine

/-! Transfer of a homogeneous Picard class to the base-changed group. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open CartesianMonoidalCategory
open scoped CategoryTheory.Obj
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous.Construction
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneousBaseChange.Construction

namespace SectionConjecture.Standard.HomogeneousLine

set_option maxHeartbeats 400000 in

/-- Homogeneity of the transposed relative class gives homogeneity of the line class on
its base-changed abelian variety (van der Geer–Moonen, *Abelian varieties*, §7). -/
theorem isHomogeneousPicardClass_pullback {k K : Type} [Field k] [Field K]
    (G : AGp (Sp k)) (i : Sp K ⟶ Sp k) (c : PicCore.Lines G.alg (Over.mk i))
    (hc : UnbundledPicard.IsHomogeneousPicardClass G.over (Over.mk i)
      (AV.Bridge.picClass ((AV.Bridge.tensorSwap G (Over.mk i)).picMap c))) :
    UnbundledPicard.IsHomogeneousPicardClass ((Over.pullback i).obj G.over)
      (Over.mk (𝟙 (Sp K)))
      (LineBundle.pullbackClass (snd (Over.mk (𝟙 (Sp K))) ((Over.pullback i).obj G.over)).left
        (AV.Bridge.picClass c)) := by
  let B := (Over.pullback i).obj G.over
  let T := Over.mk (𝟙 (Sp K))
  let j : (Over.map i).obj T ⟶ Over.mk i :=
    Over.homMk (𝟙 (Sp K)) (by simp [T])
  let e := BaseChange.familyBaseChangeIso G.over i T
  have hcomp : (e.hom ≫ (j ▷ G.over).left) ≫ AV.Bridge.tensorSwap G (Over.mk i) =
      (snd T B).left := by
    apply pullback.hom_ext (f := G.alg.π) (g := i)
    · have hswap : AV.Bridge.tensorSwap G (Over.mk i) ≫ pullback.fst G.alg.π i =
          (snd (Over.mk i) G.over).left := AV.Bridge.tensorSwap_fst G (Over.mk i)
      simp only [Category.assoc, hswap]
      change e.hom ≫ (j ▷ G.over).left ≫ pullback.snd (Over.mk i).hom G.over.hom =
        pullback.snd T.hom B.hom ≫ pullback.fst G.over.hom i
      rw [Over.whiskerRight_left_snd]
      exact BaseChange.familyBaseChangeIso_hom_snd G.over i T
    · have hswap : AV.Bridge.tensorSwap G (Over.mk i) ≫ pullback.snd G.alg.π i =
          (fst (Over.mk i) G.over).left := AV.Bridge.tensorSwap_snd G (Over.mk i)
      simp only [Category.assoc, hswap]
      change e.hom ≫ (j ▷ G.over).left ≫ pullback.fst (Over.mk i).hom G.over.hom =
        pullback.snd T.hom B.hom ≫ B.hom
      rw [Over.whiskerRight_left_fst]
      change e.hom ≫ pullback.fst (T.hom ≫ i) G.over.hom ≫ 𝟙 (Sp K) = _
      calc
        _ = e.hom ≫ pullback.fst (T.hom ≫ i) G.over.hom :=
          congrArg (e.hom ≫ ·) (Category.comp_id (pullback.fst (T.hom ≫ i) G.over.hom))
        _ = pullback.fst T.hom B.hom := BaseChange.familyBaseChangeIso_hom_fst G.over i T
        _ = _ := (Category.comp_id (pullback.fst T.hom B.hom)).symm.trans
          (pullback.condition (f := T.hom) (g := B.hom))
  let q := LineBundle.pullbackClass (snd T B).left (AV.Bridge.picClass c)
  let q₀ := (PicardSheaf.relativePicardPresheaf G.over).map j.op
    (AV.Bridge.picClass ((AV.Bridge.tensorSwap G (Over.mk i)).picMap c))
  let p := BaseChange.relativePicardPresheafBaseChangeIso G.over i
  have hq : p.inv.app (.op T) q₀ = q := by
    change LineBundle.pullbackClass e.hom (LineBundle.pullbackClass (j ▷ G.over).left
        (AV.Bridge.picClass ((AV.Bridge.tensorSwap G (Over.mk i)).picMap c))) = q
    rw [AV.Bridge.picClass_picMap, ← LineBundle.pullbackClass_comp,
      ← LineBundle.pullbackClass_comp, hcomp]
    rfl
  have heq : p.hom.app (.op T) q = q₀ :=
    (congrArg (p.hom.app (.op T)) hq.symm).trans
      ((p.app (.op T)).toEquiv.apply_symm_apply q₀)
  apply UnbundledPicard.isHomogeneousPicardClass_of_baseChange G.over i T q
  change UnbundledPicard.IsHomogeneousPicardClass G.over ((Over.map i).obj T) (p.hom.app (.op T) q)
  rw [heq]
  exact hc.pullback G.over j

end SectionConjecture.Standard.HomogeneousLine
