import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.ClosedSheafification
import OAI.AlgebraicGeometry.Picard.ThetaConstruction.DifferenceParameterTransport
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral
import SectionConjecture.AbelianVarieties.PoincareParameter
import SectionConjecture.Standard.HomogeneousLineBundle.BaseChange

/-!
# The two fibres of the normalized difference bundle

An equality in the relative Picard sheaf over an algebraically closed point already holds
for classes of actual bundles. Restrict along the inverse of the projection from the product
with this point to recover the prescribed class on the abelian variety.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Abelian.Schemes
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.Picard.ThetaConstruction.RelativeDifferenceBundle.Geometric
open OAI.AlgebraicGeometry.Picard.ThetaConstruction.DifferenceParameterTransport.Geometric
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.Standard.HomogeneousLine

variable {K : Type} [Field K] [IsAlgClosed K] {g : ℕ} (A : AbelianScheme g (Sp K))
  (L N : LineBundle A.scheme.left)

/-- A difference parameter gives the actual line class on the corresponding slice, as in
van der Geer–Moonen, *Abelian Varieties*, Proposition (7.21). -/
theorem exists_difference_slice (h : HasDifferenceParameter A L N) :
    ∃ a : Over.mk (𝟙 (Sp K)) ⟶ A.scheme,
      LineBundle.pullbackClass
        (lift (Over.homMk A.scheme.hom (Category.comp_id A.scheme.hom) ≫ a) (𝟙 A.scheme)).left
        (LineBundle.classOf (relativeDifferenceBundle A L)) = LineBundle.classOf N := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  let T := Over.mk (𝟙 (Sp K))
  let p : A.scheme ⟶ T := Over.homMk A.scheme.hom (Category.comp_id A.scheme.hom)
  let s : A.scheme ⟶ T ⊗ A.scheme := lift p (𝟙 A.scheme)
  have he : LineBundle.pullbackClass (a ⊗ₘ 𝟙 A.scheme).left
      (LineBundle.classOf (relativeDifferenceBundle A L)) =
      LineBundle.pullbackClass (snd T A.scheme).left (LineBundle.classOf N) :=
    (ReferenceFamily.ClosedSheafification.fppf_toSheafify_bijective_at_algClosed
      (𝟙 (Sp K)) (Picard.PicardSheaf.relativePicardPresheaf A.scheme)).injective ha
  have hs : s ≫ (a ⊗ₘ 𝟙 A.scheme) = lift (p ≫ a) (𝟙 A.scheme) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [s]
  have hs' : s ≫ snd T A.scheme = 𝟙 A.scheme := lift_snd _ _
  have hx := congrArg (LineBundle.pullbackClass s.left) he
  rw [← LineBundle.pullbackClass_comp, ← LineBundle.pullbackClass_comp,
    ← Over.comp_left, ← Over.comp_left, hs, hs', Over.id_left, LineBundle.pullbackClass_id] at hx
  exact hx

omit [IsAlgClosed K] in
/-- At the identity the same difference family is trivial by its normalization on the axis. -/
theorem difference_slice_one :
    LineBundle.pullbackClass
      (lift (Over.homMk A.scheme.hom (Category.comp_id A.scheme.hom) ≫
        (1 : Over.mk (𝟙 (Sp K)) ⟶ A.scheme)) (𝟙 A.scheme)).left
      (LineBundle.classOf (relativeDifferenceBundle A L)) =
        LineBundle.trivialClass A.scheme.left := by
  rw [MonObj.comp_one]
  exact Quotient.sound (relativeDifferenceBundle_normalized_right A L)

end SectionConjecture.Standard.HomogeneousLine

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.Standard.HomogeneousLine

set_option maxHeartbeats 400000 in
/-- Two restrictions of a family parametrized by the connected scheme `X` witness algebraic
triviality. The parameter is the first factor of the tensor product, as in the difference family
used for van der Geer–Moonen, *Abelian varieties*, Proposition (7.21) and Corollary (7.22). -/
theorem algTrivial_of_slices {K : Type} [Field K] (X : SchFT K) [ConnectedSpace X.X]
    (c : X.X.Pic) (a z : Over.mk (𝟙 (Sp K)) ⟶ PicCore.over X)
    (F : LineBundle.IsoClass ((PicCore.over X) ⊗ (PicCore.over X)).left)
    (ha : LineBundle.pullbackClass
      (lift (Over.homMk X.π (Category.comp_id X.π) ≫ a) (𝟙 (PicCore.over X))).left F =
        AV.Bridge.picClass c)
    (hz : LineBundle.pullbackClass
      (lift (Over.homMk X.π (Category.comp_id X.π) ≫ z) (𝟙 (PicCore.over X))).left F =
        LineBundle.trivialClass X.X) :
    PicCore.AlgTrivial X c := by
  let A := PicCore.over X
  let swap : PicCore.over (X.prod X) ⟶ A ⊗ A :=
    lift (PicCore.toOver (SFT.snd X X)) (PicCore.toOver (SFT.fst X X))
  let point (p : Over.mk (𝟙 (Sp K)) ⟶ A) : PicCore.star K ⟶ X :=
    ⟨p.left, Over.w p⟩
  obtain ⟨G, hG⟩ := AV.Bridge.picClass_surjective F
  have slice (p : Over.mk (𝟙 (Sp K)) ⟶ A) :
      AV.Bridge.picClass ((PicCore.slice X (point p)).hom.picMap (swap.left.picMap G)) =
        LineBundle.pullbackClass
          (lift (Over.homMk X.π (Category.comp_id X.π) ≫ p) (𝟙 A)).left F := by
    have h₁ : PicCore.toOver (PicCore.slice X (point p)) ≫ PicCore.toOver (SFT.snd X X) =
        Over.homMk X.π (Category.comp_id X.π) ≫ p :=
      Over.OverMorphism.ext (SFT.pair_snd_hom (𝟙 X) (X.toBase ≫ point p))
    have h₂ : PicCore.toOver (PicCore.slice X (point p)) ≫ PicCore.toOver (SFT.fst X X) =
        𝟙 A :=
      Over.OverMorphism.ext (SFT.pair_fst_hom (𝟙 X) (X.toBase ≫ point p))
    have h : PicCore.toOver (PicCore.slice X (point p)) ≫ swap =
        lift (Over.homMk X.π (Category.comp_id X.π) ≫ p) (𝟙 A) := by
      dsimp only [swap]
      rw [comp_lift, h₁, h₂]
    have hleft : (PicCore.slice X (point p)).hom ≫ swap.left =
        (lift (Over.homMk X.π (Category.comp_id X.π) ≫ p) (𝟙 A)).left :=
      congrArg Over.Hom.left h
    rw [Scheme.Hom.picMap_picMap, hleft, AV.Bridge.picClass_picMap, hG]
  refine ⟨X, inferInstance, swap.left.picMap G, point a, point z, ?_, ?_⟩
  · exact AV.Bridge.picClass_injective ((slice a).trans ha)
  · exact AV.Bridge.picClass_injective ((slice z).trans (hz.trans AV.Bridge.picClass_zero.symm))

/-- A geometric fibre which is a translation difference is algebraically trivial. The
identity and the given parameter supply the two slices of the connected family in
van der Geer–Moonen, *Abelian varieties*, Corollary (7.22). -/
theorem neutral_of_hasDifferenceParameter {k K : Type} [Field k] [Field K] [IsAlgClosed K]
    {G : AGp (Sp k)} (hG : G.AbVar) (i : Sp K ⟶ Sp k)
    (c : PicCore.Lines G.alg (Over.mk i))
    (L : LineBundle (baseChangeAbelian G hG i).scheme.left)
    (h : HasDifferenceParameter (baseChangeAbelian G hG i) L (AV.Bridge.toLineBundle c.rep)) :
    PicCore.Neutral G.alg c := by
  let B := baseChangeAbelian G hG i
  let X := G.alg.baseChange i
  obtain ⟨a, ha⟩ := exists_difference_slice B L (AV.Bridge.toLineBundle c.rep) h
  let : GeometricallyConnected B.scheme.hom := B.connected
  have hconn := GeometricallyConnected.connectedSpace_of_subsingleton B.scheme.hom
  let : ConnectedSpace X.X := hconn
  apply (PicCore.neutral_field_iff (G.alg.cart i) c).mpr
  rw [← PicCore.fiber_id, PicCore.fiber_cart, PicCore.specializeLine_id]
  exact algTrivial_of_slices X c a (1 : Over.mk (𝟙 (Sp K)) ⟶ B.scheme)
    (LineBundle.classOf (relativeDifferenceBundle B L)) ha (difference_slice_one B L)

end SectionConjecture.Standard.HomogeneousLine
