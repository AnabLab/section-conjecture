import SectionConjecture.AbelianVarieties.PoincareParameter
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Tangent
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledDualData
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Representing the homogeneous Picard sheaf

If each homogeneous family has a parameter in the dual after sheafification, then every
section of the homogeneous Picard sheaf locally has a parameter. Uniqueness allows these
local maps to glue. The resulting equivalence gives the representation and carries the
origin to the trivial class and the identity to the Poincaré class.

For an abelian variety it therefore suffices to show that homogeneous families are
algebraically trivial on geometric fibres.
-/

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Line.Bundles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Picard
open OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledHomogeneous.Construction

open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.AV.Bridge

variable {k : Type} [Field k] {A D : AGp (Sp k)} {P : AGp.Bi A D}

/-- The sheafified Poincaré class is compatible with change of test scheme. -/
theorem map_poincareSheafClass
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    {T U : Over (Sp k)} (d : T ⟶ D.over) (u : U ⟶ T) :
    (UnbundledPicard.homogeneousPicardSheaf A.over).obj.map u.op (poincareSheafClass hP d) =
      poincareSheafClass hP (u ≫ d) := by
  exact ((CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
      (UnbundledPicard.homogeneousPicardPresheaf A.over)).naturality_apply
        u.op (poincareClass hP d)).symm.trans
    (congrArg ((CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
      (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op U))
        (map_poincareClass hP d u))

/-- If every homogeneous line-bundle class has a parameter, so does every section of the
homogeneous Picard sheaf. The local parameters are unique and hence glue. -/
theorem poincareSheafClass_surjective (r : AGp.Bi.Rep P)
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    (hs : ∀ (T : Over (Sp k))
      (q : (UnbundledPicard.homogeneousPicardPresheaf A.over).obj (.op T)),
      ∃ d : T ⟶ D.over, poincareSheafClass hP d =
        (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
          (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op T) q)
    (T : Over (Sp k)) :
    Function.Surjective fun d : T ⟶ D.over => poincareSheafClass hP d := by
  intro s
  obtain ⟨R, hR, hl⟩ : ∃ R : CategoryTheory.Sieve T,
      R ∈ (Scheme.fppfTopology.over (Sp k)) T ∧
        ∀ (U : Over (Sp k)) (u : U ⟶ T), R u → ∃ d : U ⟶ D.over,
          poincareSheafClass hP d =
            (UnbundledPicard.homogeneousPicardSheaf A.over).obj.map u.op s := by
    refine ⟨CategoryTheory.Presheaf.imageSieve
        (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
          (UnbundledPicard.homogeneousPicardPresheaf A.over)) (U := T) s,
      CategoryTheory.Presheaf.imageSieve_mem (Scheme.fppfTopology.over (Sp k))
        (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
          (UnbundledPicard.homogeneousPicardPresheaf A.over)) (U := .op T) s, ?_⟩
    rintro U u ⟨q, hq⟩
    obtain ⟨d, hd⟩ := hs U q
    exact ⟨d, hd.trans hq⟩
  choose d hd using hl
  have key : ∀ (V U : Over (Sp k)) (g : V ⟶ U) (f : U ⟶ T) (hf : R f),
      poincareSheafClass hP (g ≫ d U f hf) =
        (UnbundledPicard.homogeneousPicardSheaf A.over).obj.map (g ≫ f).op s := by
    intro V U g f hf
    exact (map_poincareSheafClass hP (d U f hf) g).symm.trans
      ((congrArg ((UnbundledPicard.homogeneousPicardSheaf A.over).obj.map g.op)
        (hd U f hf)).trans
          ((UnbundledPicard.homogeneousPicardSheaf A.over).obj.map_comp_apply
            f.op g.op s).symm)
  have hY : CategoryTheory.Presieve.IsSheaf (Scheme.fppfTopology.over (Sp k))
      (CategoryTheory.yoneda.obj D.over) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  let x : CategoryTheory.Presieve.FamilyOfElements (CategoryTheory.yoneda.obj D.over)
      R.arrows := fun U f hf => d U f hf
  have hx : x.Compatible := by
    intro U₁ U₂ V g₁ g₂ f₁ f₂ h₁ h₂ e
    change g₁ ≫ d U₁ f₁ h₁ = g₂ ≫ d U₂ f₂ h₂
    refine poincareSheafClass_injective r hP V ?_
    exact (key V U₁ g₁ f₁ h₁).trans ((congrArg (fun w : V ⟶ T =>
      (UnbundledPicard.homogeneousPicardSheaf A.over).obj.map w.op s) e).trans
        (key V U₂ g₂ f₂ h₂).symm)
  obtain ⟨a, ha⟩ : ∃ a : T ⟶ D.over, ∀ (U : Over (Sp k)) (u : U ⟶ T) (hu : R u),
      u ≫ a = d U u hu :=
    ⟨(hY R hR).amalgamate x hx, fun U u hu => (hY R hR).valid_glue hx u hu⟩
  have hG : CategoryTheory.Presieve.IsSheaf (Scheme.fppfTopology.over (Sp k))
      (UnbundledPicard.homogeneousPicardSheaf A.over).obj :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp
      (UnbundledPicard.homogeneousPicardSheaf A.over).property
  refine ⟨a, ?_⟩
  change poincareSheafClass hP a = s
  apply (hG R hR).isSeparatedFor.ext
  intro U u hu
  exact (map_poincareSheafClass hP a u).trans
    ((congrArg (fun w : U ⟶ D.over => poincareSheafClass hP w) (ha U u hu)).trans (hd U u hu))

/-- The member of the Poincaré family at the zero parameter is trivial. -/
theorem pullbackClass_poincareBundle_one (r : AGp.Bi.Rep P) (T : Over (Sp k)) :
    LineBundle.pullbackClass ((1 : T ⟶ D.over) ⊗ₘ 𝟙 A.over).left
        (LineBundle.classOf (poincareBundle P)) =
      LineBundle.trivialClass (T ⊗ A.over).left := by
  have H : (1 : T ⟶ D.over) ⊗ₘ 𝟙 A.over =
      snd T A.over ≫ lift (1 : A.over ⟶ D.over) (𝟙 A.over) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h₀ : LineBundle.pullbackClass (lift (1 : A.over ⟶ D.over) (𝟙 A.over)).left
      (LineBundle.classOf (poincareBundle P)) = LineBundle.trivialClass A.over.left :=
    Quotient.sound (poincareBundle_normalizedAtDualZero r)
  exact (congrArg (fun h => LineBundle.pullbackClass h
      (LineBundle.classOf (poincareBundle P))) (congrArg Over.Hom.left H)).trans
    ((LineBundle.pullbackClass_comp (snd T A.over).left
        (lift (1 : A.over ⟶ D.over) (𝟙 A.over)).left
          (LineBundle.classOf (poincareBundle P))).trans
      ((congrArg (LineBundle.pullbackClass (snd T A.over).left) h₀).trans
        (LineBundle.pullbackClass_trivial (snd T A.over).left)))

/-- `DualData.origin` for the Poincaré family. -/
theorem poincareSheafClass_one (r : AGp.Bi.Rep P)
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    (T : Over (Sp k)) :
    poincareSheafClass hP (1 : T ⟶ D.over) =
      UnbundledPicard.trivialHomogeneousPicardClass A.over T := by
  have hc : poincareClass hP (1 : T ⟶ D.over) =
      (⟨LineBundle.trivialClass ((PicardSheaf.familySchemeFunctor A.over).obj T),
        UnbundledPicard.trivialClass_homogeneous A.over T⟩ :
          (UnbundledPicard.homogeneousPicardPresheaf A.over).obj (.op T)) := by
    apply Subtype.ext
    exact pullbackClass_poincareBundle_one r T
  exact congrArg ((CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
    (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op T)) hc

/-- `DualData.universalClass` for the Poincaré family. -/
theorem poincareSheafClass_id
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P))) :
    poincareSheafClass hP (𝟙 D.over) =
      (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
        (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op D.over)
          ⟨LineBundle.classOf (poincareBundle P), hP⟩ := by
  have hc : poincareClass hP (𝟙 D.over) =
      (⟨LineBundle.classOf (poincareBundle P), hP⟩ :
        (UnbundledPicard.homogeneousPicardPresheaf A.over).obj (.op D.over)) := by
    apply Subtype.ext
    exact (congrArg (fun h => LineBundle.pullbackClass h
        (LineBundle.classOf (poincareBundle P)))
      (congrArg Over.Hom.left (id_tensorHom_id D.over A.over))).trans
        (LineBundle.pullbackClass_id _)
  exact congrArg ((CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
    (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op D.over)) hc

/-- The Poincaré family represents the homogeneous Picard sheaf. -/
noncomputable def poincareRepresentation (r : AGp.Bi.Rep P)
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    (hs : ∀ (T : Over (Sp k))
      (q : (UnbundledPicard.homogeneousPicardPresheaf A.over).obj (.op T)),
      ∃ d : T ⟶ D.over, poincareSheafClass hP d =
        (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
          (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op T) q) :
    (UnbundledPicard.homogeneousPicardSheaf A.over).obj.RepresentableBy D.over where
  homEquiv {T} := Equiv.ofBijective (fun d : T ⟶ D.over => poincareSheafClass hP d)
    ⟨poincareSheafClass_injective r hP T, poincareSheafClass_surjective r hP hs T⟩
  homEquiv_comp u d := (map_poincareSheafClass hP d u).symm

/-- The representing equivalence sends a parameter to the corresponding sheaf section. -/
theorem poincareRepresentation_homEquiv (r : AGp.Bi.Rep P)
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    (hs : ∀ (T : Over (Sp k))
      (q : (UnbundledPicard.homogeneousPicardPresheaf A.over).obj (.op T)),
      ∃ d : T ⟶ D.over, poincareSheafClass hP d =
        (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
          (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op T) q)
    {T : Over (Sp k)} (d : T ⟶ D.over) :
    (poincareRepresentation r hP hs).homEquiv d = poincareSheafClass hP d := rfl

/-- Representability and both normalizations supply all the fields of the dual data. -/
theorem nonempty_dualData_of_rep (r : AGp.Bi.Rep P) (hD : D.AbVar)
    (hP : UnbundledPicard.IsHomogeneousPicardClass A.over D.over
      (LineBundle.classOf (poincareBundle P)))
    (hs : ∀ (T : Over (Sp k))
      (q : (UnbundledPicard.homogeneousPicardPresheaf A.over).obj (.op T)),
      ∃ d : T ⟶ D.over, poincareSheafClass hP d =
        (CategoryTheory.toSheafify (Scheme.fppfTopology.over (Sp k))
          (UnbundledPicard.homogeneousPicardPresheaf A.over)).app (.op T) q) :
    Nonempty (UnbundledDualData.Construction.UnbundledPicard.DualData A.over) :=
  ⟨{ abelian := D.over
     group := AGp.overGrp D
     commutative := AGp.overIsComm D
     proper := hD.proper
     smooth := hD.smooth
     connected := hD.geo
     representable := poincareRepresentation r hP hs
     origin := fun T =>
       (poincareRepresentation_homEquiv r hP hs _).trans (poincareSheafClass_one r hP T)
     poincare := poincareBundle P
     poincareHomogeneous := hP
     universalClass :=
       (poincareRepresentation_homEquiv r hP hs _).trans (poincareSheafClass_id hP)
     normalizedAtAbelianZero := poincareBundle_normalizedAtAbelianZero r
     normalizedAtDualZero := poincareBundle_normalizedAtDualZero r }⟩

/-- The homogeneous Picard sheaf of an abelian variety admits a dual if every homogeneous
family is algebraically trivial on geometric fibres. -/
theorem nonempty_dualData_of_neutral
    (H : ∀ (G : AGp (Sp k)), G.AbVar →
      ∀ (T : Over (Sp k)) (c : PicCore.Lines G.alg T),
        UnbundledPicard.IsHomogeneousPicardClass G.over T
          (picClass ((tensorSwap G T).picMap c)) → PicCore.Neutral G.alg c)
    (X : AbelianScheme (Spec (.of k))) :
    Nonempty (UnbundledDualData.Construction.UnbundledPicard.DualData X.toOver) := by
  have aux : ∀ (G : AGp (Sp k)), G.AbVar →
      Nonempty (UnbundledDualData.Construction.UnbundledPicard.DualData G.over) := by
    intro G hG
    obtain ⟨B, Q, hQ⟩ := AGp.DualTheory.exists_dual hG
    refine nonempty_dualData_of_rep hQ.rep hQ.right (poincareBundle_homogeneous hQ.bi) ?_
    intro T q
    obtain ⟨c, hc⟩ := exists_lines (A := G) (T := T) q.val
    refine exists_poincareSheafClass_of_neutral hQ.rep hQ.bi q c hc (H G hG T c ?_)
    exact (congrArg (fun z => UnbundledPicard.IsHomogeneousPicardClass G.over T z) hc).mpr
      q.property
  have lift : ∀ (Y : Over (Sp k)) [GrpObj Y] [IsCommMonObj Y] [IsProper Y.hom]
      [Smooth Y.hom] [GeometricallyConnected Y.hom],
      Nonempty (UnbundledDualData.Construction.UnbundledPicard.DualData Y) := by
    intro Y _ _ _ hs hc
    have := AGp.isSFT_of_over_field Y
    have : GeometricallyIntegral Y.hom :=
      (AGp.fromCommOver Y).good_iff_of_field.mp ⟨hs, hc⟩
    obtain ⟨G, hG, rfl, rfl⟩ := AGp.covered Y
    exact aux G hG
  exact lift X.toOver

end SectionConjecture.AV.Bridge
