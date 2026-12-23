import Mathlib.AlgebraicGeometry.OrderOfVanishing
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ClosedImmersion
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Marking
import OAI.NumberTheory.ShaAV.Statement.AbVar
import SectionConjecture.Foundations.Jacobian
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.Principal

/-!
# The Jacobian of a pointed curve

Draft Cor 9.4 (`cor:full`), last sentence, uses the Abel morphism and
its interpretation on divisor classes.
-/

namespace SectionConjecture.PicBaseChange

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

section Cart

variable {k K : Type} [Field k] [Field K] {i : Sp K ⟶ Sp k} {Y : SchFT k} {Y' : SchFT K}

/-- The `i`-point of `Y` given by a `K`-point of a base change `Y'` of `Y`. -/
noncomputable abbrev cartPoint (c : SFT.Cart i Y' Y) (p : star K ⟶ Y') : Over.mk i ⟶ PicCore.over Y :=
  Over.homMk (p.hom ≫ c.hom) (by
    change (p.hom ≫ c.hom) ≫ Y.π = i
    rw [Category.assoc, c.over, reassoc_of% p.over])

/-- For the Abel tests in Lemma 9.3 (`lem:fibre`), the diagonal of `Y`, sliced over the image in `Y` of a
`K`-point `p` of a base change `Y'`, is the prime divisor of `Y'` at `p`. With `c = .id Y` this is
`diagonal_slice` in `Standard/Jacobian.lean`. -/
theorem diagonal_slice_cart (c : SFT.Cart i Y' Y) (p : star K ⟶ Y')
    (L : (pullback Y.π Y.π).Line) (s : (pullback Y.π Y.π).Raw)
    (hs : L.Reg s) (hΔ : (pullback.diagonal Y.π).IsHypersurface s)
    (reg : ∀ z, IsRegularLocalRing (Y'.X.Os z)) [IsIntegral Y'.X]
    [AlgebraicGeometry.IsNoetherian Y'.X] (a : Y'.X.PrimeDiv)
    (ha : a.val = p.hom (⊥ : PrimeSpectrum K)) :
    fiber c (cartPoint c p) (Scheme.pic _ L) =
      Scheme.WeilDiv.toPic reg (Finsupp.single a 1) := by
  let j := fiberObj c (cartPoint c p)
  have h₁ : j ≫ pullback.fst Y.π Y.π = c.hom := fiberObj_fst ..
  have h₂ : j ≫ pullback.snd Y.π Y.π = Y'.π ≫ p.hom ≫ c.hom := fiberObj_snd ..
  have sq : IsPullback (p.hom ≫ c.hom) p.hom (pullback.diagonal Y.π) j := by
    refine .mk' (pullback.hom_ext ?_ ?_) (fun T φ φ' _ e ↦ by
      simpa [p.over] using e =≫ Y'.π) ?_
    · simp [h₁]
    · simp [h₂, reassoc_of% p.over]
    · intro T b b' e
      have e₁ : b = b' ≫ c.hom := by simpa [h₁] using e =≫ pullback.fst _ _
      have e₂ : b = b' ≫ Y'.π ≫ p.hom ≫ c.hom := by
        simpa [h₂] using e =≫ pullback.snd _ _
      refine ⟨b' ≫ Y'.π, (Category.assoc _ _ _).trans e₂.symm, c.pb.hom_ext ?_ ?_⟩
      · simp only [Category.assoc]
        rw [← e₂]
        exact e₁
      · simp [p.over]
  have cut := hΔ.pull sq
  have hk : PeriodRelations.CycleClass.pointIdeal a.val = p.hom.ker := by
    rw [ha, ← show PeriodRelations.CycleClass.basePt K = (⊥ : PrimeSpectrum K) from
      Subsingleton.elim _ _]
    exact PeriodRelations.CycleClass.point_ker_sect p
  have h : (j.lineMap L).CutsPrime (j.rawMap s) a :=
    LineBundle.CutsPrime.of_span (hs.pull j) fun z ↦ by rw [hk, cut.stalk]
  exact (Scheme.Hom.picMap_pic j L).trans (Scheme.WeilDiv.toPic_of_cutsPrime reg h).symm

end Cart

section Family

variable {k : Type} [Field k] {Y : SchFT k}

/-- For the Abel tests in Lemma 9.3 (`lem:fibre`), the normalized diagonal-minus-section family. Its slice over
every base change is the class of the difference of the two points. This generalizes
`exists_abelFamily` in `Standard/Jacobian.lean` from rational points to all base changes. -/
theorem exists_abelFamily_cart [Smooth Y.π] [IsSeparated Y.π] [GeometricallyConnected Y.π]
    (q : star k ⟶ Y) (hd : ∀ z, Y.π.rdim z = 1) :
    ∃ L : Lines Y (PicCore.over Y), Neutral Y L ∧ Based Y q L ∧
      ∀ {K : Type} [Field K] {i : Sp K ⟶ Sp k} {Y' : SchFT K} (c : SFT.Cart i Y' Y)
        (reg : ∀ z, IsRegularLocalRing (Y'.X.Os z)) [IsIntegral Y'.X]
        [AlgebraicGeometry.IsNoetherian Y'.X] (p q' : star K ⟶ Y'),
        q'.hom ≫ c.hom = i ≫ q.hom → ∀ a b : Y'.X.PrimeDiv,
        a.val = p.hom (⊥ : PrimeSpectrum K) → b.val = q'.hom (⊥ : PrimeSpectrum K) →
        fiber c (cartPoint c p) L =
          Scheme.WeilDiv.toPic reg (Finsupp.single a 1 - Finsupp.single b 1) := by
  obtain ⟨L, s, hs, -, hΔ⟩ := Y.π.cut_diagonal hd
  let F : Lines Y (PicCore.over Y) := Scheme.pic _ L
  let M := F - specializeLine Y (PicCore.toOver (Y.toBase ≫ q)) F
  have hslice (p : star k ⟶ Y) : atRat p M = atRat p F - atRat q F := by
    unfold M
    rw [map_sub, atRat_specialize, ← Category.assoc,
      show p ≫ Y.toBase = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp]
  have hrat (p : star k ⟶ Y) : atRat p (normalize q M) = atRat p M :=
    fiber_normalize (SFT.Cart.id Y) q (PicCore.toOver p) M
  refine ⟨normalize q M, neutral_of_conn (y := q) ?_, based_normalize q M, ?_⟩
  · rw [hrat, hslice, sub_self]
  · intro K _ i Y' c reg _ _ p q' hq a b ha hb
    have ht : cartPoint c p ≫ PicCore.toOver (Y.toBase ≫ q) = cartPoint c q' := by
      apply Over.OverMorphism.ext
      change (p.hom ≫ c.hom) ≫ (Y.toBase ≫ q).hom = q'.hom ≫ c.hom
      simp [hq, reassoc_of% p.over]
    rw [fiber_normalize]
    unfold M
    simp only [map_sub, fiber_specialize, ht]
    rw [diagonal_slice_cart c p L s hs hΔ reg a ha,
      diagonal_slice_cart c q' L s hs hΔ reg b hb]

end Family

end SectionConjecture.PicBaseChange

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

variable {K : Type} [Field K] (X : SmoothProjCurve K)

/-- The prime divisors of a smooth proper curve are its closed points. -/
abbrev PrimeDivisor := {x : X.toOver.left // Order.coheight x = 1}

/-- Divisors of degree zero, weighted by the degrees of the residue fields. -/
noncomputable abbrev DivisorsZero :=
  WeilDivisor.weightedDegreeZeroSubgroup
    (fun x : X.PrimeDivisor => (X.toOver.hom.residueDegree x.val : ℤ))

open Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

private noncomputable abbrev asSFT (X : SmoothProjCurve K) : SchFT K where
  X := X.toOver.left
  π := X.toOver.hom
  sft := {}

private lemma connected (X : SmoothProjCurve K) : GeometricallyConnected X.toOver.hom := by
  refine ⟨fun k _ y Z p q h ↦ ?_⟩
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral y p q h
  infer_instance

private noncomputable abbrev sftPoint (p : SAV.spec K K ⟶ X.toOver) : star K ⟶ X.asSFT :=
  ⟨p.left, by simp [SAV.spec]⟩

private lemma rdim_eq_one (X : SmoothProjCurve K) [IsIntegral X.toOver.left]
    (x : X.toOver.left) : X.toOver.hom.rdim x = 1 := by
  exact_mod_cast (X.toOver.hom.rdim_eq_dim x).trans X.dim_eq_one

private lemma krullDim_eq_one (X : SmoothProjCurve K) : Order.krullDim X.toOver.left = 1 := by
  rw [← Scheme.topologicalKrullDim_eq]
  exact X.dim_eq_one

private lemma isProjective_of_point (X : SmoothProjCurve K) [IsIntegral X.toOver.left]
    (q : star K ⟶ X.asSFT) : IsProjective X.asSFT.π := by
  have : GeometricallyConnected X.asSFT.π := X.connected
  have : ConnectedSpace (X.asSFT.π.fiber (IsLocalRing.closedPoint K)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : SmoothOfRelativeDimension 1 X.asSFT.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨X.smooth, X.rdim_eq_one⟩
  exact PeriodRelations.Proper.Curve.projective X.asSFT.π q.hom q.over

/-- The projective, geometrically connected Picard scheme in characteristic zero is
an abelian variety. -/
private noncomputable abbrev asAbVar [CharZero K] (J : AGp (Sp K))
    (hprop : IsProjective J.alg.π) (hconn : GeometricallyConnected J.alg.π) : SAV.AbVar K where
  sch := J.over
  proper := hprop.isProper
  integral := (show J.Good from ⟨J.cartier, hconn⟩).geomIntegral
  group := J.overGrp

private noncomputable abbrev groundPoint (K : Type) [Field K] : (Sp K).pt K :=
  ⟨𝟙 _⟩

open scoped MonObj in
private noncomputable def toSec [CharZero K] (J : AGp (Sp K))
    (hprop : IsProjective J.alg.π) (hconn : GeometricallyConnected J.alg.π) :
    (asAbVar J hprop hconn).Point K ≃+ Sec J (groundPoint K).hom :=
  (Sec.pushOver (E := J) (s := (SAV.spec K K).hom)).symm.trans
    (Sec.retag Sp.map_id)

private noncomputable def evalPoints [CharZero K] (J : AGp (Sp K))
    (hprop : IsProjective J.alg.π) (hconn : GeometricallyConnected J.alg.π) :
    (asAbVar J hprop hconn).Point K ≃+ J.pt (groundPoint K) :=
  (toSec J hprop hconn).trans Sec.toPt

private lemma pointDegree_eq_residueDegree {Y : Scheme.{0}} (f : Y ⟶ Sp K) (z : Y) :
    f.pointDegree z = f.residueDegree z := by
  let w : PrimeSpectrum K := f z
  have := w.isPrime
  let i := (Ideal.algEquivResidueFieldOfField w.asIdeal).toRingEquiv.toCommRingCatIso
  let b := Scheme.Spec.residueFieldIso (.of K) w
  let e := b ≪≫ i.symm
  have hi : i.hom = CommRingCat.ofHom (algebraMap K w.asIdeal.ResidueField) := by
    ext a
    simp [i, Ideal.algEquivResidueFieldOfField_apply]
  have he : Sp.map e.inv.hom = (Sp K).fromSpecResidueField (f z) :=
    (Spec.map_comp i.hom b.inv).trans
      ((congrArg (fun m ↦ Spec.map b.inv ≫ Spec.map m) hi).trans
        (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (R := .of K) (x := w)))
  let ρ : K →+* Y.residueField z := Sp.pre (Y.fromSpecResidueField z ≫ f)
  let τ : (Sp K).residueField (f z) →+* Y.residueField z := (f.residueFieldMap z).hom
  have hmap : Sp.map (τ.comp e.inv.hom) = Y.fromSpecResidueField z ≫ f := calc
    _ = Sp.map τ ≫ Sp.map e.inv.hom := Sp.map_comp _ _
    _ = Sp.map τ ≫ (Sp K).fromSpecResidueField (f z) := congrArg (Sp.map τ ≫ ·) he
    _ = _ := f.SpecMap_residueFieldMap_fromSpecResidueField z
  have h : ρ = τ.comp e.inv.hom :=
    (congrArg (Sp.pre (A := K) (B := Y.residueField z)) hmap).symm.trans (Sp.pre_map _)
  let _ : Algebra K (Y.residueField z) := ρ.toAlgebra
  let _ : Algebra ((Sp K).residueField (f z)) (Y.residueField z) := τ.toAlgebra
  refine Algebra.finrank_eq_of_equiv_equiv e.symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  change τ.comp e.inv.hom = (RingHom.id _).comp ρ
  rw [RingHom.id_comp, h]

private lemma divisorDegree_eq (X : SmoothProjCurve K) :
    Scheme.WeilDiv.degree X.toOver.hom =
      WeilDivisor.weightedDegree (fun x : X.PrimeDivisor ↦
        (X.toOver.hom.residueDegree x.val : ℤ)) := by
  apply AddMonoidHom.ext
  intro D
  simp [Scheme.WeilDiv.degree, Finsupp.liftAddHom_apply, WeilDivisor.weightedDegree_apply,
    pointDegree_eq_residueDegree]

private lemma principal_iff_toPic_eq_zero {Y : Scheme.{0}}
    [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]
    (reg : ∀ z, IsRegularLocalRing (Y.Os z)) (D : Y.WeilDiv) :
    Scheme.WeilDiv.toPic reg D = 0 ↔
      ∃ f : Y.functionFieldˣ, ∀ z : Y.PrimeDiv, D z = Y.ord f.val z.val := by
  have unitLine (m : Y.functionField) (z : Y.PrimeDiv) :
      (1 : Y.Line).divisor m z = Y.ord m z.val := by
    rw [LineBundle.divisor_apply, LineBundle.fiberValue, LineBundle.weight_one, div_one]
  constructor
  · intro h
    obtain ⟨L, m, hm, hD, hL⟩ := Scheme.WeilDiv.represents_toPic reg D
    obtain ⟨u, hu⟩ := LineBundle.isomorphic_iff.mp (Y.pic_eq_zero.mp (hL.trans h))
    let a : Y.functionFieldˣ := Units.map Y.genericValue.toMonoidHom u
    have hu₀ : (u : Y.Raw) ≠ 0 := by
      intro hz
      exact a.ne_zero (by change Y.genericValue u.val = 0; rw [hz, map_zero])
    have hzero : (Y.principalLine u).divisor (a : Y.functionField) = 0 := by
      apply Finsupp.ext
      intro z
      change (Y.principalLine u).divisor (Y.genericValue u.val) z = _
      rw [Finsupp.zero_apply, (Y.reg_principalLine u).divisor_apply hu₀,
        Ring.ord_of_isUnit (Pi.isUnit_iff.mp u.isUnit z.val)]
      rfl
    have he : (1 : Y.Line).divisor ((a : Y.functionField) * m) = D := by
      rw [← hu, LineBundle.divisor_mul a.ne_zero hm, hzero, zero_add, hD]
    refine ⟨Units.mk0 (a * m) (mul_ne_zero a.ne_zero hm), fun z ↦ ?_⟩
    exact (congrArg (fun E : Y.WeilDiv ↦ E z) he).symm.trans (unitLine _ z)
  · rintro ⟨f, hf⟩
    have hD : D = (1 : Y.Line).divisor (f : Y.functionField) := by
      apply Finsupp.ext
      intro z
      exact (hf z).trans (unitLine _ z).symm
    rw [hD, Scheme.WeilDiv.toPic_divisor reg _ f.ne_zero, Scheme.pic_one]

private lemma cartPoint_id {Y : SchFT K} (p : star K ⟶ Y) :
    PicBaseChange.cartPoint (SFT.Cart.id Y) p = PicCore.toOver p := by
  apply Over.OverMorphism.ext
  change p.hom ≫ 𝟙 _ = p.hom
  exact Category.comp_id _

private lemma diagonal_slice {Y : SchFT K} (p : star K ⟶ Y)
    (L : (pullback Y.π Y.π).Line) (s : (pullback Y.π Y.π).Raw)
    (hs : L.Reg s) (hΔ : (pullback.diagonal Y.π).IsHypersurface s)
    (reg : ∀ z, IsRegularLocalRing (Y.X.Os z)) [IsIntegral Y.X]
    [AlgebraicGeometry.IsNoetherian Y.X] (a : Y.X.PrimeDiv)
    (ha : a.val = p.hom (⊥ : PrimeSpectrum K)) :
    atRat p (Scheme.pic _ L) = Scheme.WeilDiv.toPic reg (Finsupp.single a 1) := by
  change fiber (SFT.Cart.id Y) (PicCore.toOver p) (Scheme.pic _ L) = _
  rw [← cartPoint_id]
  exact PicBaseChange.diagonal_slice_cart (SFT.Cart.id Y) p L s hs hΔ reg a ha

private lemma exists_abelFamily {Y : SchFT K} [Smooth Y.π] [IsSeparated Y.π]
    [GeometricallyConnected Y.π] [IsIntegral Y.X] [AlgebraicGeometry.IsNoetherian Y.X]
    (q : star K ⟶ Y) (hd : ∀ z, Y.π.rdim z = 1)
    (reg : ∀ z, IsRegularLocalRing (Y.X.Os z)) :
    ∃ L : Lines Y (PicCore.over Y), Neutral Y L ∧ Based Y q L ∧
      ∀ (p : star K ⟶ Y) (a b : Y.X.PrimeDiv),
        a.val = p.hom (⊥ : PrimeSpectrum K) → b.val = q.hom (⊥ : PrimeSpectrum K) →
        atRat p L = Scheme.WeilDiv.toPic reg (Finsupp.single a 1 - Finsupp.single b 1) := by
  obtain ⟨L, hL, hbase, hslice⟩ := PicBaseChange.exists_abelFamily_cart q hd
  refine ⟨L, hL, hbase, fun p a b ha hb ↦ ?_⟩
  have hq : q.hom ≫ (SFT.Cart.id Y).hom = 𝟙 (Sp K) ≫ q.hom := by
    change q.hom ≫ 𝟙 _ = 𝟙 _ ≫ q.hom
    rw [Category.comp_id, Category.id_comp]
  change fiber (SFT.Cart.id Y) (PicCore.toOver p) L = _
  rw [← cartPoint_id]
  exact hslice (SFT.Cart.id Y) reg p q hq a b ha hb

private noncomputable abbrev rationalCart :
    SFT.Cart (groundPoint K).hom X.asSFT X.asSFT :=
  SFT.Cart.id _

private lemma exists_divisorClassMap [CharZero K] [IsIntegral X.toOver.left]
    [AlgebraicGeometry.IsNoetherian X.toOver.left]
    (reg : ∀ z, IsRegularLocalRing (X.toOver.left.Os z))
    {y : star K ⟶ X.asSFT} {J₀ : AGp (Sp K)} {P : Lines X.asSFT (PicCore.over J₀.alg)}
    (hprop : IsProjective J₀.alg.π) (hconn : GeometricallyConnected J₀.alg.π)
    (r : RepresentsZero X.asSFT y J₀ P) :
    ∃ cl : X.DivisorsZero →+ (asAbVar J₀ hprop hconn).Point K,
      Function.Surjective cl ∧
      (∀ D, cl D = 0 ↔ ∃ f : X.toOver.left.functionFieldˣ,
        ∀ x : X.PrimeDivisor, D.val x = X.toOver.left.ord f.val x.val) ∧
      ∀ D, r.onPt X.rationalCart (evalPoints J₀ hprop hconn (cl D)) =
        Scheme.WeilDiv.toPic reg D.val := by
  have : GeometricallyConnected X.asSFT.π := X.connected
  have : IsProper J₀.alg.π := hprop.isProper
  let e := evalPoints J₀ hprop hconn
  obtain ⟨g, hg, -⟩ := r.retract_degree X.krullDim_eq_one X.rationalCart
  let cl : X.DivisorsZero →+ (asAbVar J₀ hprop hconn).Point K :=
    e.symm.toAddMonoidHom.comp
      (g.comp ((Scheme.WeilDiv.toPic reg).comp X.DivisorsZero.subtype))
  have hdeg (D : X.toOver.left.WeilDiv) :
      (Scheme.WeilDiv.toPic reg D).degree X.toOver.hom =
        WeilDivisor.weightedDegree
          (fun x : X.PrimeDivisor ↦ (X.toOver.hom.residueDegree x.val : ℤ)) D := by
    rw [Scheme.WeilDiv.degree_toPic _ X.krullDim_eq_one.le, X.divisorDegree_eq]
  have hcl (D : X.DivisorsZero) :
      r.onPt X.rationalCart (e (cl D)) = Scheme.WeilDiv.toPic reg D.val := by
    have hd : (Scheme.WeilDiv.toPic reg D.val).degree X.toOver.hom = 0 :=
      (hdeg _).trans D.property
    obtain ⟨u, hu⟩ := (r.range_iff_degree X.krullDim_eq_one X.rationalCart _).mpr hd
    change r.onPt X.rationalCart (e (e.symm (g (Scheme.WeilDiv.toPic reg D.val)))) = _
    rw [AddEquiv.apply_symm_apply, ← hu, hg u]
  have hinj := (r.inj_onPt X.rationalCart).comp e.injective
  refine ⟨cl, ?_, ?_, hcl⟩
  · intro a
    obtain ⟨D, hD⟩ := Scheme.WeilDiv.toPic_surjective reg (r.onPt X.rationalCart (e a))
    have hd : D ∈ X.DivisorsZero := by
      rw [WeilDivisor.mem_weightedDegreeZeroSubgroup, ← hdeg, hD]
      exact (r.range_iff_degree X.krullDim_eq_one X.rationalCart _).mp ⟨_, rfl⟩
    exact ⟨⟨D, hd⟩, hinj ((hcl ⟨D, hd⟩).trans hD)⟩
  · intro D
    rw [← principal_iff_toPic_eq_zero reg D.val, ← hcl]
    exact ⟨fun h ↦ by simp [h], fun h ↦ hinj (by simpa using h)⟩

private noncomputable abbrev abelHom [CharZero K] {J₀ : AGp (Sp K)}
    (hprop : IsProjective J₀.alg.π) (hconn : GeometricallyConnected J₀.alg.π)
    (φ : PicCore.over X.asSFT ⟶ PicCore.over J₀.alg) : X.toOver ⟶ (asAbVar J₀ hprop hconn).sch :=
  Over.homMk φ.left (Over.w φ)

private lemma onPt_abelHom [CharZero K]
    {y : star K ⟶ X.asSFT} {J₀ : AGp (Sp K)} {P : Lines X.asSFT (PicCore.over J₀.alg)}
    (hprop : IsProjective J₀.alg.π) (hconn : GeometricallyConnected J₀.alg.π)
    (r : RepresentsZero X.asSFT y J₀ P)
    (φ : PicCore.over X.asSFT ⟶ PicCore.over J₀.alg) (p : SAV.spec K K ⟶ X.toOver) :
    r.onPt X.rationalCart
      (evalPoints J₀ hprop hconn (Additive.ofMul (p ≫ X.abelHom hprop hconn φ))) =
      atRat (X.sftPoint p) (specializeLine X.asSFT φ P) := by
  let a : (asAbVar J₀ hprop hconn).Point K := Additive.ofMul (p ≫ X.abelHom hprop hconn φ)
  change r.onField X.rationalCart (Sec.toPt.symm (Sec.toPt (toSec J₀ hprop hconn a))) = _
  have hsec : secOver J₀ (Over.mk (groundPoint K).hom) (toSec J₀ hprop hconn a) =
      PicCore.toOver (X.sftPoint p) ≫ φ := Over.OverMorphism.ext rfl
  exact (congrArg (r.onField X.rationalCart) (AddEquiv.symm_apply_apply Sec.toPt _)).trans
    ((r.onField_eq X.rationalCart _).trans
      ((congrArg (fun u ↦ fiber X.rationalCart u P) hsec).trans
        (fiber_specialize X.rationalCart (PicCore.toOver (X.sftPoint p)) φ P).symm))

/-- On a smooth proper geometrically integral curve over a field of characteristic
zero with a rational base point, the Abel morphism sends a rational point to
the class of its difference with the base point. The degree-zero divisor
classes over the ground field give all rational points of the Jacobian.

J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry* (1986),
Theorems 1.1 and 1.2 and the construction of the map in §2 immediately
after Proposition 2.1. Here the class map is given by its surjectivity
and kernel, and the two prime divisors are specified by their supports.

This is not an input: it follows from the Picard scheme in openai/math. Below, `BSD` is
`OAI.AlgebraicGeometry.FunctionFieldBSD`; its Picard schemes are over any field. A route:
* `BSD.PicCore.Picard.exists_rep`, with the instance `BSD.PicCore.Picard.functionBSD`
  from `BSD.Assembly.BirchSwinnertonDyer`, represents `Pic⁰` of a smooth projective
  geometrically connected scheme with a rational point. The curve is projective by
  `OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.projective`.
* In characteristic zero the representing group is an abelian variety. `asAbVar` in
  `SectionConjecture.LogBound.Projection.Spread` converts it to `SAV.AbVar`.
* Its rational points are the line bundles of degree zero, by `onPt`, `inj_onPt` and
  `range_iff_degree` in `BSD.PicardSchemes.Degree`. `BSD.WeilDivisors` relates them to
  divisors (`toPic_surjective`, `toPic_divisor`, `degree_toPic`). This gives `cl`.
* The Abel morphism comes from the universal property, applied to the normalized class
  of the diagonal minus `q × X`; see `cut_diagonal` and `cut_section` in
  `BSD.IntersectionTheory.Marked`. -/
theorem exists_jacobian [CharZero K] [IsIntegral X.toOver.left] [IsLocallyNoetherian X.toOver.left]
    (q : SAV.spec K K ⟶ X.toOver) :
    ∃ (J : SAV.AbVar K) (φ : X.toOver ⟶ J.sch) (cl : X.DivisorsZero →+ J.Point K),
      Function.Surjective cl ∧
      (∀ D, cl D = 0 ↔ ∃ f : X.toOver.left.functionFieldˣ,
        ∀ x : X.PrimeDivisor, D.val x = X.toOver.left.ord f.val x.val) ∧
      ∀ (p : SAV.spec K K ⟶ X.toOver) (a b : X.PrimeDivisor),
        a.val = p.left (⊥ : PrimeSpectrum K) → b.val = q.left (⊥ : PrimeSpectrum K) →
        ∀ D : X.DivisorsZero, D.val = WeilDivisor.ofPoint a - WeilDivisor.ofPoint b →
          Additive.ofMul (p ≫ φ) = cl D := by
  have : GeometricallyConnected X.asSFT.π := X.connected
  have : IsProjective X.asSFT.π := X.isProjective_of_point (X.sftPoint q)
  have : AlgebraicGeometry.IsNoetherian X.toOver.left := X.toOver.hom.noetherian_dom
  let reg (z : X.toOver.left) : IsRegularLocalRing (X.toOver.left.Os z) :=
    (X.toOver.hom.smoothAt z).isRegularLocalRing
  let y := X.sftPoint q
  obtain ⟨J₀, P, hprop, hconn, r⟩ := Picard.exists_rep X.asSFT y
  obtain ⟨cl, hsurj, hker, hcl⟩ := X.exists_divisorClassMap reg hprop hconn r
  obtain ⟨L, hL, hbase, hslice⟩ := exists_abelFamily y X.rdim_eq_one reg
  obtain ⟨φ, hφ, -⟩ := r.universal L hL hbase
  refine ⟨asAbVar J₀ hprop hconn, X.abelHom hprop hconn φ, cl, hsurj, hker, ?_⟩
  intro p a b ha hb D hD
  have he := (r.inj_onPt X.rationalCart).comp (evalPoints J₀ hprop hconn).injective
  apply he
  change r.onPt X.rationalCart
    (evalPoints J₀ hprop hconn (Additive.ofMul (p ≫ X.abelHom hprop hconn φ))) =
      r.onPt X.rationalCart (evalPoints J₀ hprop hconn (cl D))
  rw [X.onPt_abelHom hprop hconn r, hφ, hcl D, hD]
  exact hslice (X.sftPoint p) a b ha hb

end SectionConjecture.SmoothProjCurve

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

variable {K : Type} [Field K] (X : SmoothProjCurve K) (E : Type) [Field E] [Algebra K E]

/-- `X` as a scheme of finite type over `K`. -/
noncomputable abbrev toSFT : SchFT K := X.asSFT

instance geometricallyConnected_toSFT : GeometricallyConnected X.toSFT.π := X.connected

/-- The base change `X_E`; its underlying `Over` is defeq to `X.baseChange E`. -/
noncomputable abbrev sftBaseChange : SchFT E := X.toSFT.baseChange (Sp.map (algebraMap K E))

instance smooth_sftBaseChange : Smooth (X.sftBaseChange E).π :=
  MorphismProperty.of_isPullback (P := @Smooth) (X.toSFT.cart _).pb inferInstance

instance isProper_sftBaseChange : IsProper (X.sftBaseChange E).π :=
  MorphismProperty.of_isPullback (P := @IsProper) (X.toSFT.cart _).pb inferInstance

instance geometricallyConnected_sftBaseChange : GeometricallyConnected (X.sftBaseChange E).π :=
  MorphismProperty.of_isPullback (P := @GeometricallyConnected) (X.toSFT.cart _).pb inferInstance

lemma rdim_sftBaseChange [IsIntegral X.toOver.left] (z : (X.sftBaseChange E).X) :
    (X.sftBaseChange E).π.rdim z = 1 :=
  (Scheme.Hom.rdim_baseChange (X.toSFT.cart _).pb z).trans (X.rdim_eq_one _)

lemma isProjective_sftBaseChange [IsIntegral X.toOver.left] (q : star E ⟶ X.sftBaseChange E) :
    IsProjective (X.sftBaseChange E).π := by
  have : ConnectedSpace ((X.sftBaseChange E).π.fiber (IsLocalRing.closedPoint E)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : SmoothOfRelativeDimension 1 (X.sftBaseChange E).π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, X.rdim_sftBaseChange E⟩
  exact PeriodRelations.Proper.Curve.projective _ q.hom q.over

/-- The `E`-point of `X_E` given by `η : Spec E → X` over `K` (e.g. the generic point). -/
noncomputable abbrev sftPointOfSpec (η : SAV.spec K E ⟶ X.toOver) : star E ⟶ X.sftBaseChange E :=
  ⟨pullback.lift (f := X.toSFT.π) (g := Sp.map (algebraMap K E)) η.left (𝟙 _)
      (by rw [Category.id_comp]; exact η.w), pullback.lift_snd _ _ _⟩

/-- The projective, geometrically connected Picard scheme as an abelian variety. -/
noncomputable abbrev picardAbVar [CharZero E] (D : AGp (Sp E))
    (hprop : IsProjective D.alg.π) (hconn : GeometricallyConnected D.alg.π) :
    SAV.AbVar E :=
  asAbVar D hprop hconn

end SectionConjecture.SmoothProjCurve

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

/-- On a geometric fibre of the Jacobian in Corollary 9.4 (`cor:full`), divisors on
the geometric function field give line bundles. The kernel consists of principal
divisors, and every point of the represented Picard scheme has a degree-zero lift.
The prescribed identification of places can be the one from the valuative criterion. -/
theorem geometric_divisor_classes {k K L : Type} [Field k] [Field K] [Field L] [Algebra K L]
    (hL : TauCeti.IsFunctionField K L)
    {X : SchFT k} {Y : SchFT K} {q : star k ⟶ X} {D : AGp (Sp k)}
    {P : Lines X (PicCore.over D.alg)} {s : (Sp k).pt K}
    [Smooth X.π] [IsProper X.π] [GeometricallyConnected X.π]
    [IsProper D.alg.π] [GeometricallyConnected D.alg.π]
    (r : RepresentsZero X q D P) (hd : Order.krullDim X.X = 1)
    (c : SFT.Cart s.hom Y X) [IsIntegral Y.X] [AlgebraicGeometry.IsNoetherian Y.X]
    (reg : ∀ z, IsRegularLocalRing (Y.X.Os z)) (hd' : Order.krullDim Y.X ≤ 1)
    (e : TauCeti.Place K L ≃ Y.X.PrimeDiv) (t : L ≃+* Y.X.functionField)
    (he : ∀ R : TauCeti.Place K L, R.degree = Y.π.residueDegree (e R).val)
    (ht : ∀ (R : TauCeti.Place K L) (f : L), f ≠ 0 → R.ord f = Y.X.ord (t f) (e R).val) :
    ∃ φ : TauCeti.Divisor K L →+ Y.X.Pic,
      (∀ R, φ (Finsupp.single R 1) = Scheme.WeilDiv.toPic reg (Finsupp.single (e R) 1)) ∧
      (∀ E, φ E = 0 → ∃ f : Lˣ, TauCeti.Divisor.principal hL f = E) ∧
      ∀ a, ∃ E, TauCeti.Divisor.degree E = 0 ∧ φ E = r.onPt c a := by
  have : IsProper Y.π := MorphismProperty.of_isPullback (P := @IsProper) c.pb inferInstance
  let d : TauCeti.Divisor K L ≃+ Y.X.WeilDiv := Finsupp.domCongr e
  have ds (R : TauCeti.Place K L) (n : ℤ) :
      d (Finsupp.single R n) = Finsupp.single (e R) n := by
    exact Finsupp.equivMapDomain_single e R n
  have hdeg (E : TauCeti.Divisor K L) :
      TauCeti.Divisor.degree E = Scheme.WeilDiv.degree Y.π (d E) := by
    induction E using Finsupp.induction_linear with
    | zero => simp
    | add E E' h h' => rw [map_add, h, h', map_add, map_add]
    | single R n =>
      rw [ds, TauCeti.Divisor.degree_single, Scheme.WeilDiv.degree_single,
        pointDegree_eq_residueDegree, he]
  refine ⟨(Scheme.WeilDiv.toPic reg).comp d.toAddMonoidHom,
    fun R ↦ congrArg (Scheme.WeilDiv.toPic reg) (ds R 1), ?_, ?_⟩
  · intro E hE
    obtain ⟨f, hf⟩ := (principal_iff_toPic_eq_zero reg (d E)).mp hE
    let u : Lˣ := Units.map (t.symm : Y.X.functionField →* L) f
    refine ⟨u, Finsupp.ext fun R ↦ ?_⟩
    have hu : t (u : L) = (f : Y.X.functionField) := t.apply_symm_apply _
    calc
      _ = R.ord (u : L) := TauCeti.Divisor.coeff_principal hL u R
      _ = (d E) (e R) := by rw [ht R u u.ne_zero, hu, hf]
      _ = E R := by simp [d, Finsupp.domCongr_apply]
  · intro a
    obtain ⟨E, hE⟩ := Scheme.WeilDiv.toPic_surjective reg (r.onPt c a)
    obtain ⟨E, rfl⟩ := d.surjective E
    refine ⟨E, ?_, hE⟩
    rw [hdeg, ← Scheme.WeilDiv.degree_toPic _ hd' reg, hE]
    exact (r.range_iff_degree hd c _).mp ⟨a, rfl⟩

end SectionConjecture.SmoothProjCurve
