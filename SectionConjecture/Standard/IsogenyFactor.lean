import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.AbelianVarieties.Subvariety.Component
import SectionConjecture.LogBound.Extension.Models
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Quasi
import OAI.AlgebraicGeometry.Picard.Homomorphisms.GroupRigidity
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# Multiplication by `n` factors through a surjection whose kernel it kills

Over an algebraically closed field of characteristic zero, let `f : A(k) → Q(k)` be surjective
and represented by a morphism `φ : A → Q`. If `n` kills the kernel of `f`, then `n_A = g ∘ f`
for a represented `g`. This is Milne, *Abelian Varieties* (v2.00), Remark 8.6, with `Q` the
fppf quotient of `A` by the kernel of `φ`.

The proof passes to openai/math's group schemes `AGp`. Rigidity makes `φ` a homomorphism,
`φ` is surjective because its closed image contains every rational point, and a surjective
homomorphism of abelian varieties is flat (`IsogenyTheory.flat`). Cartier's theorem
(`AGp.cartier`) makes the scheme-theoretic kernel smooth, hence reduced, so `n` kills it
because it kills its rational points. Then `n` factors through the fppf quotient
(`AGp.Hom.factor_quot`).
-/

open SAV CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open scoped MonObj

namespace SectionConjecture.Standard.IsogenyFactor

open AV LogBound.Vertical

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Equality on rational points detects maps out of a reduced scheme of finite type. Copied
from the private `hom_ext_geometric` of `Standard/Endomorphisms.lean`, with `K = F = k`. -/
private theorem hom_ext_geometric {X Y : Scheme} (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [AlgebraicGeometry.IsReduced X]
    (t : Y ⟶ Spec (.of k)) [IsSeparated t] (u v : X ⟶ Y)
    (hu : u ≫ t = s) (hv : v ≫ t = s)
    (he : ∀ x : Spec (.of k) ⟶ X, x ≫ s = (spec k k).hom → x ≫ u = x ≫ v) : u = v := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  refine ext_of_fromSpecResidueField_eq u v t (closedPoints X)
    (dense_iff_closure_eq.mpr closure_closedPoints) ?_ (hu.trans hv.symm)
  intro x hx
  have hx' : IsClosed {x} := hx
  let a := Spec.preimage (X.fromSpecResidueField x ≫ s)
  let : Algebra k (X.residueField x) := a.hom.toAlgebra
  have hfin : IsFinite (X.fromSpecResidueField x ≫ s) := by
    rw [isClosed_singleton_iff_isClosedImmersion] at hx'
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  have hi : Algebra.IsIntegral k (X.residueField x) := by
    rw [Algebra.isIntegral_def]
    change a.hom.IsIntegral
    rw [← IsIntegralHom.SpecMap_iff]
    simp only [a, Spec.map_preimage]
    infer_instance
  let e : (X.residueField x) →ₐ[k] k := IsAlgClosed.lift
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hj : j ≫ X.fromSpecResidueField x ≫ s = (spec k k).hom := by
    rw [← Spec.map_preimage (X.fromSpecResidueField x ≫ s), ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext e.comp_algebraMap)
  rw [← cancel_epi j, ← Category.assoc, ← Category.assoc]
  exact he _ (by rw [Category.assoc]; exact hj)

private theorem hom_ext_points {A B : AbVar k} (g h : A.sch ⟶ B.sch)
    (he : ∀ x : A.Point k, Additive.toMul x ≫ g = Additive.toMul x ≫ h) : g = h := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  apply Over.OverMorphism.ext
  refine hom_ext_geometric A.sch.hom B.sch.hom _ _ g.w h.w ?_
  intro x hx
  exact congrArg Over.Hom.left (he (Additive.ofMul (Over.homMk x hx)))

variable {A Q : AbVar k} {f : A.Point k →+ Q.Point k} {φ : A.sch ⟶ Q.sch}

/-- A morphism inducing a homomorphism on rational points is a homomorphism, by rigidity. -/
theorem isMonHom_of_points (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ) :
    IsMonHom φ := by
  have : GrpObj (Over.mk A.sch.hom) := A.group
  have : Smooth A.sch.hom := smooth_of_grpObj A.sch.hom
  have : GeometricallyConnected A.sch.hom := A.toTC.geometricallyConnected
  have h1 : (1 : A.sch ⟶ A.sch) ≫ φ = 1 := by
    apply hom_ext_points
    intro x
    rw [← Category.assoc, MonObj.comp_one, MonObj.comp_one]
    exact (hφ 0).symm.trans (congrArg Additive.toMul (map_zero f))
  apply OAI.AlgebraicGeometry.Picard.Homomorphisms.GroupRigidity.Construction.pointed_isMonHom
  simpa only [← Category.assoc, MonObj.comp_one, MonObj.one_eq_one] using
    congrArg (η[A.sch] ≫ ·) h1

/-- A proper morphism that is surjective on rational points is surjective. -/
theorem surjective_of_points (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ)
    (hsurj : Function.Surjective f) : Surjective φ.left := by
  have : IsProper (φ.left ≫ Q.sch.hom) := by rw [φ.w]; infer_instance
  have : IsProper φ.left := IsProper.of_comp _ Q.sch.hom
  refine ⟨Set.range_eq_univ.mp (Set.univ_subset_iff.mp ?_)⟩
  refine closed_subset_of_points isClosed_univ φ.left.isClosedMap.isClosed_range
    fun y _ => ?_
  obtain ⟨x, rfl⟩ := hsurj y
  refine ⟨AV.image x, ?_⟩
  unfold AV.image
  rw [hφ]
  rfl

omit [IsAlgClosed k] in
private theorem model_group (A : AbVar k) : (model A).overGrp = A.group := by
  have : IsSFT A.sch.hom := AGp.isSFT_of_over_field A.sch
  exact AGp.overGrp_fromCommOver A.sch

omit [IsAlgClosed k] in
/-- A homomorphism of the group schemes of abelian varieties is a homomorphism of their models. -/
theorem exists_agpHom (φ : A.sch ⟶ Q.sch) [IsMonHom φ] :
    ∃ F : model A ⟶ model Q, F.asOver = φ := by
  have h : @IsMonHom _ _ _ A.sch Q.sch (model A).overGrp.toMonObj
      (model Q).overGrp.toMonObj φ := by
    rw [model_group A, model_group Q]
    infer_instance
  exact @AGp.exists_asOver _ (model A) (model Q) φ h

omit [IsAlgClosed k] in
/-- The model of a morphism representing `f` acts on rational points as `f`. -/
theorem pt_points (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ)
    {F : model A ⟶ model Q} (hF : F.asOver = φ) (x : A.Point k) :
    F.pt (base k k) (points A k x) = points Q k (f x) := by
  change F.pt (base k k) ((model A).evalOver (base k k) (Additive.toMul x)) =
    (model Q).evalOver (base k k) (Additive.toMul (f x))
  rw [← AGp.evalOver_asOver, hF]
  exact congrArg ((model Q).evalOver (base k k)) (hφ x).symm

/-- In characteristic zero the scheme-theoretic kernel is reduced, by Cartier's theorem, so
`n` kills it once it kills its rational points. -/
private theorem kernel_nsmul [CharZero k]
    (hφ : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ φ)
    {F : model A ⟶ model Q} (hF : F.asOver = φ) {n : ℕ} (hker : ∀ x, f x = 0 → n • x = 0) :
    kernel.ι F ≫ (n • 𝟙 (model A)) = 0 := by
  have := AGp.cartier (kernel F)
  have : IsReduced (kernel F).alg.X := Smooth.isReduced (kernel F).alg.π
  apply AGp.alg_injective
  apply SFT.Hom.ext_geom (base k k)
  intro p
  simp only [AGp.alg_pt]
  congr 1
  set z := (kernel.ι F).pt (base k k) (((kernel F).rawEquiv _).symm p)
  have hz : F.pt _ z = 0 := by
    have h := AGp.congr_pt (kernel.condition F) (((kernel F).rawEquiv _).symm p)
    rw [AGp.comp_pt, AGp.zero_pt, AddMonoidHom.comp_apply] at h
    exact h
  obtain ⟨a, ha⟩ := (points A k).surjective z
  rw [← ha, pt_points hφ hF] at hz
  have h0 : f a = 0 := (points Q k).injective (hz.trans (map_zero _).symm)
  simp only [AGp.comp_pt, AGp.nsmul_pt, AGp.id_pt, AGp.zero_pt, AddMonoidHom.comp_apply]
  change n • z = 0
  rw [← ha, ← map_nsmul, hker a h0, map_zero]

/-- **Multiplication by `n` factors through a surjection whose kernel it kills.** Over an
algebraically closed field of characteristic zero, a surjective represented homomorphism
`f : A(k) → Q(k)` whose kernel is killed by `n` has a represented `g : Q(k) → A(k)` with
`g ∘ f = n`. Milne, *Abelian Varieties* (v2.00, 2008), Remark 8.6 (p. 36). -/
theorem exists_comp_eq_nsmul [CharZero k] (hf : Represented f) (hsurj : Function.Surjective f)
    {n : ℕ} (hker : ∀ x, f x = 0 → n • x = 0) :
    ∃ g : Q.Point k →+ A.Point k, Represented g ∧ ∀ x, g (f x) = n • x := by
  obtain ⟨φ, hφ⟩ := hf
  have := isMonHom_of_points hφ
  obtain ⟨F, hF⟩ := exists_agpHom φ
  have hs : Surjective F.alg.hom := by
    rw [← AGp.asOver_left, hF]
    exact surjective_of_points hφ hsurj
  have : Flat F.alg.hom := AGp.IsogenyTheory.flat (model_abVar A) (model_abVar Q) F hs
  obtain ⟨U, hU⟩ := AGp.Hom.factor_quot F (n • 𝟙 (model A)) (kernel_nsmul hφ hF hker)
  let g : Q.Point k →+ A.Point k :=
    ((points A k).symm.toAddMonoidHom.comp (U.pt (base k k))).comp (points Q k).toAddMonoidHom
  have hg (y : Q.Point k) : points A k (g y) = U.pt (base k k) (points Q k y) := by
    simp [g]
  refine ⟨g, ⟨U.asOver, fun y => ?_⟩, fun x => ?_⟩
  · apply ((model A).evalOver (base k k)).injective
    change points A k (g y) = _
    rw [hg]
    exact (AGp.evalOver_asOver U (Additive.toMul y)).symm
  · apply (points A k).injective
    rw [hg, ← pt_points hφ hF, map_nsmul]
    simpa using AGp.congr_pt hU (points A k x)

end

end SectionConjecture.Standard.IsogenyFactor
