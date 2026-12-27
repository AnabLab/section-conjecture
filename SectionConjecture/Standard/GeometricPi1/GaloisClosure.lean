import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.IntegralDimension
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import SectionConjecture.Curves.FunctionField
import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.Standard.GaloisCurveCover
import SectionConjecture.Standard.GeometricPi1.ConstantField
import SectionConjecture.Standard.GeometricPi1.EtaleInertia

/-!
# The Galois closure of a finite étale cover of a curve

Let `X` be a smooth projective curve over an algebraically closed field `k` of characteristic zero
and `Y → X` a finite étale cover with `Y` connected. Then `Y` is a smooth projective curve
(`exists_smoothProjCurve_of_finiteEtale`), and the Galois closure `N` of its function field over
the function field of `X` is unramified: no nontrivial automorphism fixes a place
(`exists_galoisClosure`). So `N` gives a finite étale Galois cover of `X` that dominates `Y`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality.Construction
  OAI.ArithmeticGeometry.OrdinaryLocus.Openness.IntegralDimension.Construction
open scoped Pointwise

namespace SectionConjecture.Standard.GeometricPi1

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [CharZero k] in
/-- A connected finite étale cover of a smooth projective curve is a smooth projective curve. -/
theorem exists_smoothProjCurve_of_finiteEtale (X : SmoothProjCurve k) (Y : Over (Spec (.of k)))
    (p : Y ⟶ X.toOver) [IsFinite p.left] [Etale p.left] [ConnectedSpace Y.left] :
    ∃ C : SmoothProjCurve k, C.toOver = Y := by
  have hp : p.left ≫ X.toOver.hom = Y.hom := Over.w p
  have : Smooth Y.hom := by rw [← hp]; infer_instance
  have : IsProper Y.hom := by rw [← hp]; infer_instance
  have : GeometricallyConnected Y.hom :=
    (Scheme.Hom.geometricallyConnected_iff_of_algClosed Y.hom).mpr
      inferInstance
  have : GeometricallyIntegral Y.hom :=
    proper_smooth_geometricallyIntegral_of_geometricallyConnected _
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : Surjective p.left := by
    have hopen : IsOpen (Set.range p.left) := p.left.isOpenMap.isOpen_range
    have hclosed : IsClosed (Set.range p.left) := p.left.isClosedMap.isClosed_range
    refine ⟨Set.range_eq_univ.mp ?_⟩
    exact IsClopen.eq_univ ⟨hclosed, hopen⟩ (Set.range_nonempty _)
  exact ⟨{ toOver := Y, dim_eq_one :=
    (topologicalKrullDim_eq_of_integral_surjective p.left).trans X.dim_eq_one }, rfl⟩

omit [IsAlgClosed k] [CharZero k] in
/-- A flat point of an integral scheme over a field factors through the generic point. -/
theorem exists_ringHom_of_flat {X : Scheme.{0}} [IsIntegral X] {L E : Type} [Field L] [Field E]
    (η : Spec (.of L) ⟶ X) [Flat η] [Mono η] (z : Spec (.of E) ⟶ X) [Flat z] :
    ∃ φ : L →+* E, z = Spec.map (CommRingCat.ofHom φ) ≫ η := by
  obtain ⟨u, hu, hu'⟩ := SmoothProjCurve.exists_stalk_spec_map η
  have hz : z (IsLocalRing.closedPoint E) = genericPoint X := by
    obtain ⟨s, _, hs⟩ := Flat.generalizingMap z
      (genericPoint_specializes (z (IsLocalRing.closedPoint E)))
    exact (congrArg z (Subsingleton.elim _ s)).trans hs
  have hfac : ∃ v : X.presheaf.stalk (z (IsLocalRing.closedPoint E)) ⟶ CommRingCat.of E,
      Spec.map v ≫ X.fromSpecStalk _ = z :=
    ⟨Scheme.stalkClosedPointTo z, Scheme.Spec_stalkClosedPointTo_fromSpecStalk z⟩
  rw [hz] at hfac
  obtain ⟨v, hv⟩ := hfac
  have := (isIso_SpecMap_iff).mp hu
  have : IsIso u := (ConcreteCategory.isIso_iff_bijective u).mpr this
  refine ⟨(inv u ≫ v).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, ← hu', Spec.map_comp, Category.assoc, ← hv]
  congr 1
  rw [← Spec.map_comp_assoc, IsIso.hom_inv_id]
  simp

variable {L : Type} [Field L] [Algebra k L]

/-- **The Galois closure of a finite étale cover is unramified.** -/
theorem exists_galoisClosure (hL : IsCurveFunctionField k L) (X : SmoothProjCurve k)
    (ηX : SAV.spec k L ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (Y : Over (Spec (.of k))) (p : Y ⟶ X.toOver) [IsFinite p.left] [Etale p.left]
    [ConnectedSpace Y.left] :
    ∃ (N : Type) (_ : Field N) (_ : Algebra k N) (_ : Algebra L N) (_ : IsScalarTower k L N)
      (_ : FiniteDimensional L N) (_ : IsGalois L N),
      (∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : k, algebraMap k N c ∈ V) →
        ∀ g : Gal(N/L), g • V = V → g = 1) ∧
      ∃ (P : SmoothProjCurve k) (ηP : SAV.spec k N ⟶ P.toOver) (r : P.toOver ⟶ X.toOver)
        (q : P.toOver ⟶ Y), (Flat ηP.left ∧ Mono ηP.left) ∧
        ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom k L N) ≫ ηX ∧ q ≫ p = r := by
  obtain ⟨C, rfl⟩ := exists_smoothProjCurve_of_finiteEtale X Y p
  obtain ⟨E, _, _, ηY, hE, hηY⟩ := C.exists_curveFunctionField
  obtain ⟨_, _⟩ := hηX
  obtain ⟨_, _⟩ := hηY
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  -- The extension of function fields `E/L`.
  obtain ⟨φ, hφ⟩ := exists_ringHom_of_flat ηX.left (ηY.left ≫ p.left)
  let := φ.toAlgebra
  have hcomp {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (a : A →+* B) (b : B →+* D) :
      Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom a) =
        Spec.map (CommRingCat.ofHom (b.comp a)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hinj {A B : Type} [CommRing A] [CommRing B] {a b : A →+* B}
      (h : Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom b)) : a = b :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  have hηXk : ηX.left ≫ X.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap k L)) := Over.w ηX
  have hηYk : ηY.left ≫ C.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap k E)) := Over.w ηY
  have hpk : p.left ≫ X.toOver.hom = C.toOver.hom := Over.w p
  have hkE : IsScalarTower k L E := by
    refine .of_algebraMap_eq' (hinj ?_)
    rw [← hηYk, ← hpk, ← Category.assoc, hφ, Category.assoc, hηXk, hcomp]
  have hLE : FiniteDimensional L E := by
    have : Algebra.EssFiniteType k E := IntermediateField.fg_top_iff.mp hE.fg
    have : Algebra.EssFiniteType L E := .of_comp k L E
    have h := trdeg_add_eq k L (A := E)
    rw [hL.trdeg_eq_one, hE.trdeg_eq_one] at h
    have h0 : Algebra.trdeg L E = 0 :=
      Cardinal.eq_of_add_eq_add_left (a := 1) (by rw [h, add_zero]) Cardinal.one_lt_aleph0
    have : Algebra.IsAlgebraic L E := trdeg_eq_zero_iff.mp h0
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  -- The Galois closure `N` of `E/L`, generated by the images of `E`.
  let M := AlgebraicClosure L
  let N := IntermediateField.normalClosure L E M
  have hNM : CharZero N := charZero_of_injective_algebraMap (algebraMap L N).injective
  have hgal : IsGalois L N := ⟨⟩
  have hN : IsCurveFunctionField k N := curve_of_finite_extension_of_isAlgClosed (E := L) hL
  let em (f : E →ₐ[L] M) : E →ₐ[L] N :=
    f.codRestrict N.toSubalgebra fun x ↦ f.fieldRange_le_normalClosure ⟨x, rfl⟩
  obtain ⟨f₀⟩ : Nonempty (E →ₐ[L] M) := ⟨IsAlgClosed.lift⟩
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hgal,
    fun V hV hVk g hg ↦ ?_, ?_⟩
  · -- `g` fixes the image of every embedding of `E`.
    have hNF := hN.isFunctionField
    have hgk (c : k) : g (algebraMap k N c) = algebraMap k N c := by
      rw [IsScalarTower.algebraMap_apply k L N]; exact g.commutes _
    have hfix (f : E →ₐ[L] M) (x : E) : g (em f x) = em f x := by
      have hyp : (Spec.map (CommRingCat.ofHom (em f : E →+* N)) ≫ ηY.left) ≫ p.left =
          Spec.map (CommRingCat.ofHom (algebraMap L N)) ≫ ηX.left := by
        rw [Category.assoc, hφ, ← Category.assoc, hcomp]
        congr 3
        exact (em f).comp_algebraMap
      have : IsProper (p.left ≫ X.toOver.hom) := by rw [hpk]; infer_instance
      have h1 := specMap_comp_eq_of_inertia (N := N) p.left X.toOver.hom
        (Spec.map (CommRingCat.ofHom (em f : E →+* N)) ≫ ηY.left) (by
          rw [Category.assoc, hpk, hηYk, hcomp]
          congr 2
          exact ((em f).restrictScalars k).comp_algebraMap)
        V hVk (g : N →+* N) hgk
        (fun x hx ↦ (apply_mem_iff_of_smul_eq hg x).mpr hx)
        (fun x hx ↦ sub_mem_nonunits_of_stabilizer hV hVk (g : N →+* N) hgk
          (apply_mem_iff_of_smul_eq hg) hx) (by
          rw [hyp, ← Category.assoc, hcomp]
          congr 3
          exact (g : N →ₐ[L] N).comp_algebraMap)
      rw [← Category.assoc, hcomp, cancel_mono] at h1
      exact DFunLike.congr_fun (hinj h1) x
    have hle : N ≤ (IntermediateField.fixedField (Subgroup.zpowers g)).map N.val := by
      refine iSup_le fun f ↦ ?_
      rintro _ ⟨x, rfl⟩
      refine ⟨em f x, ?_, rfl⟩
      rintro ⟨_, n, rfl⟩
      exact MulAction.mem_stabilizer_iff.mp
        ((MulAction.stabilizer Gal(N/L) (em f x)).zpow_mem (x := g) (hfix f x) n)
    refine AlgEquiv.ext fun x ↦ ?_
    obtain ⟨y, hy, hyx⟩ := hle x.2
    obtain rfl : y = x := Subtype.ext hyx
    exact hy ⟨g, Subgroup.mem_zpowers g⟩
  · obtain ⟨P, ηP, hηP⟩ := hN.exists_smoothProjCurve
    obtain ⟨r, hr, hru⟩ := exists_unique_model_hom P X ηP hηP ηX ⟨‹_›, ‹_›⟩
      (IsScalarTower.toAlgHom k L N)
    obtain ⟨q, hq, -⟩ := exists_unique_model_hom P C ηP hηP ηY ⟨‹_›, ‹_›⟩
      ((em f₀).restrictScalars k)
    refine ⟨P, ηP, r, q, hηP, hr, hru _ ?_⟩
    change ηP ≫ q ≫ p = _
    rw [← Category.assoc, hq, Category.assoc]
    ext1
    change Spec.map (CommRingCat.ofHom (em f₀ : E →+* N)) ≫ ηY.left ≫ p.left =
      Spec.map (CommRingCat.ofHom (algebraMap L N)) ≫ ηX.left
    rw [hφ, ← Category.assoc, hcomp]
    congr 3
    exact (em f₀).comp_algebraMap

end SectionConjecture.Standard.GeometricPi1
