import SectionConjecture.PartI.PicardEvaluation
import SectionConjecture.PartI.AbelDifference
import SectionConjecture.PartI.AbelClass
import SectionConjecture.PartI.DiagonalCentre

/-!
# The Abel map on geometric divisor classes

Use the Picard realization to compute the kernel and image on degree-zero divisors.
This supports the Abel tests in Lemma 9.3 (`lem:fibre`).
-/

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open SectionConjecture.PicBaseChange SectionConjecture.AbelKummer


variable {K E k L : Type} [Field K] [Field E] [CharZero E] [Field k] [IsAlgClosed k]
  [Algebra K E] [Algebra K k] [Algebra E k] [IsScalarTower K E k]
  [Field L] [Algebra k L]

open scoped CategoryTheory.MonObj

set_option maxHeartbeats 400000 in
/-- The Abel map on the geometric curve realizes its degree-zero divisor
classes on points, with principal kernel (Lemma 9.3, `lem:fibre`). -/
theorem exists_geometric_abel_classes (X : SmoothProjCurve K) (ξ : SAV.spec K E ⟶ X.toOver)
    (hL : TauCeti.IsFunctionField k L) {Y : SchFT k}
    (c : SFT.Cart (SAV.spec E k).hom Y (X.sftBaseChange E))
    [IsIntegral Y.X] [AlgebraicGeometry.IsNoetherian Y.X]
    (reg : ∀ z, IsRegularLocalRing (Y.X.Os z)) (hd : Order.krullDim Y.X ≤ 1)
    (e : TauCeti.Place k L ≃ Y.X.PrimeDiv) (t : L ≃+* Y.X.functionField)
    (he : ∀ R : TauCeti.Place k L, R.degree = Y.π.residueDegree (e R).val)
    (ht : ∀ (R : TauCeti.Place k L) (f : L), f ≠ 0 → R.ord f = Y.X.ord (t f) (e R).val)
    (y : TauCeti.Place k L → (SAV.spec K k ⟶ X.toOver))
    (hy : ∀ R, (e R).val =
      (cartLift c (bcPoint X (IsScalarTower.toAlgHom K E k) (y R))).hom (⊥ : PrimeSpectrum k))
    (P : TauCeti.Place k L) (hP : y P = SAV.specMap (IsScalarTower.toAlgHom K E k) ≫ ξ) :
    ∃ (A : SAV.AbVar E) (ψ : X.baseChange E ⟶ A.sch),
      let α := fun R ↦ relativeAbelValue A ψ (y R)
      (∀ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 → abelSum α D = 0 →
        ∃ f : Lˣ, TauCeti.Divisor.principal hL f = D) ∧
      ∀ a : A.Point k, ∃ D : TauCeti.Divisor k L,
        TauCeti.Divisor.degree D = 0 ∧ abelSum α D = a := by
  let q := X.sftPointOfSpec E ξ
  let i := (SAV.spec E k).hom
  let s : (Sp E).pt k := ⟨i⟩
  let incl := IsScalarTower.toAlgHom K E k
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨J, M, hp, hc, r, ψ, hψ⟩ := X.exists_picardAbel_sftBaseChange E q
  have : IsProper J.alg.π := hp.isProper
  have : GeometricallyConnected J.alg.π := hc
  let A := picardAbVar E J hp hc
  let ψ' : X.baseChange E ⟶ A.sch := Over.homMk ψ.left (Over.w ψ)
  let sec : A.Point k ≃+ Sec J i := (Sec.pushOver (E := J) (s := i)).symm
  let j := (r.onField c).comp sec.toAddMonoidHom
  have hj : Function.Injective j := (r.onField_injective c).comp sec.injective
  have hdE : Order.krullDim (X.sftBaseChange E).X = 1 := by
    change Order.krullDim (X.baseChangeModel E).toOver.left = 1
    rw [← Scheme.topologicalKrullDim_eq]
    exact (X.baseChangeModel E).dim_eq_one
  obtain ⟨φ, hφ, hker, hsurj⟩ :=
    geometric_divisor_classes (s := s) hL r hdE c reg hd e t he ht
  refine ⟨A, ψ', abelSum_classes hL _ j hj φ (φ (Finsupp.single P 1)) ?_ hker ?_⟩
  · intro R
    have hsec : sec (relativeAbelValue A ψ' (y R)) =
        (secOver J (Over.mk i)).symm (bcPoint X incl (y R) ≫ ψ) := by
      apply (secOver J (Over.mk i)).eq_symm_apply.mpr
      exact Over.OverMorphism.ext rfl
    have hbase : (e P).val = (cartBase c q).hom (⊥ : PrimeSpectrum k) := by
      rw [hy, hP, cartLift_hom_eq_cartBase c (q := q) (bcPoint_base_left X incl ξ)]
    change r.onField c (sec _) = _
    rw [hsec, hφ, hφ, ← map_sub]
    exact hψ c reg _ _ (cartBase_hom c q) (e R) (e P) (hy R) hbase
  · intro a
    obtain ⟨D, hD, h⟩ := hsurj (Sec.toPt (sec a))
    refine ⟨D, hD, h.trans ?_⟩
    change r.onField c (Sec.toPt.symm (Sec.toPt (sec a))) = _
    rw [AddEquiv.symm_apply_apply]
    rfl

end SectionConjecture.SmoothProjCurve
