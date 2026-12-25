import SectionConjecture.PartI.AbelKummer
import SectionConjecture.PartI.AbelFibreCount
import SectionConjecture.PartI.AbelSpecialization
import OAI.NumberTheory.ShaAV.Statement.Points
import TauCeti.FieldTheory.FunctionField.Frobenius
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import Mathlib.FieldTheory.IsSepClosed

/-!
# Abel sums of principal divisors

First descend the sum over embeddings by finite Galois descent. Over the rational
function field this trace is constant if all rational curves in the target are constant.
Specializing at zero and infinity and counting with ramification indices then gives
vanishing on the divisor of any separating function. Finally every nonzero function
is a quotient of two separating functions.
-/

namespace SectionConjecture.AbelKummer

/-- Finite Galois descent: an `M`-point fixed by all `K`-automorphisms of `M` comes from a
`K`-point. -/
theorem exists_map_eq_of_fixed {k K M : Type} [Field k] [Field K] [Field M]
    [Algebra k K] [Algebra k M] [Algebra K M] [IsScalarTower k K M] [IsGalois K M]
    (A : SAV.AbVar k) (P : A.Point M)
    (h : ∀ g : M ≃ₐ[K] M, A.map (AlgHom.restrictScalars k g.toAlgHom) P = P) :
    ∃ t : A.Point K, A.map (IsScalarTower.toAlgHom k K M) t = P :=
  SAV.spec_descent_of_fixed (X := A.sch) (IsScalarTower.toAlgHom k K M)
    (fun g : M ≃ₐ[K] M ↦ AlgHom.restrictScalars k g.toAlgHom)
    (fun x hx ↦ by
      have hmem : x ∈ Set.range (algebraMap K M) :=
        (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun g ↦ hx g
      obtain ⟨y, hy⟩ := hmem
      exact ⟨y, hy⟩)
    P h

/-- The trace of an `L`-point of an abelian variety: the sum of its images under all
`K`-embeddings `L → M`, with `M / K` finite Galois, is the image of a `K`-point. -/
theorem exists_map_eq_sum_embeddings {k K L M : Type}
    [Field k] [Field K] [Field L] [Field M]
    [Algebra k K] [Algebra k L] [Algebra k M] [Algebra K L] [Algebra K M]
    [IsScalarTower k K L] [IsScalarTower k K M]
    [FiniteDimensional K L] [IsGalois K M]
    (A : SAV.AbVar k) (p : A.Point L) :
    ∃ t : A.Point K, A.map (IsScalarTower.toAlgHom k K M) t =
      ∑ σ : L →ₐ[K] M, A.map (σ.restrictScalars k) p := by
  refine exists_map_eq_of_fixed A _ fun g ↦ ?_
  rw [map_sum]
  refine Fintype.sum_equiv
    (AlgEquiv.arrowCongr (AlgEquiv.refl : L ≃ₐ[K] L) g) _ _ fun σ ↦ ?_
  have hcomp : (AlgHom.restrictScalars k g.toAlgHom).comp (AlgHom.restrictScalars k σ) =
      AlgHom.restrictScalars k
        (AlgEquiv.arrowCongr (AlgEquiv.refl : L ≃ₐ[K] L) g σ) :=
    AlgHom.ext fun _ ↦ rfl
  calc
    A.map (AlgHom.restrictScalars k g.toAlgHom) (A.map (AlgHom.restrictScalars k σ) p)
        = A.map ((AlgHom.restrictScalars k g.toAlgHom).comp
            (AlgHom.restrictScalars k σ)) p :=
      (A.map_comp (AlgHom.restrictScalars k g.toAlgHom)
        (AlgHom.restrictScalars k σ) p).symm
    _ = A.map (AlgHom.restrictScalars k
          (AlgEquiv.arrowCongr (AlgEquiv.refl : L ≃ₐ[K] L) g σ)) p := by
      rw [hcomp]

/-- Over an algebraically closed field of any characteristic, a function having order one at some
place is transcendental, and the function field is separable over the subfield it generates. -/
private theorem transcendental_and_isSeparable_adjoin_of_ord_eq_one
    {k : Type} {L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : TauCeti.IsFunctionField k L) (p : ℕ) [ExpChar L p]
    (Q : TauCeti.Place k L) (x : Lˣ) (hx : Q.ord (x : L) = 1) :
    Transcendental k (x : L) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k {(x : L)}) L := by
  cases (inferInstance : ExpChar L p) with
  | zero =>
    have hxt : Transcendental k (x : L) := by
      intro halg
      have hzero : TauCeti.Divisor.principal hL x = 0 :=
        TauCeti.Divisor.principal_eq_zero_of_isAlgebraic hL halg
      have hmem : Q ∈ (TauCeti.Divisor.principal hL x).support :=
        (TauCeti.Divisor.mem_support_principal_iff hL).mpr (by rw [hx]; exact one_ne_zero)
      simp [hzero] at hmem
    have : CharZero (IntermediateField.adjoin k {(x : L)}) :=
      (algebraMap (IntermediateField.adjoin k {(x : L)}) L).charZero
    have : FiniteDimensional (IntermediateField.adjoin k {(x : L)}) L :=
      hL.finiteDimensional_adjoin hxt
    exact ⟨hxt, inferInstance⟩
  | prime hp =>
    refine hL.transcendental_and_isSeparable_adjoin_of_not_dvd_ord Q.valuation p ?_
    intro hdvd
    have hdvd' : (p : ℤ) ∣ Q.ord (x : L) := hdvd
    rw [hx] at hdvd'
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd'
    have htwo : 2 ≤ p := hp.two_le
    omega

/-- If the sum map attached to an arbitrary function `α` on places kills the divisors of all
separating functions, then it kills all principal divisors. The base field is algebraically closed
of any characteristic. -/
theorem abelSum_principal_eq_zero_of_forall_separating
    {k : Type} {L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    (hL : TauCeti.IsFunctionField k L) {A : Type} [AddCommGroup A]
    (α : TauCeti.Place k L → A)
    (h : ∀ f : Lˣ, Transcendental k (f : L) →
      Algebra.IsSeparable (IntermediateField.adjoin k {(f : L)}) L →
        abelSum α (TauCeti.Divisor.principal hL f) = 0) :
    ∀ f : Lˣ, abelSum α (TauCeti.Divisor.principal hL f) = 0 := by
  intro f
  obtain ⟨p, hp⟩ := ExpChar.exists L
  have : Infinite (TauCeti.Place k L) := TauCeti.Place.infinite hL
  obtain ⟨Q, hQ⟩ :=
    Infinite.exists_notMem_finset (TauCeti.Divisor.principal hL f).support
  have hfQ : Q.ord (f : L) = 0 := by
    by_contra hne
    exact hQ ((TauCeti.Divisor.mem_support_principal_iff hL).mpr hne)
  obtain ⟨u, hu⟩ : ∃ u : Lˣ, Q.ord (u : L) = 1 := by
    obtain ⟨u, hu0, hu⟩ := Q.exists_ne_zero_ord_eq 1
    exact ⟨Units.mk0 u hu0, hu⟩
  have hfu : Q.ord ((f * u : Lˣ) : L) = 1 := by
    rw [Units.val_mul, Q.ord_mul f.ne_zero u.ne_zero, hfQ, hu, zero_add]
  obtain ⟨hut, hus⟩ :=
    transcendental_and_isSeparable_adjoin_of_ord_eq_one hL p Q u hu
  obtain ⟨hfut, hfus⟩ :=
    transcendental_and_isSeparable_adjoin_of_ord_eq_one hL p Q (f * u) hfu
  have h1 : abelSum α (TauCeti.Divisor.principal hL u) = 0 := h u hut hus
  have h2 : abelSum α (TauCeti.Divisor.principal hL (f * u)) = 0 := h (f * u) hfut hfus
  rw [TauCeti.Divisor.principal_mul, map_add, h1, add_zero] at h2
  exact h2

open TauCeti.AlgebraicGeometry (WeilDivisor)

variable {k K L : Type} [Field k] [Field K] [Field L] [IsAlgClosed k]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]

/-- Over a separating parameter, summing specializations with ramification
multiplicities gives one point independent of the fibre, provided the trace
over the parameter field is constant. -/
theorem exists_abelSum_conorm_ofPoint_eq [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hK : TauCeti.IsFunctionField k K) (hL : TauCeti.IsFunctionField k L)
    (A : SAV.AbVar k) (p : A.Point L) (α : TauCeti.Place k L → A.Point k)
    (hα : ∀ R, SpecializesAt A p R (α R))
    (hconst : ∀ t : A.Point K, ∃ y : A.Point k, t = A.map (Algebra.ofId k K) y) :
    ∃ y : A.Point k, ∀ P : TauCeti.Place k K,
      abelSum α (TauCeti.Divisor.conorm k L (WeilDivisor.ofPoint P)) = y := by
  classical
  let Ω := SeparableClosure K
  let σ : L →ₐ[K] Ω := IsSepClosed.lift
  let : Algebra L Ω := σ.toRingHom.toAlgebra
  have : IsScalarTower K L Ω := .of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  let M := IntermediateField.normalClosure K L Ω
  let ι := IsScalarTower.toAlgHom K L M
  let : Algebra k M := ((algebraMap K M).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k M := .of_algebraMap_eq fun x ↦ by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
  have hM : TauCeti.IsFunctionField k M := hK.finite_extension
  obtain ⟨t, ht⟩ := exists_map_eq_sum_embeddings (M := M) (K := K) A p
  obtain ⟨y, rfl⟩ := hconst t
  rw [← A.map_comp, show (IsScalarTower.toAlgHom k K M).comp (Algebra.ofId k K) =
    Algebra.ofId k M from Subsingleton.elim _ _] at ht
  refine ⟨y, fun P ↦ ?_⟩
  obtain ⟨V, hV⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hK hM P
  change V.restrict k K = P at hV
  let s := (TauCeti.Place.finite_setOf_restrict_eq (k' := k) (F' := L) k K P).toFinset
  have hs : ∀ Q : TauCeti.Place k L, Q ∈ s ↔ Q.restrict k K = V.restrict k K := by
    intro Q
    rw [hV]
    exact Set.Finite.mem_toFinset _
  have h := sum_eq_of_specializesAt hM A p y (fun σ : L →ₐ[K] M ↦ σ.restrictScalars k)
    V (fun σ ↦ comapPlace V σ) α hα
    (fun σ ↦ ⟨comapPlaceIntegers V σ, comp_comapPlaceIntegers V σ⟩) ht
  rw [sum_comapPlace_eq_sum_ramificationIdx hK hL ι V hs] at h
  rw [TauCeti.Divisor.conorm_ofPoint, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro Q _
  rw [map_zsmul, WeilDivisor.ofPoint, abelSum_single, one_smul, natCast_zsmul]

/-- A point over the function field of a curve has Abel sum zero on every
principal divisor if the abelian variety has no nonconstant rational curves. -/
theorem abelSum_principal_of_specializesAt
    (hL : TauCeti.IsFunctionField k L)
    (A : SAV.AbVar k) (p : A.Point L) (α : TauCeti.Place k L → A.Point k)
    (hα : ∀ R, SpecializesAt A p R (α R))
    (hconst : ∀ t : A.Point (RatFunc k), ∃ y : A.Point k,
      t = A.map (Algebra.ofId k (RatFunc k)) y) :
    ∀ f : Lˣ, abelSum α (TauCeti.Divisor.principal hL f) = 0 := by
  apply abelSum_principal_eq_zero_of_forall_separating hL α
  intro f hf hs
  let : Algebra (RatFunc k) L := TauCeti.ratFuncAlgebraOfTranscendental hf
  have : IsScalarTower k (RatFunc k) L := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hf
  have : FiniteDimensional (RatFunc k) L := TauCeti.isFunctionField_iff_functionField.mp hL
  have : Algebra.IsSeparable (RatFunc k) L := TauCeti.isSeparable_ratFuncAlgebraOfTranscendental hf
  have hK := TauCeti.IsFunctionField.ratFunc k
  obtain ⟨y, hy⟩ := exists_abelSum_conorm_ofPoint_eq hK hL A p α hα hconst
  have he : f = Units.map (algebraMap (RatFunc k) L : RatFunc k →* L)
      (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero) :=
    Units.ext (TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hf).symm
  rw [he, ← TauCeti.Divisor.conorm_principal k L hK hL, TauCeti.Divisor.principal_X,
    map_sub, map_sub, hy, hy, sub_self]

end SectionConjecture.AbelKummer
