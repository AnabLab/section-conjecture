import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Generic points below an isolated special point

The residue field at the zero ideal of a domain is a fraction field.
Quasi-finiteness at the closed point suffices for finiteness of the residue
field of every generalization over the zero ideal.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.IsolatedSolution

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- A closed point is isolated in its fibre if it has no proper generalization
in that fibre. Only this step uses finite type. -/
private theorem quasiFiniteAt_of_isolated_special_point [Algebra.FiniteType R B]
    (m : Ideal B) [m.IsMaximal]
    (hisol : ∀ J : Ideal B, J.IsPrime → J ≤ m → J.under R = m.under R → J = m) :
    Algebra.QuasiFiniteAt R m := by
  let p := m.under R
  let q : p.primesOver B := ⟨m, inferInstance, inferInstance⟩
  let e := PrimeSpectrum.primesOverOrderIsoFiber R B p
  have hmax : IsMax (e q) := by
    intro y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    apply e.monotone
    exact (‹m.IsMaximal›.eq_of_le z.2.1.ne_top (e.le_iff_le.mp hy)).ge
  have hmin : IsMin (e q) := by
    intro y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    apply e.monotone
    exact (hisol z.1 z.2.1 (e.le_iff_le.mp hy) z.2.2.1.symm).ge
  have : IsNoetherianRing (p.Fiber B) :=
    Algebra.FiniteType.isNoetherianRing p.ResidueField _
  have : IsJacobsonRing (p.Fiber B) := isJacobsonRing_of_finiteType (A := p.ResidueField)
  have hopen : IsOpen {e q} := by
    apply (PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing
      (e q)).out 1 3 rfl rfl |>.mpr
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal, ← PrimeSpectrum.isMax_iff,
      PrimeSpectrum.stableUnderGeneralization_singleton, ← PrimeSpectrum.isMin_iff]
    exact ⟨hmax, hmin⟩
  have : Algebra.QuasiFiniteAt p.ResidueField (e q).asIdeal :=
    Algebra.QuasiFiniteAt.of_isOpen_singleton (e q) hopen
  exact Algebra.QuasiFiniteAt.of_quasiFiniteAt_residueField p m (e q).asIdeal
    (congrArg Subtype.val (e.symm_apply_apply q))

variable [IsDomain R]

/-- Over a one-dimensional base, a proper generalization of a quasi-finite
point must be over the generic point of the base. -/
private theorem under_eq_bot_of_lt_quasiFiniteAt [Ring.KrullDimLE 1 R]
    {m P : Ideal B} [m.IsPrime] [P.IsPrime] [Algebra.QuasiFiniteAt R m]
    (hPm : P < m) : P.under R = ⊥ := by
  by_contra h
  have hmax : (P.under R).IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot inferInstance h
  have heq : P.under R = m.under R :=
    hmax.eq_of_le Ideal.IsPrime.ne_top' (Ideal.comap_mono hPm.le)
  exact hPm.ne (Algebra.QuasiFiniteAt.eq_of_le_of_under_eq hPm.le heq)

/-- The base field here is a fraction field by the instance
`IsFractionRing R (⊥ : Ideal R).ResidueField`. -/
private theorem finite_generic_residueField_of_le {m P : Ideal B} [m.IsPrime] [P.IsPrime]
    [Algebra.QuasiFiniteAt R m] (hPm : P ≤ m) (hP : P.under R = ⊥) :
    letI : P.LiesOver (⊥ : Ideal R) := ⟨hP.symm⟩
    letI := Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal R) P
    Module.Finite (⊥ : Ideal R).ResidueField P.ResidueField := by
  let : P.LiesOver (⊥ : Ideal R) := ⟨hP.symm⟩
  let := Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal R) P
  have : Algebra.QuasiFiniteAt R P := Algebra.QuasiFiniteAt.of_le hPm
  exact Algebra.WeaklyQuasiFiniteAt.finite_residueField (⊥ : Ideal R) P

/-- Transfer finiteness to any chosen fraction field with compatible action. -/
private theorem finite_generic_residueField_over_fraction_field {m P : Ideal B} [m.IsPrime]
    [P.IsPrime] [Algebra.QuasiFiniteAt R m] (hPm : P ≤ m) (hP : P.under R = ⊥)
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra K P.ResidueField]
    [IsScalarTower R K P.ResidueField] : Module.Finite K P.ResidueField := by
  let : P.LiesOver (⊥ : Ideal R) := ⟨hP.symm⟩
  let := Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal R) P
  have : Module.Finite (⊥ : Ideal R).ResidueField P.ResidueField :=
    finite_generic_residueField_of_le hPm hP
  let e := IsLocalization.algEquiv (nonZeroDivisors R) (⊥ : Ideal R).ResidueField K
  refine Module.Finite.of_equiv_equiv e.toRingEquiv (RingEquiv.refl P.ResidueField) ?_
  apply IsLocalization.ringHom_ext (nonZeroDivisors R)
  apply RingHom.ext
  intro x
  change algebraMap K P.ResidueField (e (algebraMap R _ x)) =
    algebraMap (⊥ : Ideal R).ResidueField P.ResidueField (algebraMap R _ x)
  rw [e.commutes, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- A proper generalization under an isolated closed point gives an actual
finite extension of a chosen fraction field, without a prior scalar action. -/
private theorem exists_finite_residueField_of_lt_isolated [Ring.KrullDimLE 1 R]
    [Algebra.FiniteType R B] {m P : Ideal B} [m.IsMaximal] [P.IsPrime] (hPm : P < m)
    (hisol : ∀ J : Ideal B, J.IsPrime → J ≤ m → J.under R = m.under R → J = m)
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    ∃ f : K →ₐ[R] P.ResidueField,
      letI := f.toRingHom.toAlgebra
      Module.Finite K P.ResidueField := by
  have : Algebra.QuasiFiniteAt R m := quasiFiniteAt_of_isolated_special_point m hisol
  have hP : P.under R = ⊥ := under_eq_bot_of_lt_quasiFiniteAt hPm
  let : P.LiesOver (⊥ : Ideal R) := ⟨hP.symm⟩
  let := Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal R) P
  let e := IsLocalization.algEquiv (nonZeroDivisors R) K (⊥ : Ideal R).ResidueField
  let f := (IsScalarTower.toAlgHom R (⊥ : Ideal R).ResidueField P.ResidueField).comp e.toAlgHom
  refine ⟨f, ?_⟩
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R K P.ResidueField := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  exact finite_generic_residueField_over_fraction_field hPm.le hP K

variable {A : Type*} [CommRing A] [Algebra R A]

omit [IsDomain R] in
/-- An isolated special point stays isolated on every closed subscheme through
it. Here we use this for the domain cut out by a prime below the point. -/
private theorem isolated_quotient {P m : Ideal A} (h : P ≤ m)
    (hisol : ∀ J : Ideal A, J.IsPrime → P ≤ J → J ≤ m → J.under R = m.under R → J = m) :
    let n := m.map (Ideal.Quotient.mk P)
    ∀ J : Ideal (A ⧸ P), J.IsPrime → J ≤ n → J.under R = n.under R → J = n := by
  intro n J hj hle hu
  have hn : n.under A = m := Ideal.comap_map_mk h
  have hJ : J.under A = m := by
    refine hisol _ inferInstance ?_ ((Ideal.comap_mono hle).trans_eq hn) ?_
    · intro a ha
      change Ideal.Quotient.mk P a ∈ J
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact J.zero_mem
    · rw [Ideal.under_under, hu, ← Ideal.under_under (A := R) (B := A) n, hn]
  exact Ideal.comap_injective_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    (hJ.trans hn.symm)

/-- The generic point specializes to the given point, and the induced
extension of fraction fields is finite. -/
private theorem exists_injective_point [Ring.KrullDimLE 1 R] [Algebra.FiniteType R B] [IsDomain B]
    {m : Ideal B} [m.IsMaximal] (hm : ⊥ < m)
    (hisol : ∀ J : Ideal B, J.IsPrime → J ≤ m → J.under R = m.under R → J = m)
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] :
    ∃ f : B →ₐ[R] L, Function.Injective f := by
  obtain ⟨f, hf⟩ := exists_finite_residueField_of_lt_isolated hm hisol K
  let C := (⊥ : Ideal B).ResidueField
  let : Algebra K C := f.toRingHom.toAlgebra
  have : IsScalarTower R K C := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : Module.Finite K C := hf
  let g : C →ₐ[K] L := IsAlgClosed.lift
  exact ⟨(g.restrictScalars R).comp (IsScalarTower.toAlgHom R B C),
    g.injective.comp (IsFractionRing.injective B C)⟩

/-- A horizontal prime below an isolated solution gives a point over
an algebraically closed extension of the generic field. -/
theorem exists_point_with_ker [Ring.KrullDimLE 1 R] [Algebra.FiniteType R A]
    {m P : Ideal A} [m.IsMaximal] [P.IsPrime] (hPm : P < m)
    (hisol : ∀ J : Ideal A, J.IsPrime → P ≤ J → J ≤ m → J.under R = m.under R → J = m)
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (L : Type*) [Field L] [IsAlgClosed L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] :
    ∃ f : A →ₐ[R] L, RingHom.ker f = P := by
  let π := Ideal.Quotient.mk P
  let n := m.map π
  have hn : n.comap π = m := Ideal.comap_map_mk hPm.le
  have : n.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPm.le)
  have hn0 : ⊥ < n := bot_lt_iff_ne_bot.mpr fun h ↦ hPm.ne (by
    rw [h, ← RingHom.ker_eq_comap_bot, show RingHom.ker π = P from Ideal.mk_ker] at hn
    exact hn)
  obtain ⟨g, hg⟩ := exists_injective_point hn0 (isolated_quotient hPm.le hisol) K L
  refine ⟨g.comp (Ideal.Quotient.mkₐ R P), ?_⟩
  ext x
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, ← map_zero g,
    hg.eq_iff, Ideal.Quotient.eq_zero_iff_mem]


end SectionConjecture.Standard.IsolatedSolution
