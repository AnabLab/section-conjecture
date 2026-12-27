import OAI.AlgebraicGeometry.Foundations.Scheme.SmoothLocalDomain
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.RingHom.Etale

/-!
# The component containing the zero section

In trmark 189–209 the moving neighbourhood is étale over the product
of a smooth integral spread with the parameter line. Keep the unique
component containing the zero section before constructing the moving
punctures. Every coordinate lift restricts to this same component.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothLocalDomain
open Polynomial

variable {k B T : Type} [Field k] [CommRing B] [CommRing T]

/-- At a maximal ideal containing a minimal prime, the latter goes to
zero since the local ring is a domain. Elsewhere it becomes the unit ideal. -/
private theorem component_idempotent (localDomain : ∀ (m : Ideal T) [m.IsPrime],
    IsDomain (Localization.AtPrime m)) {P : Ideal T} (hP : IsMinimalPrime P) :
    IsIdempotentElem P := by
  apply Ideal.eq_of_localization_maximal
  intro m hm
  rw [Ideal.map_mul]
  by_cases h : P ≤ m
  · have := localDomain m
    let f := algebraMap T (Localization.AtPrime m)
    have le : RingHom.ker f ≤ P := by
      intro x hx
      obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl _ x).mp hx
      exact (hP.isPrime.mem_or_mem (hs ▸ P.zero_mem)).resolve_left fun e => s.prop (h e)
    have hz : P.map f = ⊥ := (Ideal.map_eq_bot_iff_le_ker f).mpr
      (((IsMinimalPrime.iff_minimal P).mp hP).2 (RingHom.ker_isPrime f) le)
    rw [hz, Ideal.bot_mul]
  · simp [IsLocalization.AtPrime.map_eq_top_of_not_le _ h]

/-- A map from a smooth algebra to a domain factors through a component
whose inclusion is both open and closed. -/
theorem domain_component (s : k →+* T) (hs : s.Smooth) [IsDomain B] (q : T →+* B) :
    ∃ (P : Ideal T) (q' : T ⧸ P →+* B), IsDomain (T ⧸ P) ∧
      (Ideal.Quotient.mk P).Etale ∧ q'.comp (Ideal.Quotient.mk P) = q := by
  let := s.toAlgebra
  have : Algebra.Smooth k T := hs
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  obtain ⟨P, hP, le⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal T) ≤ RingHom.ker q from bot_le)
  have : P.IsPrime := hP.isPrime
  have hi := component_idempotent
    (fun m _ => isDomain_localizationAtPrime_of_smooth k T m) hP
  obtain ⟨e, he, hspan⟩ := (P.isIdempotentElem_iff_of_fg (IsNoetherian.noetherian P)).mp hi
  have : IsLocalization.Away (1 - e) (T ⧸ P) :=
    IsLocalization.away_of_isIdempotentElem he.one_sub
      (Ideal.mk_ker.trans (hspan.trans (by simp))) Ideal.Quotient.mk_surjective
  exact ⟨P, Ideal.Quotient.lift P q le, inferInstance,
    RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (1 - e)), rfl⟩

/-- Restrict a moving neighbourhood to the component containing the
entire zero section. Use the chart of the spread for `a`. -/
theorem domain_neighbourhood {g : ℕ} [IsDomain B]
    (a : MvPolynomial (Fin g) k →+* B) (ha : a.Etale)
    (p : B[X] →+* T) (hp : p.Etale) (q : T →+* B) (hq : q.comp p = evalRingHom 0) :
    ∃ (P : Ideal T) (q' : T ⧸ P →+* B), IsDomain (T ⧸ P) ∧
      ((Ideal.Quotient.mk P).comp p).Etale ∧ q'.comp (Ideal.Quotient.mk P) = q ∧
      q'.comp ((Ideal.Quotient.mk P).comp p) = evalRingHom 0 := by
  have h₀ : (algebraMap k (MvPolynomial (Fin g) k)).Smooth :=
    RingHom.smooth_algebraMap.mpr inferInstance
  have h₁ : (algebraMap B B[X]).Smooth := RingHom.smooth_algebraMap.mpr
    (Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv B Unit))
  have h := ((h₀.comp ((RingHom.etale_iff_formallyUnramified_and_smooth a).mp ha).2).comp h₁).comp
    ((RingHom.etale_iff_formallyUnramified_and_smooth p).mp hp).2
  obtain ⟨P, q', hd, he, hq'⟩ := domain_component _ h q
  exact ⟨P, q', hd, RingHom.Etale.stableUnderComposition _ _ hp he, hq',
    by rw [← RingHom.comp_assoc, hq', hq]⟩

end SectionConjecture.LogBound.MarkedCharts
