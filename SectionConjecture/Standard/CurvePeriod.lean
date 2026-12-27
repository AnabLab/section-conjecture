import SectionConjecture.Standard.GeomFieldGalois
import SectionConjecture.Standard.InvariantDivisorDescent
import SectionConjecture.Standard.SectionPeriod
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# The period of a curve over a p-adic field

A rational point of the Picard scheme is a geometric divisor class fixed by Galois.
Its representatives need not descend to the ground field. The positive generator of
the degrees of such classes is the period (Stix, arXiv:0802.4125, §§1.4 and 2.1).
-/

namespace SectionConjecture.Standard

open AbelKummer ConstantExtension
open scoped TensorProduct

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

/-- A geometric divisor of degree `d` whose class is Galois invariant. For every
automorphism of the constants, the translate differs from the original divisor by a
principal divisor. See Stix, arXiv:0802.4125, §2.1. -/
def HasInvariantDivisorClassOfDegree (hF : IsCurveFunctionField k F) (d : ℤ) : Prop :=
  letI := isFractionRing_geomField k F hF
  let hL := isCurveFunctionField_geomField hF
  letI : Algebra.EssFiniteType (Kbar k F) (geomField k F) :=
    IntermediateField.fg_top_iff.mp hL.fg
  let h : TauCeti.IsFunctionField (Kbar k F) (geomField k F) :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hL.trdeg_eq_one
  ∃ D : TauCeti.Divisor (Kbar k F) (geomField k F), TauCeti.Divisor.degree D = d ∧
    ∀ σ : Kbar k F ≃ₐ[k] Kbar k F, ∃ f : (geomField k F)ˣ,
      TauCeti.Divisor.principal h f =
        transport σ.toRingEquiv (extendConstants (E := F) (L := geomField k F) σ)
          (extendConstants_algebraMap_const σ) D - D

/-- The period is the least positive degree of a Galois-invariant geometric divisor class,
equivalently the positive generator of the subgroup of those degrees. -/
def IsCurvePeriod (hF : IsCurveFunctionField k F) (P : ℕ) : Prop :=
  0 < P ∧ HasInvariantDivisorClassOfDegree hF P ∧
    ∀ d : ℤ, HasInvariantDivisorClassOfDegree hF d → (P : ℤ) ∣ d

/-- The degrees of the Galois-invariant geometric divisor classes are closed under
differences. -/
theorem HasInvariantDivisorClassOfDegree.sub {hF : IsCurveFunctionField k F} {d e : ℤ}
    (hd : HasInvariantDivisorClassOfDegree hF d) (he : HasInvariantDivisorClassOfDegree hF e) :
    HasInvariantDivisorClassOfDegree hF (d - e) := by
  obtain ⟨D, hD, hDσ⟩ := hd
  obtain ⟨E, hE, hEσ⟩ := he
  refine ⟨D - E, by rw [map_sub, hD, hE], fun σ ↦ ?_⟩
  obtain ⟨f, hf⟩ := hDσ σ
  obtain ⟨g, hg⟩ := hEσ σ
  refine ⟨f * g⁻¹, ?_⟩
  rw [TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_inv, hf, hg, map_sub]
  abel

/-- If some Galois-invariant class has nonzero degree, the period exists. -/
theorem exists_isCurvePeriod (hF : IsCurveFunctionField k F) {d : ℤ} (hd0 : d ≠ 0)
    (hd : HasInvariantDivisorClassOfDegree hF d) : ∃ P : ℕ, IsCurvePeriod hF P := by
  have h0 : HasInvariantDivisorClassOfDegree hF 0 := by simpa using hd.sub hd
  have hneg {e : ℤ} (he : HasInvariantDivisorClassOfDegree hF e) :
      HasInvariantDivisorClassOfDegree hF (-e) := by simpa using h0.sub he
  let H : AddSubgroup ℤ :=
    { carrier := {e | HasInvariantDivisorClassOfDegree hF e}
      zero_mem' := h0
      add_mem' := fun ha hb ↦ by simpa using ha.sub (hneg hb)
      neg_mem' := hneg }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs a] at ha
  have hdvd (e : ℤ) (he : HasInvariantDivisorClassOfDegree hF e) : (a.natAbs : ℤ) ∣ e := by
    rw [← Int.mem_zmultiples_iff, ← ha]
    exact he
  refine ⟨a.natAbs, Nat.pos_of_ne_zero fun h ↦ hd0 ?_, ?_, hdvd⟩
  · have := hdvd d hd
    rwa [h, Nat.cast_zero, zero_dvd_iff] at this
  · change (a.natAbs : ℤ) ∈ H
    rw [ha]
    exact AddSubgroup.mem_zmultiples _

/-- **Standard result.** J. Stix, *On the period-index problem in light of the section
conjecture*, Amer. J. Math. 132 (2010), 157–180, arXiv:0802.4125, Corollary 14 (§5.2).
A smooth projective curve over a finite extension of `ℚ_p` whose fundamental exact sequence
splits has period a power of `p`. The proof of the source uses vanishing of the Brauer
obstruction on torsion (Proposition 12), Mattuck's theorem and local duality (Theorem 9).

Here we use instead that a section makes the class of the torsor `Pic¹` divisible in `H¹(k, J)`,
whose `q`-primary part has finite exponent for every prime `q ≠ p` (D. Harari and T. Szamuely,
Math. Ann. 344 (2009), Theorem 1.2 and §3). So there is an invariant class of degree prime to `q`
(`exists_invariant_class_of_section`), and `q` does not divide the period. -/
theorem exists_period_eq_prime_pow_of_section (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (hF : IsCurveFunctionField k F) (s : GaloisSection k F) :
    ∃ n : ℕ, IsCurvePeriod hF (p ^ n) := by
  have key (q : ℕ) (hq : q.Prime) (hqp : q ≠ p) :
      ∃ d : ℤ, ¬ (q : ℤ) ∣ d ∧ HasInvariantDivisorClassOfDegree hF d := by
    have : Fact q.Prime := ⟨hq⟩
    have := isFractionRing_geomField k F hF
    have hL := isCurveFunctionField_geomField hF
    have : Algebra.EssFiniteType (Kbar k F) (geomField k F) :=
      IntermediateField.fg_top_iff.mp hL.fg
    obtain ⟨D, hD, hDσ⟩ := exists_invariant_class_of_section p hF s hqp
      (TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hL.trdeg_eq_one)
    exact ⟨_, hD, D, rfl, hDσ⟩
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  obtain ⟨d, hd, hdi⟩ := key q hq (by omega)
  obtain ⟨P, hP⟩ := exists_isCurvePeriod hF (d := d)
    (by rintro rfl; exact hd (dvd_zero _)) hdi
  have hpow : P = p ^ P.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hP.1.ne' fun {r} hr hrP ↦ by
      by_contra hrp
      obtain ⟨d, hd, hdi⟩ := key r hr hrp
      exact hd ((Int.natCast_dvd_natCast.mpr hrP).trans (hP.2.2 d hdi))
  exact ⟨_, hpow ▸ hP⟩

end SectionConjecture.Standard
