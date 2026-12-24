import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Recover

/-!
# Detecting integral roots by resultants

For the point-count argument in draft §5, `splitglobal.tex` l.32–40, we need to reduce the
arithmetic roots of Frobenius modulo a prime. We test a monic polynomial against `1 + p X^n`.
At a root of norm greater than one the norm of the test value eventually exceeds one. At any
other root it equals one. An integer resultant rules out the former case at every prime.
-/

namespace SectionConjecture.Standard

open Polynomial Filter OAI.AlgebraicGeometry.FunctionFieldBSD

private theorem eventually_norm_factor_gt (p : ℕ) [Fact p.Prime] {z : ℂ_[p]} (hz : 1 < ‖z‖) :
    ∀ᶠ n : ℕ in atTop, 1 < ‖1 + (p : ℂ_[p]) * z ^ n‖ := by
  have hp : 0 < ‖(p : ℂ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hz).eventually
    (eventually_gt_atTop (1 / ‖(p : ℂ_[p])‖))] with n hn
  have h : ‖(1 : ℂ_[p])‖ < ‖(p : ℂ_[p]) * z ^ n‖ := by
    rw [norm_one, norm_mul, norm_pow, mul_comm]
    exact (div_lt_iff₀ hp).mp hn
  rw [(PadicComplex.isNonarchimedean p).add_eq_right_of_lt norm_neg h]
  simpa only [norm_one] using h

private theorem eventually_norm_factor_ge (p : ℕ) [Fact p.Prime] (z : ℂ_[p]) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ ‖1 + (p : ℂ_[p]) * z ^ n‖ := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have hp : ‖(p : ℂ_[p])‖ < 1 := by
      have h := PadicComplex.norm_extends' p (p : ℚ_[p])
      simpa using h.trans_lt Padic.norm_p_lt_one
    filter_upwards with n
    have h : ‖(p : ℂ_[p]) * z ^ n‖ < ‖(1 : ℂ_[p])‖ := by
      rw [norm_mul, norm_pow, norm_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans_lt hp
    rw [(PadicComplex.isNonarchimedean p).add_eq_left_of_lt norm_neg h, norm_one]
  · exact (eventually_norm_factor_gt p hz).mono fun _ h ↦ h.le

/-- Resultants with the polynomials `1 + p X^n` detect roots of norm greater than one. -/
theorem norm_aroots_le_of_resultant_nat {P : ℚ[X]} (hm : P.Monic)
    (hres : ∀ f : ℤ[X], ∃ N : ℕ, P.resultant (f.map (algebraMap ℤ ℚ)) = (N : ℚ))
    (p : ℕ) [Fact p.Prime] : ∀ z ∈ P.aroots ℂ_[p], ‖z‖ ≤ 1 := by
  classical
  intro z hz
  by_contra! h
  let s := P.aroots ℂ_[p]
  have hev : ∀ᶠ n : ℕ in atTop, ∀ w ∈ s.toFinset, 1 ≤ ‖1 + (p : ℂ_[p]) * w ^ n‖ :=
    (eventually_all_finset _).mpr fun w _ ↦ eventually_norm_factor_ge p w
  obtain ⟨n, hn, hnz⟩ := (hev.and (eventually_norm_factor_gt p h)).exists
  let f : ℤ[X] := 1 + C (p : ℤ) * X ^ n
  let g (w : ℂ_[p]) := 1 + (p : ℂ_[p]) * w ^ n
  obtain ⟨N, hN⟩ := hres f
  have he : (s.map g).prod = (N : ℂ_[p]) := by
    have hN' := congrArg (algebraMap ℚ ℂ_[p]) hN
    rw [FFPoly.map_res _ (algebraMap ℚ ℂ_[p]).injective,
      resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _), (hm.map _).leadingCoeff,
      one_pow, one_mul, map_natCast] at hN'
    refine Eq.trans ?_ hN'
    congr 1
    refine Multiset.map_congr rfl fun w _ ↦ ?_
    simp [f, g]
  have hf : 1 ≤ ((s.erase z).map (fun w ↦ ‖g w‖)).prod :=
    Multiset.one_le_prod_map fun w hw ↦ hn w (Multiset.mem_toFinset.mpr
      (Multiset.mem_of_mem_erase hw))
  have hgt : 1 < ‖(s.map g).prod‖ := by
    rw [show s = z ::ₘ s.erase z from (Multiset.cons_erase hz).symm,
      Multiset.map_cons, Multiset.prod_cons, norm_mul]
    apply one_lt_mul_of_lt_of_le hnz
    change 1 ≤ normHom ((Multiset.map g (s.erase z)).prod)
    rw [map_multiset_prod, Multiset.map_map]
    exact hf
  rw [he] at hgt
  exact hgt.not_ge (IsUltrametricDist.norm_natCast_le_one _ N)

/-- A monic rational polynomial whose roots have norm at most one at every rational prime
has algebraic-integer roots over `ℂ`. -/
theorem isIntegral_aroots_of_norm_le {P : ℚ[X]} (hm : P.Monic)
    (hb : ∀ (p : ℕ) [Fact p.Prime], ∀ z ∈ P.aroots ℂ_[p], ‖z‖ ≤ 1) :
    ∀ z ∈ P.aroots ℂ, IsIntegral ℤ z := by
  have hden (i : ℕ) : (P.coeff i).den = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp ↦ ?_
    let : Fact p.Prime := ⟨hp⟩
    let B : Subring ℂ_[p] :=
      { carrier := {x | ‖x‖ ≤ 1}
        zero_mem' := by simp
        one_mem' := by simp
        add_mem' := fun {x y} hx hy ↦
          (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
        neg_mem' := fun {x} hx ↦ by
          change ‖-x‖ ≤ 1
          rwa [norm_neg]
        mul_mem' := fun {x y} hx hy ↦ by
          change ‖x * y‖ ≤ 1
          change ‖y‖ ≤ 1 at hy
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right hx (norm_nonneg y)).trans
            (by simpa only [one_mul] using hy) }
    let Q := P.map (algebraMap ℚ ℂ_[p])
    have hQ : Q ∈ Polynomial.lifts B.subtype :=
      (IsAlgClosed.splits Q).mem_lift_of_roots_mem_range (hm.map _) B.subtype
        (fun z hz ↦ ⟨⟨z, hb p z hz⟩, rfl⟩)
    obtain ⟨x, hx⟩ := (Polynomial.lifts_iff_coeff_lifts Q).mp hQ i
    have hc : ‖Q.coeff i‖ ≤ 1 := hx ▸ x.property
    refine Rat.padicValuation_le_one_iff.mp
      ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp ?_)
    simp only [Q, coeff_map, IsScalarTower.algebraMap_apply ℚ ℚ_[p] ℂ_[p],
      norm_algebraMap'] at hc
    exact hc
  have hP : P ∈ Polynomial.lifts (algebraMap ℤ ℚ) :=
    (Polynomial.lifts_iff_coeff_lifts P).mpr fun i ↦
      ⟨(P.coeff i).num, Rat.coe_int_num_of_den_eq_one (hden i)⟩
  obtain ⟨T, hT, _, hTm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hP hm
  intro z hz
  refine ⟨T, hTm, ?_⟩
  change aeval z T = 0
  rw [← aeval_map_algebraMap ℚ, hT]
  exact (mem_aroots.mp hz).2

end SectionConjecture.Standard
