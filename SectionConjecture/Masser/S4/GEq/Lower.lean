import SectionConjecture.Masser.S4.GEq.Periodic
import SectionConjecture.Masser.S4.GEq.Fiber
import SectionConjecture.Masser.S5.Coordinates.Ideal
import SectionConjecture.Masser.S7.Philippon.Hilbert

/-!
# S4. `g ≤ dim E`

Graded Noether normalization gives linear forms `ℓ₀, …, ℓ_r`, algebraically independent
modulo `P = I(E)` (so `r ≤ dim E`), over which every coordinate `X_i` is integral modulo `P`.
Suppose `r < g`. On the open set `ℓ₀(θ) ≠ 0` the map `Φ = (ℓⱼ(θ)/ℓ₀(θ))_{j ≥ 1}` to `ℂ^r`
is `C¹`, so it has a non-discrete fibre (`exists_fiber_curve`): a curve `γ` with `Φ ∘ γ`
constant. Each `θᵢ/ℓ₀(θ)` is a root of a monic polynomial whose coefficients are polynomials
in `Φ`, so it takes finitely many values on `γ`, hence is constant. So `[θ(γ s)]` is
constant, `γ s - γ 0` is a period, and periods are discrete: a contradiction.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial Filter Topology

namespace SectionConjecture.Masser

noncomputable section

namespace S4

open Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra FractionRing.liftAlgebra

variable {σ : Type} [Fintype σ]

/-- Noether normalization with the lower bound of the Hilbert function. -/
theorem exists_noether_lower (P : Ideal (MvPolynomial σ ℂ)) [hP : P.IsPrime]
    (hhom : P.IsHomogeneous (homogeneousSubmodule σ ℂ)) (hX : ∃ i, X i ∉ P) :
    ∃ r : ℕ, ∃ ℓ : Fin (r + 1) → MvPolynomial σ ℂ, (∀ j, (ℓ j).IsHomogeneous 1) ∧
      (∀ q : MvPolynomial (Fin (r + 1)) ℂ, aeval ℓ q ∈ P → q = 0) ∧
      (nnMap P ℓ).toRingHom.IsIntegral ∧ ∀ ν, (ν + r).choose r ≤ hf P ν := by
  obtain ⟨m, ℓ, hℓ, hind, hint⟩ := exists_noether P hhom hP.ne_top
  obtain _ | r := m
  · exact (noether_pos P hhom hX hint).elim
  let A := MvPolynomial σ ℂ ⧸ P
  let : Algebra (MvPolynomial (Fin (r + 1)) ℂ) A := (nnMap P ℓ).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin (r + 1)) ℂ) A :=
    IsScalarTower.of_algebraMap_eq fun c => ((nnMap P ℓ).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin (r + 1)) ℂ) A := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro q hq
    exact hind q (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  have hB : ∀ (m : ℕ) (b : MvPolynomial (Fin (r + 1)) ℂ), b.IsHomogeneous m →
      algebraMap _ A b ∈ Aν P m := fun m b hb => nnMap_mem_Aν P hℓ hb
  refine ⟨r, ℓ, hℓ, hind, hint, fun ν => ?_⟩
  rw [← finrank_Aν]
  exact choose_le_finrank (Aν P) hB ν

/-- A binomial lower bound for the Hilbert function bounds the dimension from below. -/
theorem le_dim_of_choose_le {S : Set (PS σ)} {r : ℕ}
    (h : ∀ ν, (ν + r).choose r ≤ PS.hilbertFn S ν) : r ≤ PS.dim S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨C, hC0, hC⟩ := S7b.exists_bound S
  set d := PS.dim S
  obtain ⟨ν, hν⟩ := exists_nat_gt ((r.factorial : ℝ) * C)
  have h1 : ((ν + 1 : ℕ) : ℝ) ^ r ≤ r.factorial * ((ν + r).choose r : ℕ) := by
    have := Nat.pow_succ_le_ascFactorial (ν + 1) r
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h2 : ((ν + r).choose r : ℝ) ≤ C * ((ν : ℝ) + 1) ^ d :=
    (Nat.cast_le.mpr (h ν)).trans (hC ν)
  have hν1 : (1 : ℝ) ≤ (ν : ℝ) + 1 := by linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
  have h3 : ((ν : ℝ) + 1) ^ (d + 1) ≤ ((ν : ℝ) + 1) ^ r := pow_le_pow_right₀ hν1 hlt
  have h4 : ((ν : ℝ) + 1) * ((ν : ℝ) + 1) ^ d ≤ (r.factorial * C) * ((ν : ℝ) + 1) ^ d := by
    calc ((ν : ℝ) + 1) * ((ν : ℝ) + 1) ^ d = ((ν : ℝ) + 1) ^ (d + 1) := by ring
      _ ≤ ((ν : ℝ) + 1) ^ r := h3
      _ = ((ν + 1 : ℕ) : ℝ) ^ r := by push_cast; ring
      _ ≤ r.factorial * ((ν + r).choose r : ℕ) := h1
      _ ≤ r.factorial * (C * ((ν : ℝ) + 1) ^ d) := by gcongr
      _ = (r.factorial * C) * ((ν : ℝ) + 1) ^ d := by ring
  have h5 := le_of_mul_le_mul_right h4 (pow_pos (by linarith) d)
  linarith

end S4

namespace Uniformization

open PS S4

variable {σ : Type} [Fintype σ] {E : ProjGroup σ} (U : Uniformization E)

theorem contDiff_eval_theta (hθ : ∀ i, ContDiff ℂ 1 fun z => U.θ z i)
    (p : MvPolynomial σ ℂ) : ContDiff ℂ 1 fun z => eval (U.θ z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hθ i)

theorem g_le_dim_of_contDiff (hθ : ∀ i, ContDiff ℂ 1 fun z => U.θ z i) :
    U.g ≤ PS.dim (Set.range E.ι) := by
  classical
  set S := Set.range E.ι
  have hS : IsIrreducible S := E.isIrreducible
  set P := PS.vanishingIdeal S
  have hP : P.IsPrime := PS.isPrime_vanishingIdeal hS
  have hhom := PS.isHomogeneous_vanishingIdeal S
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  obtain ⟨i₀, hi₀⟩ := PS.exists_rep_ne_zero x₀
  obtain ⟨r, ℓ, hℓ, hind, hint, hlow⟩ :=
    exists_noether_lower P hhom ⟨i₀, PS.X_notMem_vanishingIdeal hx₀ hi₀⟩
  have hr : r ≤ PS.dim S := le_dim_of_choose_le fun ν => by
    rw [PS.hilbertFn_eq_hf]
    exact hlow ν
  refine le_trans ?_ hr
  by_contra hgr
  push Not at hgr
  -- the linear forms along `θ`
  set L : Fin (r + 1) → (Fin U.g → ℂ) → ℂ := fun j z => eval (U.θ z) (ℓ j)
  have hLc : ∀ j, ContDiff ℂ 1 (L j) := fun j => U.contDiff_eval_theta hθ (ℓ j)
  have hL0 : ∃ z, L 0 z ≠ 0 := by
    by_contra h
    push Not at h
    have hmem : ℓ 0 ∈ P := by
      refine PS.mem_vanishingIdeal_of_isHomogeneous (hℓ 0) ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := U.surjective x
      rw [PS.eval_rep_eq_zero_iff (hℓ 0) (U.coords z)]
      exact h z
    have := hind (X 0) (by rwa [aeval_X])
    exact X_ne_zero 0 this
  set U₀ : Set (Fin U.g → ℂ) := {z | L 0 z ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_ne_fun (hLc 0).continuous continuous_const
  set Φ : (Fin U.g → ℂ) → Fin r → ℂ := fun z j => L j.succ z / L 0 z
  have hΦ : ∀ z ∈ U₀, ContDiffAt ℂ 1 Φ z := fun z hz =>
    contDiffAt_pi.mpr fun j => ((hLc j.succ).contDiffAt).div (hLc 0).contDiffAt hz
  obtain ⟨z₀, hz₀, γ, hγ0, ε, hε, hγ⟩ := exists_fiber_curve hgr hU₀ hL0 hΦ
  -- the monic relations
  have hrel : ∀ i : σ, ∃ Q : Polynomial (MvPolynomial (Fin (r + 1)) ℂ), Q.Monic ∧
      ∀ z, L 0 z ≠ 0 → Polynomial.eval ((L 0 z)⁻¹ * U.θ z i)
        (Q.map (eval (Fin.cons 1 (Φ z)))) = 0 := by
    intro i
    obtain ⟨Q, hQm, hQ⟩ := hint (Ideal.Quotient.mk P (X i))
    refine ⟨Q, hQm, fun z hz => ?_⟩
    have hR : Polynomial.eval₂ (aeval ℓ).toRingHom (X i) Q ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, Polynomial.hom_eval₂]
      exact hQ
    set w : σ → ℂ := (L 0 z)⁻¹ • U.θ z
    have hw0 : eval w (Polynomial.eval₂ (aeval ℓ).toRingHom (X i) Q) = 0 := by
      obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (U.coords z)
      have : w = ((L 0 z)⁻¹ * (a : ℂ)⁻¹) • (E.ι (U.exp z)).rep := by
        rw [ha, Units.smul_def, smul_smul, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one]
      rw [this]
      exact S5b.eval_smul_eq_zero hR ⟨_, rfl⟩ _
    rw [Polynomial.hom_eval₂, ← Polynomial.eval_map] at hw0
    have hcomp : ((eval w).comp (aeval ℓ).toRingHom) = eval (Fin.cons 1 (Φ z)) := by
      refine MvPolynomial.ringHom_ext (fun c => by simp) fun j => ?_
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
        eval_X]
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero, w, eval_smul_of_isHomogeneous (hℓ 0), pow_one]
        exact inv_mul_cancel₀ hz
      · simp only [Fin.cons_succ, w, eval_smul_of_isHomogeneous (hℓ _), pow_one, Φ, L]
        rw [div_eq_inv_mul]
    rw [hcomp] at hw0
    simpa [w] using hw0
  choose Q hQm hQ using hrel
  -- along `γ`, the normalized coordinates are constant
  set wf : (Fin U.g → ℂ) → σ → ℂ := fun z i => (L 0 z)⁻¹ * U.θ z i
  have hball : ∀ s ∈ Metric.ball (0 : ℂ) ε, ‖s‖ < ε := fun s hs => by
    simpa [dist_zero_right] using hs
  have hconst : ∀ s : ℂ, ‖s‖ < ε → wf (γ s) = wf z₀ := by
    intro s hs
    funext i
    have hT : (Q i |>.map (eval (Fin.cons 1 (Φ z₀)))).rootSet ℂ |>.Finite :=
      Polynomial.rootSet_finite _ _
    refine (convex_ball (0 : ℂ) ε).isPreconnected.constant_of_mapsTo
      (f := fun s => wf (γ s) i) (T := (Q i |>.map (eval (Fin.cons 1 (Φ z₀)))).rootSet ℂ)
      hT.isDiscrete ?_ ?_ (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hs))
      (Metric.mem_ball_self hε) |>.trans ?_
    · intro t ht
      obtain ⟨htU, -, -, hct⟩ := hγ t (hball t ht)
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun z => (L 0 z)⁻¹ * U.θ z i) (γ t) :=
        ((hLc 0).continuous.continuousAt.inv₀ htU).mul
          ((hθ i).continuous.continuousAt)
      exact h1.comp hct
    · intro t ht
      obtain ⟨htU, hΦt, -, -⟩ := hγ t (hball t ht)
      have hmonic := (hQm i).map (eval (Fin.cons 1 (Φ z₀)))
      rw [Polynomial.mem_rootSet_of_ne hmonic.ne_zero, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id]
      rw [← hΦt]
      exact hQ i (γ t) htU
    · simp [hγ0]
  -- so `γ s - z₀` is a period
  have hper : ∀ s : ℂ, ‖s‖ < ε → γ s - z₀ ∈ U.exp.ker := by
    intro s hs
    obtain ⟨hsU, -, -, -⟩ := hγ s hs
    have hw := hconst s hs
    have h1 : U.θ (γ s) = (L 0 (γ s) / L 0 z₀) • U.θ z₀ := by
      funext i
      have := congrFun hw i
      simp only [wf] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      calc U.θ (γ s) i = L 0 (γ s) * ((L 0 (γ s))⁻¹ * U.θ (γ s) i) :=
            (mul_inv_cancel_left₀ hsU _).symm
        _ = L 0 (γ s) * ((L 0 z₀)⁻¹ * U.θ z₀ i) := by rw [this]
        _ = L 0 (γ s) / L 0 z₀ * U.θ z₀ i := by ring
    have h2 : E.ι (U.exp (γ s)) = E.ι (U.exp z₀) := by
      rw [← U.coords, ← U.coords]
      refine (PS.mk_eq_mk_iff _ _).mpr ⟨Units.mk0 (L 0 (γ s) / L 0 z₀)
        (div_ne_zero hsU hz₀), ?_⟩
      rw [h1]
      rfl
    rw [AddMonoidHom.mem_ker, map_sub, E.injective h2, sub_self]
  -- small nonzero periods contradict discreteness
  obtain ⟨δ, hδ, hdisc⟩ := U.discrete
  obtain ⟨-, -, -, hc0⟩ := hγ 0 (by simpa using hε)
  rw [Metric.continuousAt_iff] at hc0
  obtain ⟨η, hη, hηγ⟩ := hc0 δ hδ
  obtain ⟨t, ht0, htε, htη⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t < η :=
    ⟨min ε η / 2, by positivity, by linarith [min_le_left ε η, lt_min hε hη],
      by linarith [min_le_right ε η, lt_min hε hη]⟩
  have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have hs : ‖(t : ℂ)‖ < ε := by rw [hnorm]; exact htε
  obtain ⟨-, -, hne, -⟩ := hγ t hs
  have hne' : γ t - z₀ ≠ 0 := sub_ne_zero.mpr (hne (by exact_mod_cast ht0.ne'))
  have hsmall : ‖γ t - z₀‖ < δ := by
    have := hηγ (x := (t : ℂ)) (by rw [dist_zero_right, hnorm]; exact htη)
    rwa [hγ0, dist_eq_norm] at this
  exact absurd (hdisc _ (hper t hs) hne') (not_le.mpr hsmall)

end Uniformization

end

end SectionConjecture.Masser
