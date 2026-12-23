import SectionConjecture.Masser.S4.GEq.Periodic
import SectionConjecture.Masser.S4.GEq.Cauchy
import SectionConjecture.Masser.S7.Philippon.Hilbert

/-!
# S4. `dim E ≤ g`

Let `p` be a form of degree `ν`, `F = p ∘ θ` and `S = sup_z ‖F(z)‖ / ‖θ(z)‖ ^ ν` (finite,
attained on the ball `‖z‖ ≤ r` of `exists_ratio_eq`). Put `ρ = 4 r`. If the Cauchy
coefficients `c_d(F)` on the torus of radius `ρ` vanish for all `d` with `d i < T`, the
Schwarz lemma and the growth of `θ` give `S ≤ 2 ^ g e ^ (A ν) S / 2 ^ T` with
`A = c (2 + r² + ρ²)`; for `T = g + 1 + K ν` with `e ^ A < 2 ^ K` this forces `S = 0`, so
`p` vanishes on `E`. Hence `h(E, ν) ≤ T ^ g = O((ν + 1) ^ g)`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial

namespace SectionConjecture.Masser

noncomputable section

namespace Uniformization

open PS S4

variable {σ : Type} [Fintype σ] {E : ProjGroup σ} (U : Uniformization E)

theorem differentiable_eval_theta (p : MvPolynomial σ ℂ) :
    Differentiable ℂ fun z => eval (U.θ z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (U.entire i)

theorem exists_growth : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, ‖U.θ z‖ ≤ Real.exp (c * (1 + ‖z‖ ^ 2)) ∧
    Real.exp (-(c * (1 + ‖z‖ ^ 2))) ≤ ‖U.θ z‖ := by
  obtain ⟨c, hc⟩ := U.growth
  refine ⟨|c|, abs_nonneg c, fun z => ⟨(hc z).1.trans ?_, le_trans ?_ (hc z).2⟩⟩
  · gcongr
    exact le_abs_self c
  · gcongr
    exact le_abs_self c

/-- The multi-index with entries `j i`. -/
def boxIndex {T : ℕ} (j : Fin U.g → Fin T) : Fin U.g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (j i : ℕ)

/-- The Cauchy coefficients of `p ∘ θ` with all entries `< T`. -/
def coeffMap (ρ : ℝ) (hρ : 0 < ρ) (ν T : ℕ) :
    homogeneousSubmodule σ ℂ ν →ₗ[ℂ] ((Fin U.g → Fin T) → ℂ) where
  toFun p j := cauchyCoeff ρ (fun z => eval (U.θ z) (p : MvPolynomial σ ℂ)) (U.boxIndex j)
  map_add' p q := by
    funext j
    simp only [Submodule.coe_add, map_add, Pi.add_apply]
    exact cauchyCoeff_add hρ (U.differentiable_eval_theta _).continuous
      (U.differentiable_eval_theta _).continuous _
  map_smul' a p := by
    funext j
    simp only [SetLike.val_smul, smul_eval, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    exact cauchyCoeff_smul ρ a _ _

theorem dim_le_g : PS.dim (Set.range E.ι) ≤ U.g := by
  obtain ⟨r, hr1, hr⟩ := U.exists_ratio_eq
  obtain ⟨c, hc0, hc⟩ := U.exists_growth
  set ρ : ℝ := 4 * r with hρdef
  have hρ : 0 < ρ := by positivity
  set A := c * (2 + r ^ 2 + ρ ^ 2)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (Real.exp A) (one_lt_two : (1 : ℝ) < 2)
  refine S7b.dim_le_of_bound (C := (((U.g + 1 + K : ℕ) : ℝ)) ^ U.g) fun ν => ?_
  set T := U.g + 1 + K * ν
  have hker : LinearMap.ker (U.coeffMap ρ hρ ν T) ≤ vanishing (Set.range E.ι) ν := by
    intro p hp
    rw [LinearMap.mem_ker] at hp
    have hpν := (mem_homogeneousSubmodule _ _).mp p.2
    set F : (Fin U.g → ℂ) → ℂ := fun z => eval (U.θ z) (p : MvPolynomial σ ℂ)
    have hF : Differentiable ℂ F := U.differentiable_eval_theta _
    have h0 : ∀ d : Fin U.g →₀ ℕ, (∀ i, d i < T) → cauchyCoeff ρ F d = 0 := by
      intro d hd
      have := congrFun hp fun i => ⟨d i, hd i⟩
      have hd' : U.boxIndex (fun i => (⟨d i, hd i⟩ : Fin T)) = d := by
        ext i
        simp [boxIndex]
      rw [← hd']
      exact this
    set R := fun z => U.ratio (p : MvPolynomial σ ℂ) ν z
    have hbdd : BddAbove (Set.range R) :=
      ⟨_, by rintro _ ⟨z, rfl⟩; exact U.ratio_le hpν z⟩
    set S := ⨆ z, R z
    have hRS : ∀ z, R z ≤ S := fun z => le_ciSup hbdd z
    have hS0 : 0 ≤ S := (U.ratio_nonneg _ _ 0).trans (hRS 0)
    have hFR : ∀ z, ‖F z‖ = R z * ‖U.θ z‖ ^ ν := fun z => by
      simp only [R, ratio, F]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (U.norm_theta_pos z).ne')]
    have hM : ∀ ζ : Fin U.g → ℂ, ‖ζ‖ ≤ ρ →
        ‖F ζ‖ ≤ S * Real.exp (c * (1 + ρ ^ 2)) ^ ν := by
      intro ζ hζ
      rw [hFR]
      refine mul_le_mul (hRS ζ) (pow_le_pow_left₀ (norm_nonneg _) ((hc ζ).1.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc0))) ν)
        (pow_nonneg (norm_nonneg _) _) hS0
      nlinarith [norm_nonneg ζ]
    have hsmall : ∀ z, R z ≤ S / 2 := by
      intro z
      obtain ⟨y, hy, hyz⟩ := hr hpν z
      rw [show R z = R y from hyz]
      have hyρ : ‖y‖ ≤ ρ / 4 := by rw [hρdef]; linarith
      have hFy := norm_le_of_cauchyCoeff_eq_zero hρ hF hM h0 hyρ
      have hθy : Real.exp (-(c * (1 + r ^ 2))) ≤ ‖U.θ y‖ := by
        refine le_trans ?_ (hc y).2
        gcongr
      have hRy : R y ≤ ‖F y‖ * Real.exp (c * (1 + r ^ 2)) ^ ν := by
        simp only [R, ratio, F]
        rw [div_le_iff₀ (pow_pos (U.norm_theta_pos y) _), mul_assoc, ← mul_pow]
        refine le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ?_)
        calc (1 : ℝ) = Real.exp (c * (1 + r ^ 2)) * Real.exp (-(c * (1 + r ^ 2))) := by
              rw [← Real.exp_add]; simp
          _ ≤ Real.exp (c * (1 + r ^ 2)) * ‖U.θ y‖ := by gcongr
      have hexp : Real.exp (c * (1 + ρ ^ 2)) * Real.exp (c * (1 + r ^ 2)) = Real.exp A := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc R y ≤ 2 ^ U.g * (S * Real.exp (c * (1 + ρ ^ 2)) ^ ν) / 2 ^ T *
            Real.exp (c * (1 + r ^ 2)) ^ ν := hRy.trans (by gcongr)
        _ = 2 ^ U.g * S * Real.exp A ^ ν / 2 ^ T := by
            rw [← hexp, mul_pow]
            ring
        _ ≤ 2 ^ U.g * S * ((2 : ℝ) ^ K) ^ ν / 2 ^ T := by
            gcongr
        _ = S / 2 := by
            rw [← pow_mul]
            simp only [T, pow_add, pow_one]
            field_simp
    have hS : S ≤ S / 2 := ciSup_le hsmall
    have hRz : ∀ z, R z = 0 := fun z =>
      le_antisymm ((hRS z).trans (by linarith)) (U.ratio_nonneg _ _ _)
    exact U.mem_vanishing_of_eval_theta p fun z => U.eval_theta_eq_zero_of_ratio z (hRz z)
  have h1 := S7b.hilbertFn_le_of_ker_le _ hker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at h1
  have hT : T ≤ (U.g + 1 + K) * (ν + 1) := by
    simp only [T]
    nlinarith
  calc (hilbertFn (Set.range E.ι) ν : ℝ) ≤ ((T ^ U.g : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ((((U.g + 1 + K) * (ν + 1)) ^ U.g : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left hT _
    _ = ((U.g + 1 + K : ℕ) : ℝ) ^ U.g * ((ν : ℝ) + 1) ^ U.g := by
        rw [Nat.cast_pow, Nat.cast_mul, mul_pow]
        push_cast
        ring

end Uniformization

end

end SectionConjecture.Masser
