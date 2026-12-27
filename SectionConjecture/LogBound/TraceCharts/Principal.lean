import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import SectionConjecture.LogBound.TraceCharts.Implicit

/-!
# A principal chart with controlled local coefficients

Trmark 453–462. A Bézout relation on the marked space keeps at
least one denominator away from zero. Use the same chart for all
coefficients, including the entries from the inverse Jacobian.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section
open Real (exp)

variable {R : Type} [CommRing R] {J : Type} [Fintype J]

/-- The regular function estimate on a family of complex points
indexed by a nonnegative trace depth. -/
def Growth (P : ℝ → (R →+* ℂ) → Prop) : Prop :=
  ∀ a : R, ∃ B > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ φ, P L φ → ‖φ a‖ ≤ exp (B * (1 + L))

private theorem majorant {ι : Type} [Finite ι] (b : ι → ℝ) :
    ∃ B > (0 : ℝ), ∀ i, b i ≤ B := by
  obtain ⟨u, hu⟩ := (Set.finite_range b).bddAbove
  exact ⟨max 1 u, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun i => (hu (Set.mem_range_self i)).trans (le_max_right _ _)⟩

namespace Growth

variable {P : ℝ → (R →+* ℂ) → Prop} (h : Growth P)
include h

/-- A single principal open at each point with a uniform lower
bound on its defining function, even when the space is disconnected. -/
theorem denominator (d : J → R) (hd : 1 ∈ Ideal.span (Set.range d)) :
    ∃ C > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ φ, P L φ → ∃ j, exp (-C * (1 + L)) ≤ ‖φ (d j)‖ := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hd
  choose b _ hb using fun j => h (a j)
  obtain ⟨B, hB, hbound⟩ := majorant b
  let N : ℝ := Fintype.card J
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨B + N, by positivity, fun L hL φ hφ => ?_⟩
  by_contra! hsmall
  have he : ∑ j, φ (a j) * φ (d j) = 1 := by
    simpa only [map_sum, map_mul, map_one] using congrArg φ ha
  have hlt : N < exp (N * (1 + L)) := by
    nlinarith [Real.add_one_le_exp (N * (1 + L))]
  apply (not_lt_of_ge (le_refl (1 : ℝ)))
  calc
    (1 : ℝ) = ‖∑ j, φ (a j) * φ (d j)‖ := by rw [he, norm_one]
    _ ≤ ∑ j, ‖φ (a j) * φ (d j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : J, exp (-(N * (1 + L))) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, show -(N * (1 + L)) =
        b j * (1 + L) + (-(b j + N) * (1 + L)) by ring, Real.exp_add]
      refine mul_le_mul (hb j L hL φ hφ) ((hsmall j).le.trans ?_)
        (norm_nonneg _) (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (add_le_add_left (hbound j) _)) (by positivity))
    _ = N * (exp (N * (1 + L)))⁻¹ := by simp [N, Real.exp_neg]
    _ < 1 := by rwa [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]

/-- Evaluate a regular function on a principal open. The only
additional contribution to the exponent is the denominator's
exponent multiplied by its fixed order. -/
theorem localized {S : Type} [CommRing S] [Algebra R S] (d : R)
    [IsLocalization.Away d S] (a : S) {C : ℝ} (hC : 0 < C) :
    ∃ B > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ φ, P L φ → exp (-C * (1 + L)) ≤ ‖φ d‖ →
      ∀ ψ : S →+* ℂ, ψ.comp (algebraMap R S) = φ → ‖ψ a‖ ≤ exp (B * (1 + L)) := by
  obtain ⟨n, b, he⟩ := IsLocalization.Away.surj d a
  obtain ⟨A, hA, hb⟩ := h b
  refine ⟨A + n * C, by positivity, fun L hL φ hφ hd ψ hψ => ?_⟩
  subst φ
  have hn := congrArg (fun x => ‖ψ x‖) he
  simp only [map_mul, map_pow, norm_mul, norm_pow] at hn
  apply le_of_mul_le_mul_right _ (pow_pos (Real.exp_pos (-C * (1 + L))) n)
  calc
    _ ≤ ‖ψ a‖ * ‖ψ (algebraMap R S d)‖ ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hd n) (norm_nonneg _)
    _ ≤ exp (A * (1 + L)) := hn.trans_le (hb L hL _ hφ)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

end Growth

/-- A centred chart on `D(d)`. The entries after solving for the
linear part may have arbitrary fixed pole orders along `d = 0`. -/
structure Presentation (R : Type) [CommRing R] where
  d : R
  I : Type
  [finite : Fintype I]
  n : ℕ
  m : ℕ
  M : Terms I (Fin n → ℂ) (Fin m → ℂ)
  coeff : I → Localization.Away d

attribute [local instance] Presentation.finite

namespace Presentation

variable (A : Presentation R)

/-- At one lift choose the actual extension to the localization.
The coefficient bounds and branch concern that same specialization. -/
def Solved (C L : ℝ) (φ : R →+* ℂ) : Prop :=
  exp (-C * (1 + L)) ≤ ‖φ A.d‖ ∧
    ∃ ψ : Localization.Away A.d →+* ℂ,
      ψ.comp (algebraMap R (Localization.Away A.d)) = φ ∧
      (∀ i, ‖ψ (A.coeff i)‖ ≤ exp (C * (1 + L))) ∧
      ∃ f, A.M.Branch (ψ ∘ A.coeff) (exp (-C * (1 + L))) f

/-- A larger common exponent preserves the result and restricts
only the input ball of the chosen solution. -/
theorem Solved.mono {A : Presentation R} {C C' L : ℝ} {φ : R →+* ℂ}
    (h : A.Solved C L φ) (hL : 0 ≤ L) (hle : C ≤ C') : A.Solved C' L φ := by
  have hs := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hle) (show 0 ≤ 1 + L by positivity))
  obtain ⟨hd, ψ, hψ, he, f, hf⟩ := h
  exact ⟨hs.trans hd, ψ, hψ, fun i => (he i).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (by positivity))), f, hf.restrict hs⟩

variable {P : ℝ → (R →+* ℂ) → Prop}

/-- One chart can be used wherever its denominator meets the
threshold. No nonvanishing conditions on the other charts enter. -/
theorem solve (h : Growth P) {D : ℝ} (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ φ, P L φ → exp (-D * (1 + L)) ≤ ‖φ A.d‖ →
      A.Solved C L φ := by
  choose b _ hb using fun i => h.localized A.d (A.coeff i) hD
  obtain ⟨B, hB, hbound⟩ := majorant b
  obtain ⟨C, hC, hsol⟩ := A.M.radius hB.le
  let E := max D (max B C)
  have hd : D ≤ E := le_max_left _ _
  have hbc : max B C ≤ E := le_max_right _ _
  refine ⟨E, lt_of_lt_of_le hD hd, fun L hL φ hφ hδ => ?_⟩
  have hu : IsUnit (φ A.d) := isUnit_iff_ne_zero.mpr
    (norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hδ))
  let ψ : Localization.Away A.d →+* ℂ := IsLocalization.Away.lift A.d hu
  have hψ : ψ.comp (algebraMap R (Localization.Away A.d)) = φ :=
    RingHom.ext (IsLocalization.Away.lift_eq A.d hu)
  have hm {a b : ℝ} (hab : a ≤ b) : exp (a * (1 + L)) ≤ exp (b * (1 + L)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (by positivity))
  have hc (i) : ‖ψ (A.coeff i)‖ ≤ exp (B * (1 + L)) :=
    (hb i L hL φ hφ hδ ψ hψ).trans (hm (hbound i))
  obtain ⟨f, hf⟩ := hsol L hL (ψ ∘ A.coeff) hc
  exact ⟨(hm (neg_le_neg hd)).trans hδ, ψ, hψ,
    fun i => (hc i).trans (hm ((le_max_left _ _).trans hbc)),
    f, hf.restrict (hm (neg_le_neg ((le_max_right _ _).trans hbc)))⟩

/-- The family can have different equations, numbers of variables
and denominator powers on different principal opens. -/
theorem cover (h : Growth P) (A : J → Presentation R)
    (hd : 1 ∈ Ideal.span (Set.range fun j => (A j).d)) :
    ∃ C > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ φ, P L φ → ∃ j, (A j).Solved C L φ := by
  obtain ⟨D, hD, hgood⟩ := h.denominator (fun j => (A j).d) hd
  choose b _ hb using fun j => (A j).solve h hD
  obtain ⟨C, hC, hbound⟩ := majorant b
  refine ⟨C, hC, fun L hL φ hφ => ?_⟩
  obtain ⟨j, hj⟩ := hgood L hL φ hφ
  exact ⟨j, (hb j L hL φ hφ hj).mono hL (hbound j)⟩

end Presentation
end
end SectionConjecture.LogBound.TraceCharts
