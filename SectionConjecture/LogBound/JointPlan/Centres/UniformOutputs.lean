import SectionConjecture.LogBound.JointPlan.Centres.Outputs

/-!
# Bounded sections of the output projection, uniformly in the Hodge data

Lemma 17.1, the upper rows `I`, `P_c`, `C` and `CX` (trrank 200–207), with constants that
depend only on the shape, the degrees and the order, as the rank calculation needs.

In `Extension.outputSections` the constants depend on the Hodge data through the number of
low monomials and through three choices. The low monomials are output columns
(`Outputs.card_low_le`), reading coefficients gives a left inverse of `includeJetL` that does
not increase coefficients (`HodgeData.includeJetInv`), and `keep` has norm at most one
(`Outputs.norm_keep_le`). The remaining choice, a right inverse of the rescaled effect of the
restriction on its range, is a hypothesis of `Extension.outputSections'`, with the conversion
bound as its bound.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open scoped Matrix

/-! ### Reading coefficients -/

/-- The jet with the given coefficients below the truncation order. -/
def jetOfCoeff (σ : Type) [Finite σ] (n : ℕ) : (Low σ n → ℂ) →ₗ[ℂ] Ambient.Space ℂ σ n :=
  (Ambient.proj ℂ σ n).toLinearMap ∘ₗ
    Fintype.linearCombination ℂ fun m : Low σ n => monomial m.val (1 : ℂ)

/-- `jetOfCoeff` is a right inverse of `jetCoeff`. -/
@[simp] theorem jetCoeff_jetOfCoeff {σ : Type} [Finite σ] {n : ℕ} (c : Low σ n → ℂ) :
    jetCoeff σ n (jetOfCoeff σ n c) = c := by
  classical
  funext m
  change jetCoeff σ n (Ambient.proj ℂ σ n (∑ m', c m' • monomial m'.val (1 : ℂ))) m = c m
  rw [jetCoeff_proj, coeff_sum_apply, Finset.sum_eq_single m]
  · rw [coeff_smul_apply, coeff_monomial_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro m' _ hm'
    have hne : m'.val ≠ m.val := fun he => hm' (Subtype.ext he)
    rw [coeff_smul_apply, coeff_monomial_apply, ite_eq_right hne, smul_zero]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

namespace HodgeData

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} (a : HodgeData S H)
  (i : Fin R)

/-- A left inverse of `includeJetL`: read the coefficients of the point monomials and of the
positive powers of the time variable. -/
def includeJetInv : Ambient.Space ℂ a.outputVariables.α (i.val + 1) →ₗ[ℂ]
    Ambient.Joint a.jets.pointVariables.α i.val :=
  ((jetOfCoeff _ _ ∘ₗ LinearMap.pi fun m : Low a.jets.pointVariables.α (i.val + 1) =>
      LinearMap.proj ⟨m.val.mapDomain fun j => a.outputCoordinates (.inl j), by
        rw [Finsupp.degree_mapDomain]; exact m.prop⟩).prod
    (LinearMap.pi fun j : Fin i.val =>
      LinearMap.proj ⟨Finsupp.single (a.outputCoordinates (.inr ())) (j.val + 1), by
        rw [Finsupp.degree_single]; omega⟩)) ∘ₗ jetCoeff _ _

/-- The point part of `includeJetInv`: the coefficients of the embedded point monomials. -/
theorem includeJetInv_fst (y : Ambient.Space ℂ a.outputVariables.α (i.val + 1)) :
    (a.includeJetInv i y).1 = jetOfCoeff _ _ fun m => jetCoeff _ _ y
      ⟨m.val.mapDomain fun j => a.outputCoordinates (.inl j), by
        rw [Finsupp.degree_mapDomain]; exact m.prop⟩ :=
  rfl

/-- The time part of `includeJetInv`: the coefficients of the positive time powers. -/
theorem includeJetInv_snd (y : Ambient.Space ℂ a.outputVariables.α (i.val + 1)) :
    (a.includeJetInv i y).2 = fun j => jetCoeff _ _ y
      ⟨Finsupp.single (a.outputCoordinates (.inr ())) (j.val + 1), by
        rw [Finsupp.degree_single]; omega⟩ :=
  rfl

/-- `includeJetInv` is a left inverse of `includeJet`. -/
theorem includeJetInv_includeJet (x : Ambient.Joint a.jets.pointVariables.α i.val) :
    a.includeJetInv i (a.includeJet i x) = x := by
  refine Prod.ext (jetCoeff_injective ?_) (funext fun j => ?_)
  · rw [includeJetInv_fst, jetCoeff_jetOfCoeff]
    exact funext fun m => a.jetCoeff_includeJet_point i x m
  · rw [includeJetInv_snd]
    exact a.jetCoeff_includeJet_time i x j

/-- The left inverse `includeJetInv` does not increase coefficients. -/
theorem norm_jointCoeff_includeJetInv_le (y : Ambient.Space ℂ a.outputVariables.α (i.val + 1)) :
    ‖jointCoeff a.jets.pointVariables.α i.val (a.includeJetInv i y)‖ ≤
      ‖jetCoeff a.outputVariables.α (i.val + 1) y‖ := by
  have hy : ∀ m, ‖jetCoeff a.outputVariables.α (i.val + 1) y m‖ ≤
      ‖jetCoeff a.outputVariables.α (i.val + 1) y‖ := norm_le_pi_norm _
  change ‖(jetCoeff a.jets.pointVariables.α (i.val + 1) (a.includeJetInv i y).1,
    (a.includeJetInv i y).2)‖ ≤ _
  rw [Prod.norm_def, includeJetInv_fst, includeJetInv_snd, jetCoeff_jetOfCoeff]
  exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => hy _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hy _)

end HodgeData

/-! ### Uniform bounded sections -/

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

/-- Uniform form of `Extension.outputSections` (Lemma 17.1, trrank 200–207): `C` and `N`
depend only on `S h d R H`. The Hodge data enter only through a bounded right inverse of the
rescaled effect of this restriction, at every active step. The proof gives `N = 4R + 3` and
`C = n² (2(n + 1))^(2R) + 2`, where `n` is the number of outputs. -/
theorem Extension.outputSections' :
    ∃ (C : ℝ) (N : ℕ), ∀ (mode : Preliminary) (keepI keepC keepX : Bool), mode ≠ .full →
      ∀ (A : HodgeData S H) {b : Location A false} (E : Extension b) (B : ℝ),
      Conversion E B → (∀ j, ‖E.output j‖ ≤ B) →
      (∀ i : Fin R, ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
          (∀ y ∈ LinearMap.range (Outputs.weff₀ A i ∘ₗ Outputs.keep mode keepI keepC keepX),
            Outputs.weff₀ A i (Outputs.keep mode keepI keepC keepX (G y)) = y) ∧
          ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖) →
      ∀ (keepN : Bool) (r : ℤ),
      ∃ ρ : Matrix (Param S h d R) (Param S h d R) ℂ,
        (∀ q, Restricted mode keepI keepC keepX keepN q → Param.output q = 0 → ρ *ᵥ q = q) ∧
        (∀ q, Restricted mode keepI keepC keepX keepN q → E.activeAt r q →
          Restricted mode keepI keepC keepX keepN (ρ *ᵥ q) ∧ Param.output (ρ *ᵥ q) = 0 ∧
            E.activeAt r (ρ *ᵥ q)) ∧
        ∀ j k, ‖ρ j k‖ ≤ C * max 1 B ^ N := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (Fintype.card S.output.α : ℝ) ^ 2 *
      ((Fintype.card S.output.α + 1) * 2) ^ (2 * R) = c := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [← hc]
    positivity
  refine ⟨c + 1 + 1, 4 * R + 3,
    fun mode keepI keepC keepX hmode A {b} E B hconv _ hG keepN r => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans hconv.time.1
  have hM : 1 ≤ max 1 B := le_max_left _ _
  have hBM : B ≤ max 1 B := le_max_right _ _
  have hMN : 1 ≤ max 1 B ^ (4 * R + 3) := one_le_pow₀ hM
  obtain ⟨ρ, h1, h2, h3⟩ := E.exists_retraction_of_sections mode keepI keepC keepX keepN r
    (K := (c + 1) * max 1 B ^ (4 * R + 3)) (by nlinarith) fun i hi => by
      subst hi
      obtain ⟨G, hG1, hG2⟩ := hG i
      obtain ⟨σ, s1, s2, s3, s4⟩ := Outputs.exists_step_section_of_inverses A i mode hmode
        keepI keepC keepX keepN G hG1 hB hG2 (A.includeJetInv i) (A.includeJetInv_includeJet i)
        zero_le_one (fun y => by rw [one_mul]; exact A.norm_jointCoeff_includeJetInv_le i y)
        E hconv
      rw [hc] at s4
      refine ⟨σ, s1, s2, s3, fun a => (s4 a).trans ?_⟩
      have hk : B * 1 * c + 1 ≤ (c + 1) * max 1 B := by nlinarith
      calc (B * 1 * c + 1) * max 1 B ^ (4 * R + 2) * ‖a‖
          ≤ (c + 1) * max 1 B * max 1 B ^ (4 * R + 2) * ‖a‖ := by gcongr
        _ = (c + 1) * max 1 B ^ (4 * R + 3) * ‖a‖ := by ring
  exact ⟨ρ, h1, h2, fun j k => (h3 j k).trans (by nlinarith)⟩

end
end SectionConjecture.LogBound.JointPlan.Centres
