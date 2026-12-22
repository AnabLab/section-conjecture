import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Detection of a missing Kummer translation

For Proposition 11.1 (`prop:kummer2`), a character of 2-power torsion
is primitive at level n > 0 if its restriction to 2-torsion is nonzero.
At the first possible failure, lifting a translation from the preceding
level leaves a discrepancy in 2-torsion. This gives a finite-level
alternative to applying elementary divisors in the full Tate module.
-/

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  (ρ : Γ →* AddMonoid.End M) {P Q : M} {n s : ℕ}

lemma act_mul (g h : Γ) (v : M) : ρ (g * h) v = ρ g (ρ h v) := by
  rw [map_mul]
  rfl

@[simp] lemma act_one (v : M) : ρ 1 v = v := by rw [map_one]; rfl

@[simp] lemma act_inv (g : Γ) (v : M) : ρ g⁻¹ (ρ g v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- Kernel of the action on the entire 2-primary torsion. -/
def InKernel (g : Γ) : Prop :=
  ∀ l : ℕ, ∀ R : M, (2 ^ l : ℕ) • R = 0 → ρ g R = R

/-- The translations attained by elements fixing all 2-primary torsion.
Only the translations killed by 2^n are retained. -/
def orbit (n : ℕ) (Q : M) : AddSubgroup M where
  carrier := {x | (2 ^ n : ℕ) • x = 0 ∧ ∃ g, InKernel ρ g ∧ ρ g Q = Q + x}
  zero_mem' := ⟨smul_zero _, 1, fun _ _ _ => act_one ρ _, by simp⟩
  add_mem' := by
    rintro x y ⟨hx, g, hg, hQ⟩ ⟨hy, k, hk, hQ'⟩
    refine ⟨by rw [smul_add, hx, hy, zero_add], g * k, ?_, ?_⟩
    · intro l R hR
      rw [act_mul, hk l R hR, hg l R hR]
    · rw [act_mul, hQ', map_add, hQ, hg n y hy, add_assoc]
  neg_mem' := by
    rintro x ⟨hx, g, hg, hQ⟩
    refine ⟨by rw [smul_neg, hx, neg_zero], g⁻¹, ?_, ?_⟩
    · intro l R hR
      exact (congrArg (ρ g⁻¹) (hg l R hR)).symm.trans (act_inv ρ g R)
    · have h := act_inv ρ g Q
      have h' := (congrArg (ρ g⁻¹) (hg n x hx)).symm.trans (act_inv ρ g x)
      rw [hQ, map_add, h'] at h
      simpa only [sub_eq_add_neg] using eq_sub_of_add_eq h

/-- A primitive row killing every translation at level n. -/
def Detector (n : ℕ) (Q : M) : Prop :=
  ∃ χ : M →+ AddCircle (1 : ℚ), (∃ v : M, (2 : ℕ) • v = 0 ∧ χ v ≠ 0) ∧
    ∀ z ∈ orbit ρ n Q, χ z = 0

/-- Separation on a quotient of the whole ambient group works even when
the group of local points is infinite. -/
theorem separate (U : AddSubgroup M) {x : M} (hx : x ∉ U) :
    ∃ χ : M →+ AddCircle (1 : ℚ), χ x ≠ 0 ∧ ∀ z ∈ U, χ z = 0 := by
  have h : (x : M ⧸ U) ≠ 0 := mt (QuotientAddGroup.eq_zero_iff x).mp hx
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h
  refine ⟨(AddMonoidHomClass.toAddMonoidHom χ).comp (QuotientAddGroup.mk' U), hχ, ?_⟩
  intro z hz
  change χ ↑z = 0
  rw [(QuotientAddGroup.eq_zero_iff z).mpr hz, map_zero]

/-- Translate any division by 2^s times every 2^n-torsion point. -/
def Covers (s n : ℕ) (Q : M) : Prop :=
  ∀ τ : M, (2 ^ n : ℕ) • τ = 0 → (2 ^ s : ℕ) • τ ∈ orbit ρ n Q

lemma diff_mem (hp : ∀ g, ρ g P = P) (hQ : (2 ^ n : ℕ) • Q = P)
    {g : Γ} (hg : InKernel ρ g) : ρ g Q - Q ∈ orbit ρ n Q := by
  refine ⟨?_, g, hg, by abel⟩
  rw [smul_sub, ← map_nsmul, hQ, hp, sub_self]

lemma early (hs : n ≤ s) (Q : M) : Covers ρ s n Q := by
  intro τ hτ
  obtain ⟨d, hd⟩ := pow_dvd_pow (2 : ℕ) hs
  rw [hd, mul_comm, mul_smul, hτ, smul_zero]
  exact (orbit ρ n Q).zero_mem

/-- At a first failure of coverage a separating character must be
nonzero on the 2-torsion. -/
theorem detect (hp : ∀ g, ρ g P = P) (hQ : (2 ^ (n + 1) : ℕ) • Q = P)
    (hb : Covers ρ s n ((2 : ℕ) • Q)) (hf : ¬Covers ρ s (n + 1) Q) :
    Detector ρ (n + 1) Q := by
  unfold Covers at hf
  push Not at hf
  obtain ⟨τ, hτ, he⟩ := hf
  obtain ⟨χ, hχ, hk⟩ := separate _ he
  rw [pow_succ, mul_smul] at hτ
  obtain ⟨_, g, hg, hm⟩ := hb ((2 : ℕ) • τ) hτ
  refine ⟨χ, ⟨(2 ^ s : ℕ) • τ - (ρ g Q - Q), ?_, ?_⟩, hk⟩
  · rw [map_nsmul] at hm
    rw [smul_sub, smul_sub, hm, smul_comm (2 : ℕ) (2 ^ s : ℕ)]
    abel
  · rw [map_sub, hk _ (diff_mem ρ hp hQ hg), sub_zero]
    exact hχ

/-- Finite-level criterion for the translation ball in Proposition 11.1. -/
theorem covers_of_no_detector (hp : ∀ g, ρ g P = P)
    (hd : ∀ l : ℕ, s < l → ∀ R : M, (2 ^ l : ℕ) • R = P → ¬Detector ρ l R)
    (hQ : (2 ^ n : ℕ) • Q = P) : Covers ρ s n Q := by
  induction n generalizing Q with
  | zero => exact early ρ (Nat.zero_le _) _
  | succ n ih =>
    by_cases hs : n + 1 ≤ s
    · exact early ρ hs _
    have hQ' : (2 ^ n : ℕ) • (2 : ℕ) • Q = P := by rw [← mul_smul, ← pow_succ, hQ]
    by_contra hf
    exact hd _ (lt_of_not_ge hs) Q hQ (detect ρ hp hQ (ih hQ') hf)

end
end SectionConjecture.LogBound.Kummer
