import SectionConjecture.LogBound.MovingGates.Route
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Loop

/-!
# Accuracy trails for the forward and backward transports

The path order and the inverse order are those of [M] 7186–7279. Their
single-step accuracy feeds the annular comparison in [M] 8121–8227 and
`trcal.tex` 289–312.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems MarkedCharts HodgeBounds
open scoped Matrix.Norms.L2Operator

/-- The covariant permutation for a vertex shear, fixing the modes. -/
def modeShear {X : Type} (D : ℕ) (s : Equiv.Perm X) : Equiv.Perm (X × Fin D) :=
  Equiv.prodCongr s⁻¹ (Equiv.refl (Fin D))

/-- Ideal transport in path order, with the shear at every vertex acting on the
labels and each ideal edge `π i` acting on labels and modes. The rightmost factor
acts first, as in [M] 7186–7279. -/
def idealPermutation {X : Type} (D : ℕ) {n : ℕ}
    (shear : Fin (n + 1) → Equiv.Perm X) (π : Fin n → Equiv.Perm (X × Fin D)) :
    Equiv.Perm (X × Fin D) :=
  ((List.finRange n).map (fun i => modeShear D (shear i.succ) * π i)).reverse.prod *
    modeShear D (shear 0)

section Trail

variable {Y : Type} [Fintype Y] [DecidableEq Y]

private theorem single_click {K d : ℝ} {p : Equiv.Perm Y} {A : Matrix Y Y ℂ}
    (h : ‖A - p.pmat ℂ‖ ≤ K * Real.exp (-d)) : Trail (Jet.Click K d) 1 1 p A :=
  Trail.single (by simpa only [Jet.Click, inv_one, mul_one] using h)

private theorem mul_click {K d : ℝ} {l n : ℕ} {p q : Equiv.Perm Y} {A B : Matrix Y Y ℂ}
    (t : Trail (Jet.Click K d) l 1 q B) (s : Trail (Jet.Click K d) n 1 p A) :
    Trail (Jet.Click K d) (l + n) 1 (q * p) (B * A) := by
  have t' : Trail (Jet.Click K d) l p (q * p) B := by
    simpa only [one_mul] using t.mapVertices (S := Jet.Click K d) (fun r => r * p)
      (fun {x y U} h => by
        have e : y * p * (x * p)⁻¹ = y * x⁻¹ := by group
        simpa only [Jet.Click, e] using h)
  exact t'.mul s

end Trail

section Shear

variable {X : Type} [DecidableEq X]

private theorem shearMat_eq_modeShear (D : ℕ) (s : Equiv.Perm X) :
    (shearMat D s : Matrix (X × Fin D) (X × Fin D) ℂ) = (modeShear D s).pmat ℂ := by
  have h : (shearMat D s : Matrix (X × Fin D) (X × Fin D) ℂ) =
      (Equiv.prodCongr s (Equiv.refl (Fin D))).symm.pmat ℂ := rfl
  simpa only [modeShear, Equiv.Perm.inv_def, Equiv.prodCongr_symm, Equiv.refl_symm] using h

variable [Fintype X]

private theorem shear_click {K : ℝ} (hK : 0 ≤ K) (D : ℕ) (s : Equiv.Perm X) :
    Trail (Jet.Click K D) 1 1 (modeShear D s) (shearMat D s) := by
  apply single_click
  rw [shearMat_eq_modeShear, sub_self, norm_zero]
  exact mul_nonneg hK (Real.exp_pos _).le

private theorem shear_inv_click {K : ℝ} (hK : 0 ≤ K) (D : ℕ) (s : Equiv.Perm X) :
    Trail (Jet.Click K D) 1 1 ((modeShear D s)⁻¹) (shearMat D s⁻¹) := by
  simpa only [modeShear, Equiv.Perm.inv_def, Equiv.prodCongr_symm, Equiv.refl_symm] using
    shear_click hK D s⁻¹

end Shear

/-- A path with `n` accurate pure steps and `n + 1` exact shears gives two
accuracy trails with inverse ideal permutations. These are the inputs to the
doubling estimate of [M] 7186–7279 used in the annular comparison
([M] 8121–8227 and `trcal.tex` 289–312). -/
theorem forward_backward_trail {S : Bottom} {P : MarkedChart S} {X : Type}
    [Fintype X] [DecidableEq X] (σ : qbar →+* ℂ) (ρ : P.G → Equiv.Perm X) (D m : ℕ)
    {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm X)
    (γ : Fin (n + 1) → P.F.A →+* ℂ)
    (π : Fin n → Equiv.Perm (X × Fin D)) {K : ℝ} (hK : 0 ≤ K)
    (hforward : ∀ i, ‖step σ ρ D m (γ i.castSucc) (γ i.succ) - (π i).pmat ℂ‖ ≤
      K * Real.exp (-(D : ℝ)))
    (hbackward : ∀ i, ‖step σ ρ D m (γ i.succ) (γ i.castSucc) - ((π i)⁻¹).pmat ℂ‖ ≤
      K * Real.exp (-(D : ℝ))) :
    Trail (Jet.Click K D) (n + (n + 1)) 1 (idealPermutation D shear π)
      (forward σ ρ D m shear γ) ∧
    Trail (Jet.Click K D) (n + (n + 1)) 1 (idealPermutation D shear π)⁻¹
      (backward σ ρ D m shear γ) := by
  induction n with
  | zero =>
    simp only [idealPermutation, forward, backward, List.finRange_zero, List.map_nil,
      List.reverse_nil, List.prod_nil, one_mul, Fin.last_zero, Nat.zero_add]
    exact ⟨shear_click hK D (shear 0), shear_inv_click hK D (shear 0)⟩
  | succ n ih =>
    let nextShear (i : Fin (n + 1)) := shear i.succ
    let nextMark (i : Fin (n + 1)) := γ i.succ
    let nextIdeal (i : Fin n) := π i.succ
    obtain ⟨hf, hb⟩ := ih nextShear nextMark nextIdeal
      (fun i => hforward i.succ) (fun i => hbackward i.succ)
    have hp : idealPermutation D shear π =
        idealPermutation D nextShear nextIdeal * π 0 * modeShear D (shear 0) := by
      simp only [idealPermutation, List.finRange_succ, List.map_cons, List.map_map,
        List.reverse_cons, List.prod_append, List.prod_singleton,
        Function.comp_def, nextShear, nextIdeal, mul_assoc]
    have f0 := single_click (hforward 0)
    have b0 := single_click (hbackward 0)
    have hindex (i : Fin n) : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    have hlen : (n + (n + 1)) + 1 + 1 = (n + 1) + (n + 1 + 1) := by omega
    constructor
    · have hprod := mul_click (mul_click hf f0) (shear_click hK D (shear 0))
      rw [hlen] at hprod
      rw [hp]
      convert hprod using 1
      simp only [forward, List.finRange_succ, List.map_cons, List.map_map,
        List.reverse_cons, List.prod_append, List.prod_singleton,
        Function.comp_def, nextShear, nextMark, Fin.castSucc_zero, hindex, mul_assoc]
    · have hprod := mul_click (mul_click (shear_inv_click hK D (shear 0)) b0) hb
      rw [show (1 + 1) + (n + (n + 1)) = (n + 1) + (n + 1 + 1) by omega] at hprod
      simpa only [hp, mul_inv_rev, backward, List.finRange_succ, List.map_cons, List.map_map,
        List.prod_cons, Function.comp_def, nextShear, nextMark, Fin.castSucc_zero,
        Fin.succ_last, hindex, mul_assoc] using hprod

end
end SectionConjecture.LogBound.MovingGates.Vertical
