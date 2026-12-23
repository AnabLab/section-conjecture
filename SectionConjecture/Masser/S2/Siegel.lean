import OAI.NumberTheory.Transcendence.Shared.ConjugateSiegel
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# S2b. Siegel's lemma in height form (Masser 1984, Lemma 6)

`M` linear forms in `N ≥ 4 d M` unknowns, with coefficients in a number field of degree
`≤ d` and affine heights `≤ H`, have a nonzero integer zero `x` with
`log |xⱼ| ≤ C (log N + d H + 1)`, `C` absolute (here `C = 4`), for `H ≥ 0`.

Proof: clear denominators row by row (a natural denominator `≤ exp(d H)`,
`Arith.exists_nat_denom`), so that the entries are algebraic integers of house
`≤ exp(2 d H)`, and apply openai/math's `Shared.conjugate_siegel` (no discriminant).
Reference: Anderson–Masser, *Lower bounds for heights on elliptic curves*, Math. Z. 174
(1980), Proposition p. 32; Bombieri–Gubler, *Heights*, §2.9.
-/

namespace SectionConjecture.Masser

open OAI.NumberTheory.Transcendence

open Arith in
/-- The Galois conjugates of a family generating a field of degree `≤ d` are given by `d`
automorphisms. -/
theorem exists_galois_list_of_jointDegree_le {ι : Type*} (x : ι → qbar)
    (hx : (Set.range x).Finite) {d : ℕ} (hd : jointDegree x ≤ d) :
    ∃ g : Fin d → GQ, ∀ σ : GQ, ∃ l, ∀ i, σ (x i) = g l (x i) := by
  classical
  set F := jointField x
  have : NumberField F := jointDegree_pos_iff.mp (jointDegree_pos hx)
  let r : GQ → (F →ₐ[ℚ] qbar) := fun σ => σ.toAlgHom.comp F.val
  set n := Nat.card (F →ₐ[ℚ] qbar)
  have hn : n ≤ d := (card_algHom_le_finrank ℚ F qbar).trans hd
  let e : (F →ₐ[ℚ] qbar) ≃ Fin n := Finite.equivFin _
  let pick : (F →ₐ[ℚ] qbar) → GQ := fun φ => if h : ∃ σ, r σ = φ then h.choose else 1
  refine ⟨fun l => if h : l.val < n then pick (e.symm ⟨l, h⟩) else 1, fun σ => ?_⟩
  refine ⟨⟨e (r σ), (e (r σ)).isLt.trans_le hn⟩, fun i => ?_⟩
  have hex : ∃ τ, r τ = r σ := ⟨σ, rfl⟩
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply, pick, hex]
  have h := congrArg (fun φ : F →ₐ[ℚ] qbar => φ ⟨x i, mem_jointField x i⟩) hex.choose_spec
  exact h.symm

theorem exists_int_solution :
    ∃ C : ℝ, 0 < C ∧ ∀ {I J : Type} [Fintype I] [Fintype J] (a : I → J → ℂ) (d : ℕ) (H : ℝ),
      (∀ i j, IsAlgebraic ℚ (a i j)) →
      Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range fun p : I × J => a p.1 p.2)) ≤ d →
      0 ≤ H → (∀ i, Arith.affineHeight (a i) ≤ H) → 4 * d * Fintype.card I ≤ Fintype.card J →
      0 < Fintype.card J →
      ∃ x : J → ℤ, x ≠ 0 ∧ (∀ i, ∑ j, a i j * x j = 0) ∧
        ∀ j, Real.log |(x j : ℝ)| ≤ C * (Real.log (Fintype.card J) + d * H + 1) := by
  refine ⟨4, by norm_num, fun {I J} _ _ a d H halg hdeg hH0 hH hcard hJ => ?_⟩
  classical
  -- Lift the coefficients to `qbar`.
  have hmem : ∀ i j, a i j ∈ qbar := fun i j => mem_algebraicClosure_iff.mpr (halg i j)
  let b : I → J → qbar := fun i j => ⟨a i j, hmem i j⟩
  have hb : ∀ i j, (qbar.val : qbar →+* ℂ) (b i j) = a i j := fun _ _ => rfl
  have hdegb : ∀ i, Arith.jointDegree (b i) ≤ d := by
    intro i
    refine (Arith.jointDegree_le_of_subset (y := fun p : I × J => b p.1 p.2)
      (Set.finite_range _) ?_).trans ?_
    · rintro _ ⟨j, rfl⟩
      exact ⟨(i, j), rfl⟩
    · rw [← Arith.jointDegree_map (qbar.val : qbar →+* ℂ)]
      exact hdeg
  have hhb : ∀ i, Arith.affineHeight (b i) ≤ H := fun i => by
    rw [← Arith.affineHeight_map (qbar.val : qbar →+* ℂ)]
    exact hH i
  have hdH : 0 ≤ (d : ℝ) * H := by positivity
  -- Clear denominators.
  have hden : ∀ i, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp (d * H) ∧
      ∀ j, IsIntegral ℤ ((D : qbar) * b i j) := by
    intro i
    obtain ⟨D, hD, hD', hD''⟩ := Arith.exists_nat_denom (x := b i) (Set.finite_range _)
    refine ⟨D, hD, hD'.trans (Real.exp_le_exp.mpr ?_), hD''⟩
    exact mul_le_mul (Nat.cast_le.mpr (hdegb i)) (hhb i) (Arith.affineHeight_nonneg _)
      (Nat.cast_nonneg _)
  choose D hD hDexp hDint using hden
  let c : I → J → qbar := fun i j => (D i : qbar) * b i j
  set A := Real.exp (2 * (d * H))
  set N := Fintype.card J
  set B : ℝ := 4 * N * A + 1
  have hA1 : 1 ≤ A := Real.one_le_exp (by positivity)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hJ
  have hB1 : 1 < B := by
    have : 0 < 4 * (N : ℝ) * A := by positivity
    simp only [B]
    linarith
  -- The house of the entries.
  have hhouse : ∀ i j (σ : GQ), ‖σ (c i j)‖ ≤ A := by
    intro i j σ
    have h1 := Arith.norm_map_le ((qbar.val : qbar →+* ℂ).comp σ.toRingHom) (b i j)
    have h2 : ((minpoly ℚ (b i j)).natDegree : ℝ) * Arith.height (b i j) ≤ d * H :=
      mul_le_mul
        (Nat.cast_le.mpr ((Arith.minpoly_degree_le_jointDegree (Set.finite_range _) j).trans
          (hdegb i))) ((Arith.height_le_affineHeight (Set.finite_range _) j).trans (hhb i))
        (Arith.height_nonneg _) (Nat.cast_nonneg _)
    have h3 : ‖σ (c i j)‖ = (D i : ℝ) * ‖(qbar.val : qbar →+* ℂ) (σ (b i j))‖ := by
      change ‖(qbar.val : qbar →+* ℂ) (σ (c i j))‖ = _
      simp only [c, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    have hA : A = Real.exp (d * H) * Real.exp (d * H) := by
      change Real.exp (2 * (d * H)) = _
      rw [two_mul, Real.exp_add]
    rw [h3, hA]
    exact mul_le_mul (hDexp i) (h1.trans (Real.exp_le_exp.mpr h2)) (norm_nonneg _)
      (Real.exp_pos _).le
  have hgal : ∀ i, ∃ g : Fin d → GQ, ∀ σ : GQ, ∃ l, ∀ j, σ (c i j) = g l (c i j) := by
    intro i
    obtain ⟨g, hg⟩ := exists_galois_list_of_jointDegree_le (b i) (Set.finite_range _) (hdegb i)
    refine ⟨g, fun σ => ?_⟩
    obtain ⟨l, hl⟩ := hg σ
    exact ⟨l, fun j => by simp only [c, map_mul, map_natCast, hl j]⟩
  -- The counting condition.
  have hc : (4 * (N * (A * B)) + 1) ^ (2 * (Fintype.card I * d)) < B ^ N := by
    set X : ℝ := 4 * (N * (A * B)) + 1
    have hX1 : 1 ≤ X := by
      have : 0 ≤ 4 * ((N : ℝ) * (A * B)) := by positivity
      linarith
    have hXB : X < B ^ 2 := by
      have : B ^ 2 = 4 * (N * (A * B)) + B := by simp only [B]; ring
      rw [this]
      linarith
    have hexp : 2 * (2 * (Fintype.card I * d)) ≤ N := by
      calc 2 * (2 * (Fintype.card I * d)) = 4 * d * Fintype.card I := by ring
        _ ≤ N := hcard
    have hsq : (X ^ (2 * (Fintype.card I * d))) ^ 2 < (B ^ N) ^ 2 := by
      calc (X ^ (2 * (Fintype.card I * d))) ^ 2 = X ^ (2 * (2 * (Fintype.card I * d))) := by
            rw [← pow_mul, mul_comm]
        _ ≤ X ^ N := pow_le_pow_right₀ hX1 hexp
        _ < (B ^ 2) ^ N := pow_lt_pow_left₀ hXB (by positivity) (by omega)
        _ = (B ^ N) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq
  obtain ⟨x, hx0, hxB, hxv⟩ := Shared.conjugate_siegel c (fun i j => hDint i j) hgal
    (by positivity) (by positivity) hhouse hc
  refine ⟨x, hx0, fun i => ?_, fun j => ?_⟩
  · have h := congrArg (qbar.val : qbar →+* ℂ) (hxv i)
    simp only [map_sum, map_mul, map_intCast, map_natCast, map_zero, c, hb] at h
    have h' : (D i : ℂ) * ∑ j, a i j * x j = 0 := by
      rw [Finset.mul_sum]
      simpa only [mul_assoc] using h
    exact (mul_eq_zero.mp h').resolve_left (by exact_mod_cast (hD i).ne')
  · have hlogB : Real.log B ≤ 4 * (Real.log N + d * H + 1) := by
      have h5 : B ≤ 5 * N * A := by
        simp only [B]
        nlinarith
      have hNA : 0 < 5 * (N : ℝ) * A := by positivity
      calc Real.log B ≤ Real.log (5 * N * A) := Real.log_le_log (by linarith) h5
        _ = Real.log 5 + Real.log N + 2 * (d * H) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
            (by positivity), Real.log_exp]
        _ ≤ 4 * (Real.log N + d * H + 1) := by
          have h5' : Real.log 5 ≤ 4 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
            linarith
          have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
          linarith
    refine le_trans ?_ hlogB
    by_cases hxj : x j = 0
    · rw [hxj, Int.cast_zero, abs_zero, Real.log_zero]
      exact Real.log_nonneg hB1.le
    · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast hxj)) (hxB j)

end SectionConjecture.Masser
