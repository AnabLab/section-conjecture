import SectionConjecture.LogBound.JointPlan.Centres.ScalarRetraction

/-!
# Polynomial bounds for the row retractions at the slots

Lemma 17.1 (`lem:table`), `blueprint/Proof-RankTable.md`, "How do the bounds pass to the grids?".
`Input.of_star` asks for polynomial bounds on the entries of the step retractions at the grid
position: `Poly (swell k β)` on the active flag and `Poly k` on the dormant flag. The constants
`rowConst` of `retracts_of_chart` and `scalarConst` of `retracts_of_scalarChart` are polynomials
in the frame bound `B` and the bound `eρ` of the parameter retraction:

* `rowConst_le`, `scalarConst_le`: both are at most a constant times `max 1 B ^ 4 * max 1 eρ`,
  with the constant depending only on the index types and the entry bound `C` of the
  presentation;
* `poly_sample_of_le`: such a standard bound gives a polynomial bound at an internal index from
  polynomial bounds on the two sequences there (`OnGrid.activeCost`, `OnGrid.dormantCost`);
* `poly_rowConst`, `poly_scalarConst`: the two cases; `poly_sample_const` for a constant `eρ`
  (the dormant rows, `zeroOutput`, and the top row, `ρ = 1`).
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open Nonstandard Active Active.Stage

section Real

/-- The constant of `rowBound_le`. -/
def rowK (nT nQ : ℕ) (eV eL eG : ℝ) : ℝ :=
  eG * ((nT + (nT + nT ^ 5) * (eV * (nQ + 1) * eL)) * nT ^ 5)

theorem rowBound_le {nT nQ : ℕ} {b eV r eL eG : ℝ} (hb : 1 ≤ b) (hr : 1 ≤ r) (hV : 0 ≤ eV)
    (hL : 0 ≤ eL) (hG : 0 ≤ eG) :
    rowBound nT nQ b eV r eL eG ≤ rowK nT nQ eV eL eG * b ^ 4 * r := by
  unfold rowBound rowK
  have hn : (0 : ℝ) ≤ nT := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ nQ := Nat.cast_nonneg _
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have hn5 : (0 : ℝ) ≤ (nT : ℝ) ^ 5 := pow_nonneg hn 5
  have hZ : (nT : ℝ) * (nT * b) * nT * (nT * (nT * b)) = nT ^ 5 * b ^ 2 := by ring
  rw [hZ]
  have hX : (nT : ℝ) + nT ^ 5 * b ^ 2 ≤ (nT + nT ^ 5) * b ^ 2 := by nlinarith
  have hY : eV * (nQ + r) * eL ≤ eV * (nQ + 1) * eL * r := by
    have h1 : (nQ : ℝ) + r ≤ (nQ + 1) * r := by nlinarith
    calc eV * (nQ + r) * eL ≤ eV * ((nQ + 1) * r) * eL := by gcongr
      _ = eV * (nQ + 1) * eL * r := by ring
  have hY0 : 0 ≤ eV * (nQ + r) * eL := mul_nonneg (mul_nonneg hV (by linarith)) hL
  have hE0 : 0 ≤ eV * (nQ + 1) * eL := mul_nonneg (mul_nonneg hV (by linarith)) hL
  have h1 : ((nT : ℝ) + nT ^ 5 * b ^ 2) * (eV * (nQ + r) * eL) ≤
      ((nT + nT ^ 5) * b ^ 2) * (eV * (nQ + 1) * eL * r) :=
    mul_le_mul hX hY hY0 (by positivity)
  have hn1 : (nT : ℝ) ≤ nT * b ^ 2 * r := by
    have : 1 ≤ b ^ 2 * r := one_le_mul_of_one_le_of_one_le hb2 hr
    nlinarith
  have hW : (nT : ℝ) + (nT + nT ^ 5 * b ^ 2) * (eV * (nQ + r) * eL) ≤
      (nT + (nT + nT ^ 5) * (eV * (nQ + 1) * eL)) * b ^ 2 * r := by
    nlinarith
  calc eG * (((nT : ℝ) + (nT + nT ^ 5 * b ^ 2) * (eV * (nQ + r) * eL)) * (nT ^ 5 * b ^ 2))
      ≤ eG * (((nT + (nT + nT ^ 5) * (eV * (nQ + 1) * eL)) * b ^ 2 * r) * (nT ^ 5 * b ^ 2)) := by
        gcongr
    _ = eG * ((nT + (nT + nT ^ 5) * (eV * (nQ + 1) * eL)) * nT ^ 5) * b ^ 4 * r := by ring

/-- The constant of `scalarBound_le`. -/
def scalarK (nT nQ : ℕ) (eV eL eG : ℝ) : ℝ :=
  eG * ((nT + eV * (nQ + 1) * eL) * nT ^ 5)

theorem scalarBound_le {nT nQ : ℕ} {b eV r eL eG : ℝ} (hb : 1 ≤ b) (hr : 1 ≤ r) (hV : 0 ≤ eV)
    (hL : 0 ≤ eL) (hG : 0 ≤ eG) :
    scalarBound nT nQ b eV r eL eG ≤ scalarK nT nQ eV eL eG * b ^ 4 * r := by
  unfold scalarBound scalarK
  have hn : (0 : ℝ) ≤ nT := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ nQ := Nat.cast_nonneg _
  have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have hb24 : b ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ hb (by norm_num)
  have hZ : (nT : ℝ) * (nT * b) * nT * (nT * (nT * b)) = nT ^ 5 * b ^ 2 := by ring
  rw [hZ]
  have hY : eV * (nQ + r) * eL ≤ eV * (nQ + 1) * eL * r := by
    have h1 : (nQ : ℝ) + r ≤ (nQ + 1) * r := by nlinarith
    calc eV * (nQ + r) * eL ≤ eV * ((nQ + 1) * r) * eL := by gcongr
      _ = eV * (nQ + 1) * eL * r := by ring
  have hE0 : 0 ≤ eV * (nQ + 1) * eL := mul_nonneg (mul_nonneg hV (by linarith)) hL
  have hn1 : (nT : ℝ) ≤ nT * r := by nlinarith
  have hW : (nT : ℝ) + eV * (nQ + r) * eL ≤ (nT + eV * (nQ + 1) * eL) * r := by nlinarith
  have hW0 : 0 ≤ ((nT : ℝ) + eV * (nQ + 1) * eL) * r := by positivity
  calc eG * (((nT : ℝ) + eV * (nQ + r) * eL) * (nT ^ 5 * b ^ 2))
      ≤ eG * (((nT + eV * (nQ + 1) * eL) * r) * (nT ^ 5 * b ^ 4)) := by
        gcongr
    _ = eG * ((nT + eV * (nQ + 1) * eL) * nT ^ 5) * b ^ 4 * r := by ring

variable (S : MarkedWires.Shape) (h d R : ℕ) (L : FI) (D : Type) [Fintype D]

/-- The constant of `rowConst_le`: it depends only on the index types and on `C`. -/
def rowConstK (C : ℝ) : ℝ :=
  rowK (Fintype.card (ListIndex S)) (Fintype.card (Param S h d R))
    (Fintype.card (ListIndex S) * (Fintype.card (L.α ⊕ Param S h d R) * max C 1))
    (Fintype.card (L.α ⊕ Param S h d R) * (Fintype.card (ListIndex S) *
      ((Fintype.card (L.α ⊕ Param S h d R)).factorial *
        max 1 (max C 1) ^ Fintype.card (L.α ⊕ Param S h d R))))
    (Fintype.card D * (Fintype.card (ListIndex S) *
      ((Fintype.card D).factorial * max 1 (presentBound L h d R C) ^ Fintype.card D)))

/-- The constant of `scalarConst_le`: it depends only on the index types and on `C`. -/
def scalarConstK (C : ℝ) : ℝ :=
  scalarK (Fintype.card (ListIndex S)) (Fintype.card (Param S h d R))
    (Fintype.card (ListIndex S) * (Fintype.card (L.α ⊕ Param S h d R) * max C 1))
    (Fintype.card (L.α ⊕ Param S h d R) * (Fintype.card (ListIndex S) *
      ((Fintype.card (L.α ⊕ Param S h d R)).factorial *
        max 1 (max C 1) ^ Fintype.card (L.α ⊕ Param S h d R))))
    (Fintype.card D * (Fintype.card (ListIndex S) * 1))

variable {S h d R L D}

theorem rowConstK_nonneg (C : ℝ) : 0 ≤ rowConstK S h d R L D C := by
  unfold rowConstK rowK
  have : (0 : ℝ) ≤ max C 1 := le_max_of_le_right zero_le_one
  have : (0 : ℝ) ≤ max 1 (presentBound L h d R C) := le_max_of_le_left zero_le_one
  have : (0 : ℝ) ≤ max 1 (max C 1) := le_max_of_le_left zero_le_one
  positivity

theorem scalarConstK_nonneg (C : ℝ) : 0 ≤ scalarConstK S h d R L D C := by
  unfold scalarConstK scalarK
  have : (0 : ℝ) ≤ max C 1 := le_max_of_le_right zero_le_one
  have : (0 : ℝ) ≤ max 1 (max C 1) := le_max_of_le_left zero_le_one
  positivity

/-- The bound of the presented rows, polynomially in `B` and `eρ`. The chart entry bound is
`presentBound L h d R C`, as in `retracts_last_active` and the other presented rows. -/
theorem rowConst_le {B C eρ : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ eρ) :
    rowConst S h d R L D B C (presentBound L h d R C) eρ ≤
      rowConstK S h d R L D C * max 1 B ^ 4 * max 1 eρ := by
  have h₁ : (0 : ℝ) ≤ max C 1 := le_max_of_le_right zero_le_one
  have h₂ : (0 : ℝ) ≤ max 1 (presentBound L h d R C) := le_max_of_le_left zero_le_one
  have h₃ : (0 : ℝ) ≤ max 1 (max C 1) := le_max_of_le_left zero_le_one
  unfold rowConst rowConstK
  refine (rowBound_mono hB (le_max_right 1 B) (by positivity) le_rfl hρ (le_max_right 1 eρ)
    (by positivity) le_rfl (by positivity) le_rfl).trans ?_
  exact rowBound_le (le_max_left _ _) (le_max_left _ _) (by positivity) (by positivity)
    (by positivity)

/-- The bound of the scalar rows, polynomially in `B` and `eρ`. -/
theorem scalarConst_le {B C eρ : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ eρ) :
    scalarConst S h d R L D B C eρ ≤ scalarConstK S h d R L D C * max 1 B ^ 4 * max 1 eρ := by
  have h₁ : (0 : ℝ) ≤ max C 1 := le_max_of_le_right zero_le_one
  have h₃ : (0 : ℝ) ≤ max 1 (max C 1) := le_max_of_le_left zero_le_one
  unfold scalarConst scalarConstK
  refine (scalarBound_mono hB (le_max_right 1 B) (by positivity) le_rfl hρ (le_max_right 1 eρ)
    (by positivity) le_rfl (by positivity) le_rfl).trans ?_
  exact scalarBound_le (le_max_left _ _) (le_max_left _ _) (by positivity) (by positivity)
    (by positivity)

end Real

/-- A standard bound by a constant times `max 1 g ^ 4 * max 1 g'` gives a polynomial bound at an
internal index from polynomial bounds on the two sequences there. The exponent is a literal so
that it transfers as a standard constant. -/
theorem poly_sample_of_le {f g g' : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, f n ≤ K * max 1 (g n) ^ 4 * max 1 (g' n)) :
    ∀ᵂ M, ∀ (i : ★ ℕ) (u : ★ ℝ), Huge u → Poly u (sample g i) → Poly u (sample g' i) →
      Poly u (sample f i) := by
  eventually M =>
  intro i u hu hg hg'
  have hle : sample f i ≤ ☆K * max 1 (sample g i) ^ 4 * max 1 (sample g' i) := by
    unfold sample
    transfer
    exact h _
  have hK0 : (0 : ★ ℝ) ≤ ☆K := by
    transfer
    exact hK
  have h1 : Poly u (max 1 (sample g i)) := (Poly.one hu).max hg
  have h2 : Poly u (max 1 (sample g' i)) := (Poly.one hu).max hg'
  have h10 : (0 : ★ ℝ) ≤ max 1 (sample g i) := le_max_of_le_left zero_le_one
  refine Poly.of_le ?_ hle
  refine Poly.mul ?_ h2 (mul_nonneg hK0 (pow_nonneg h10 4)) hu
  exact ((‡(limited_fixed K)).poly hu).mul (h1.pow h10 4 hu) hK0 hu

/-- A constant sequence is polynomially bounded at every internal index. -/
theorem poly_sample_const (c : ℝ) :
    ∀ᵂ M, ∀ (i : ★ ℕ) (u : ★ ℝ), Huge u → Poly u (sample (fun _ => c) i) := by
  eventually M =>
  intro i u hu
  have he : sample (fun _ => c) i = ☆c := by
    unfold sample
    transfer
    rfl
  rw [he]
  exact (‡(limited_fixed c)).poly hu

variable {S : MarkedWires.Shape} {h d R : ℕ} {L : FI} {D : Type} [Fintype D]

/-- The bound of a presented row at an internal index, from polynomial bounds on the frame bound
and on the parameter retraction there. -/
theorem poly_rowConst {B eρ : ℕ → ℝ} (C : ℝ) (hB : ∀ n, 0 ≤ B n) (hρ : ∀ n, 0 ≤ eρ n) :
    ∀ᵂ M, ∀ (i : ★ ℕ) (u : ★ ℝ), Huge u → Poly u (sample B i) → Poly u (sample eρ i) →
      Poly u (sample (fun n => rowConst S h d R L D (B n) C (presentBound L h d R C) (eρ n)) i) :=
  poly_sample_of_le (rowConstK_nonneg C) fun n => rowConst_le (hB n) (hρ n)

/-- The bound of a scalar row at an internal index, from polynomial bounds on the frame bound and
on the parameter retraction there. -/
theorem poly_scalarConst {B eρ : ℕ → ℝ} (C : ℝ) (hB : ∀ n, 0 ≤ B n) (hρ : ∀ n, 0 ≤ eρ n) :
    ∀ᵂ M, ∀ (i : ★ ℕ) (u : ★ ℝ), Huge u → Poly u (sample B i) → Poly u (sample eρ i) →
      Poly u (sample (fun n => scalarConst S h d R L D (B n) C (eρ n)) i) :=
  poly_sample_of_le (scalarConstK_nonneg C) fun n => scalarConst_le (hB n) (hρ n)

end
end SectionConjecture.LogBound.JointPlan.Centres
