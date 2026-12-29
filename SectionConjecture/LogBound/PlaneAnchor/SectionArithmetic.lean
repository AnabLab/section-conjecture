import SectionConjecture.LogBound.PlaneAnchor.Joins

/-!
# Arithmetic equivariance of the central inclusion

C2.17 of the curve construction (#2721), section-ray comparison. The
transport on the full Hom quotient and the invariant Legendre line
induce the arithmetic transport law on the central inclusion.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.SectionFrame

open Matrix
open scoped Kronecker
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups

variable {S J : Hall} {n y c : Type} [DecidableEq n] [Fintype n]
  [DecidableEq y] [Fintype y] [DecidableEq c] [Fintype c]

/-- Evaluation on the given invariant column in the rank-two source. -/
def onLine (l : Fin 2 → ℚ) : Matrix c (c × Fin 2) ℚ :=
  Matrix.of fun i j => if i = j.1 then l j.2 else 0

local notation "rat₂" => algebraMap ℚ ℚ_[2]
local notation "id₂" => (1 : Matrix (Fin 2) (Fin 2) ℚ_[2])

private theorem mul_onLine_apply {u : Type} (A : Matrix u c ℚ_[2]) (l : Fin 2 → ℚ)
    (i : u) (j : c) (k : Fin 2) :
    (A * (onLine (c := c) l).map rat₂) i (j, k) = A i j * rat₂ (l k) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [onLine]
  · intro j' _ hj'
    simp [onLine, hj']
  · simp

private theorem onLine_mul_kronecker (A : Matrix c c ℚ_[2])
    (B : Matrix (Fin 2) (Fin 2) ℚ_[2]) (l l' : Fin 2 → ℚ)
    (h : Bᵀ *ᵥ (rat₂ ∘ l') = rat₂ ∘ l) :
    ((onLine (c := c) l').map rat₂ * (A ⊗ₖ B) : Matrix c (c × Fin 2) ℚ_[2]) =
      A * (onLine (c := c) l).map rat₂ := by
  apply Matrix.ext
  rintro i ⟨j, k⟩
  rw [mul_onLine_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [Matrix.map_apply, onLine, Matrix.of_apply, Matrix.kronecker_apply]
    calc
      (∑ b, rat₂ (l' b) * (A i j * B b k)) = A i j * (Bᵀ *ᵥ (rat₂ ∘ l')) k := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.transpose_apply, Function.comp_apply]
        ac_rfl
      _ = _ := by rw [h]; rfl
  · intro i' _ hi'
    simp [onLine, Ne.symm hi']
  · simp

omit [DecidableEq n] [Fintype n] [DecidableEq c] [Fintype c] in
private theorem map_kronecker_one (A : Matrix n c ℚ) :
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)).map rat₂ = A.map rat₂ ⊗ₖ id₂ := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  by_cases hab : a = b <;> simp [Matrix.map_apply, hab]

/-- In C2 the central marking comes from the contracted incidence cone via the full
cone and the singular fibre. Its graph coordinate retains F_J(j_Q) − F_J(j_P).
For Q → P the positive generator is −δ(1) with incidence Q − P. Use one rational
inclusion in these markings at all points. The conclusion is arithmetic. -/
theorem inclusion_ar [Tangent.Current] {E : Tangent.Edge S.A J.A}
    (F : SectionFrame E n c y) (C₀ : Panel 2 S c) (Y : Panel 2 S y)
    (D : ArithmeticSystem 2 J n) (L : ArithmeticSystem 2 J (Fin 2))
    (hc : F.CollapseLaw C₀ D) (hl : F.LineLaw L) (hq : F.QuotientLaw Y D L)
    (hne : ∀ s, F.line s ≠ 0) (inc : Matrix y c ℚ)
    (factor : ∀ s, F.projection s *
      (F.collapse s ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) =
        inc * onLine (F.line s)) :
    ∀ s t r, (Y.tr s t r).val * inc.map (algebraMap ℚ ℚ_[2]) =
      inc.map (algebraMap ℚ ℚ_[2]) * (C₀.tr s t r).val := by
  intro s t r
  let ray := (F.ray s).up (F.ray t) r
  let TD := (D.tr _ _ ray).val
  let TL := L.tr _ _ ray
  let TC := (C₀.tr s t r).val
  let TY := (Y.tr s t r).val
  let B := (TL⁻¹).valᵀ
  let I := inc.map rat₂
  let collapse (z : S.Mark) := (F.collapse z).map rat₂
  let projection (z : S.Mark) := (F.projection z).map rat₂
  let line (z : S.Mark) : Matrix c (c × Fin 2) ℚ_[2] := (onLine (F.line z)).map rat₂
  have hcollapse : TD * collapse s = collapse t * TC := hc s t r
  have hline : TL.val *ᵥ (rat₂ ∘ F.line s) = rat₂ ∘ F.line t := hl s t r
  have hquot : TY * projection s = projection t * (TD ⊗ₖ B) := by
    simpa only [ArithmeticSystem.tensor_tr, ArithmeticSystem.dual_tr, glTens_val, glDual_val]
      using hq s t r
  have hfactor (z : S.Mark) : projection z * (collapse z ⊗ₖ id₂) = I * line z := by
    have step := congrArg (fun A : Matrix y (c × Fin 2) ℚ => A.map rat₂) (factor z)
    rw [Matrix.map_mul, map_kronecker_one] at step
    exact step.trans (Matrix.map_mul (L := inc) (M := onLine (c := c) (F.line z)) (f := rat₂))
  have hdual : Bᵀ *ᵥ (rat₂ ∘ F.line t) = rat₂ ∘ F.line s := by
    change ((TL⁻¹).valᵀ)ᵀ *ᵥ (rat₂ ∘ F.line t) = _
    rw [Matrix.transpose_transpose, ← hline, Matrix.mulVec_mulVec, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have htransport : line t * (TC ⊗ₖ B) = TC * line s :=
    onLine_mul_kronecker TC B (F.line s) (F.line t) hdual
  have htensor : (TD ⊗ₖ B) * (collapse s ⊗ₖ id₂) = (collapse t ⊗ₖ id₂) * (TC ⊗ₖ B) := calc
    _ = (TD * collapse s) ⊗ₖ B := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = (collapse t * TC) ⊗ₖ (id₂ * B) := by rw [hcollapse, Matrix.one_mul]
    _ = _ := Matrix.mul_kronecker_mul _ _ _ _
  have hcomp : (TY * I) * line s = (I * TC) * line s := calc
    _ = TY * (I * line s) := Matrix.mul_assoc _ _ _
    _ = TY * (projection s * (collapse s ⊗ₖ id₂)) := by rw [hfactor s]
    _ = (TY * projection s) * (collapse s ⊗ₖ id₂) := (Matrix.mul_assoc _ _ _).symm
    _ = projection t * ((collapse t ⊗ₖ id₂) * (TC ⊗ₖ B)) := by
      rw [hquot, Matrix.mul_assoc, htensor]
    _ = (I * line t) * (TC ⊗ₖ B) := by rw [← Matrix.mul_assoc, hfactor t]
    _ = I * (TC * line s) := by rw [Matrix.mul_assoc, htransport]
    _ = _ := (Matrix.mul_assoc _ _ _).symm
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (hne s)
  have hk₂ : rat₂ (F.line s k) ≠ 0 := fun h =>
    hk ((algebraMap ℚ ℚ_[2]).injective (h.trans (map_zero rat₂).symm))
  change TY * I = I * TC
  apply Matrix.ext
  intro i j
  apply mul_right_cancel₀ hk₂
  have he := congrArg (fun A : Matrix y (c × Fin 2) ℚ_[2] => A i (j, k)) hcomp
  simpa only [line, mul_onLine_apply] using he

end SectionConjecture.LogBound.PlaneAnchor.SectionFrame
