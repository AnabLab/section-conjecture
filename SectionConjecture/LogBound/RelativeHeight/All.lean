import SectionConjecture.LogBound.JetHeight.Integral
import SectionConjecture.LogBound.RelativeHeight.Division

/-!
# Combined height estimate for the integral equation list

For Lemma 12.2 (`lem:equations`) the exponent is chosen before
the locus equations, the multiple and the cutoffs. The bound here
is in terms of the undivided tuple. Its height relative to the
base of the selected sheet is a separate specialization estimate.
-/

open SAV OAI.NumberTheory.Transcendence.Arith

namespace SectionConjecture.LogBound.RelativeHeight

open AV Vertical Division Complexity JetHeight

noncomputable section

variable {k σ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Finite σ] {G : AbVar k} {O : OriginChart G}
  {n : ℕ} {V : Family G n} {s : V.Normalized O} {u : σ → O.R}
  {T : Tower s u}

/-- One exponent for the entire centre, the entries, and all minors,
on every allowed division. -/
theorem bounds (ρ : Type) [Finite ρ] (a : Rate T.forms) :
    ∃ e : ℕ, ∀ {h : ℕ} {E : Equations.Relations.System k (Slots σ ρ n) h}
      {H : Clearing.Forms E.poly} (P : IntegralRows (E := E) a H) (R : ℕ),
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra k L]
          (r i : ℕ) (x y : Tuple O ρ n L), T.Allowed r x.q → Maps s (2 ^ r) x y →
          1 + affineHeight (x.entries u) +
            affineHeight (joint (matrix i (algebraMap k L) (x.entries u) (P.rows r R))) ≤
          C * ((2 : ℝ) ^ r) ^ e * (1 + affineHeight (y.entries u)) := by
  obtain ⟨e, he⟩ := division ρ T
  refine ⟨a.exponent + e, ?_⟩
  intro h E H P R
  obtain ⟨C, hc, hC⟩ := P.jet_height R
  refine ⟨1 + C, le_add_of_nonneg_right hc, ?_⟩
  intro L _ _ _ _ r i x y ha hm
  have hq := he r x y ha hm
  have hz := hC r i (x.entries u)
  let D := (2 : ℝ) ^ r
  have hd : 1 ≤ D ^ a.exponent :=
    one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hx := le_mul_of_one_le_left (add_nonneg zero_le_one
    (affineHeight_nonneg (x.entries u))) hd
  refine (add_le_add hx hz).trans ?_
  rw [pow_add]
  have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ (1 + C) * D ^ a.exponent by positivity)
  unfold D at *
  linarith only [h]

end
end SectionConjecture.LogBound.RelativeHeight
