import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Path

/-!
# One turn along the four sides of the Fermat square

This parametrizes the very same four paths, including the reparametrizations
introduced by left-associated concatenation. The angle is measured from
the positive second axis toward the positive first axis.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open scoped unitInterval

/-- On the affine Fermat curve R will be the signed lift at h = 0,
with c the rotation through 2π/d. The curve is read using its coordinates
x and y. The conclusion does not require a choice of argument on it. -/
theorem square_angle {X : Type} [TopologicalSpace X]
    {a b e f : X} (p : Path a b) (q : Path e b) (r : Path e f) (s : Path a f)
    (x y : X → ℂ) (d : ℕ) [NeZero d] (c : ℂ) (R : ℝ → ℂ)
    (hR : ∀ u : ℝ, R u = (if u < 0 then c else 1) * (↑((u ^ 2) ^ (1 / (d : ℝ))) : ℂ))
    (hp : ∀ t : I, x (p t) = ↑(t : ℝ) ∧
      y (p t) = ↑((1 - (t : ℝ) ^ d) ^ ((d : ℝ)⁻¹)))
    (hq : ∀ t, x (q t) = x (p t) ∧ y (q t) = c * y (p t))
    (hr : ∀ t, x (r t) = c * x (p t) ∧ y (r t) = c * y (p t))
    (hs : ∀ t, x (s t) = c * x (p t) ∧ y (s t) = y (p t)) :
    ∃ α : C(I, ℝ), α 0 = 0 ∧ α 1 = 1 ∧ ∀ t : I,
      let w := (((p.trans q.symm).trans r).trans s.symm) t
      x w = R (Real.sin (2 * Real.pi * α t)) ∧
      y w = R (Real.cos (2 * Real.pi * α t)) := by
  set Rel : X → ℝ → Prop := fun w θ => x w = R (Real.sin θ) ∧ y w = R (Real.cos θ)
  have hRneg : ∀ u : ℝ, 0 ≤ u → R (-u) = c * R u := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · have hd : ((d : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d))
      simp [hR, Real.zero_rpow hd]
    · rw [hR, hR, neg_sq]
      simp [hu, not_lt.mpr hu.le]
  have hRpos : ∀ u : ℝ, 0 ≤ u → R u = (↑((u ^ 2) ^ (1 / (d : ℝ))) : ℂ) := by
    intro u hu
    rw [hR]
    simp [not_lt.mpr hu]
  let bf : I → ℝ := fun t => Real.arcsin (Real.sqrt ((t : ℝ) ^ d))
  have hbc : Continuous bf :=
    Real.continuous_arcsin.comp (Real.continuous_sqrt.comp (continuous_subtype_val.pow d))
  have hb0 : bf 0 = 0 := by
    simp [bf, zero_pow (NeZero.ne d)]
  have hb1 : bf 1 = Real.pi / 2 := by
    simp [bf]
  have hside : ∀ t : I, Rel (p t) (bf t) := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have hv0 : 0 ≤ (t : ℝ) ^ d := pow_nonneg ht0 d
    have hv1 : (t : ℝ) ^ d ≤ 1 := pow_le_one₀ ht0 t.2.2
    have hs1 : Real.sqrt ((t : ℝ) ^ d) ≤ 1 := Real.sqrt_le_one.mpr hv1
    have hsin : Real.sin (bf t) = Real.sqrt ((t : ℝ) ^ d) :=
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t : ℝ) ^ d)]) hs1
    have hcos : Real.cos (bf t) = Real.sqrt (1 - (t : ℝ) ^ d) := by
      simp only [bf]
      rw [Real.cos_arcsin, Real.sq_sqrt hv0]
    refine ⟨?_, ?_⟩
    · rw [(hp t).1, hsin, hRpos _ (Real.sqrt_nonneg _), Real.sq_sqrt hv0, one_div,
        Real.pow_rpow_inv_natCast ht0 (NeZero.ne d)]
    · rw [(hp t).2, hcos, hRpos _ (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith), one_div]
  have hcosnn : ∀ t : I, 0 ≤ Real.cos (bf t) := fun t =>
    Real.cos_arcsin_nonneg _
  have hsinnn : ∀ t : I, 0 ≤ Real.sin (bf t) := by
    intro t
    have hv1 : (t : ℝ) ^ d ≤ 1 := pow_le_one₀ t.2.1 t.2.2
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((t : ℝ) ^ d)])
      (Real.sqrt_le_one.mpr hv1)]
    exact Real.sqrt_nonneg _
  let B1 : Path (0 : ℝ) (Real.pi / 2) :=
    { toFun := bf
      continuous_toFun := hbc
      source' := hb0
      target' := hb1 }
  let B2 : Path (Real.pi / 2) Real.pi :=
    { toFun := fun t => Real.pi - bf (σ t)
      continuous_toFun := continuous_const.sub (hbc.comp unitInterval.continuous_symm)
      source' := by simp only [unitInterval.symm_zero, hb1]; ring
      target' := by simp only [unitInterval.symm_one, hb0]; ring }
  let B3 : Path Real.pi (Real.pi + Real.pi / 2) :=
    { toFun := fun t => bf t + Real.pi
      continuous_toFun := hbc.add continuous_const
      source' := by simp only [hb0]; ring
      target' := by simp only [hb1]; ring }
  let B4 : Path (Real.pi + Real.pi / 2) (2 * Real.pi) :=
    { toFun := fun t => 2 * Real.pi - bf (σ t)
      continuous_toFun := continuous_const.sub (hbc.comp unitInterval.continuous_symm)
      source' := by simp only [unitInterval.symm_zero, hb1]; ring
      target' := by simp only [unitInterval.symm_one, hb0]; ring }
  have htrans : ∀ {a₁ a₂ a₃ : X} {θ₁ θ₂ θ₃ : ℝ} (P : Path a₁ a₂) (P' : Path a₂ a₃)
      (Q : Path θ₁ θ₂) (Q' : Path θ₂ θ₃), (∀ t, Rel (P t) (Q t)) →
      (∀ t, Rel (P' t) (Q' t)) → ∀ t, Rel ((P.trans P') t) ((Q.trans Q') t) := by
    intro a₁ a₂ a₃ θ₁ θ₂ θ₃ P P' Q Q' h h' t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact h _
    · exact h' _
  have h1 : ∀ t, Rel (p t) (B1 t) := hside
  have h2 : ∀ t, Rel (q.symm t) (B2 t) := by
    intro t
    show Rel (q (σ t)) (Real.pi - bf (σ t))
    obtain ⟨hx, hy⟩ := hside (σ t)
    refine ⟨?_, ?_⟩
    · rw [(hq _).1, hx, Real.sin_pi_sub]
    · rw [(hq _).2, hy, Real.cos_pi_sub, hRneg _ (hcosnn _)]
  have h3 : ∀ t, Rel (r t) (B3 t) := by
    intro t
    show Rel (r t) (bf t + Real.pi)
    obtain ⟨hx, hy⟩ := hside t
    refine ⟨?_, ?_⟩
    · rw [(hr _).1, hx, Real.sin_add_pi, hRneg _ (hsinnn _)]
    · rw [(hr _).2, hy, Real.cos_add_pi, hRneg _ (hcosnn _)]
  have h4 : ∀ t, Rel (s.symm t) (B4 t) := by
    intro t
    show Rel (s (σ t)) (2 * Real.pi - bf (σ t))
    obtain ⟨hx, hy⟩ := hside (σ t)
    refine ⟨?_, ?_⟩
    · rw [(hs _).1, hx, Real.sin_two_pi_sub, hRneg _ (hsinnn _)]
    · rw [(hs _).2, hy, Real.cos_two_pi_sub]
  have hall := htrans _ _ _ _ (htrans _ _ _ _ (htrans _ _ _ _ h1 h2) h3) h4
  set Θ := ((B1.trans B2).trans B3).trans B4
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨⟨fun t => Θ t / (2 * Real.pi), Θ.continuous.div_const _⟩, ?_, ?_, ?_⟩
  · show Θ 0 / (2 * Real.pi) = 0
    rw [Θ.source, zero_div]
  · show Θ 1 / (2 * Real.pi) = 1
    rw [Θ.target, div_self hpi]
  · intro t
    show Rel _ (2 * Real.pi * (Θ t / (2 * Real.pi)))
    rw [mul_div_cancel₀ _ hpi]
    exact hall t

end SectionConjecture.LogBound.PlaneAnchor.Fermat
