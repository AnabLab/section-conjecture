import SectionConjecture.LogBound.MarkedCharts.RootLaw
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Stock

/-!
# The height principle with offsets uniform in the centre

openai/math's `PuiseuxBounds.voiceHeight` bounds the coefficients of a
marked series by `exp (B_v + slope · weight)`, with the slope uniform but
the offset `B` chosen after the centre and the marking. Its proof gives
more: the offset is `M · (start U b + chord + slope / e)`, where `M` and the
finite set `U` depend only on the level, the root order and the element of
the torsor algebra, and the centre `b` enters only through heights.
We record this form, which is what the restriction to a family of lines
needs (all directions at once, `trmark.tex` l.222–256, Appendix C).
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Arith VolumeComparison

variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.Smooth ℚ A]
  {C : PuncturedLineData A}

/-- **Uniform height principle.** The slope constants `N, T` depend only on
the movement, the vertex and the bottom level; the offset constants `M, U`
depend in addition only on the level, the root order and the element `y`,
not on the centre `b`, the marking `χ`, the place or the slope `a`. -/
theorem voiceHeight_uniform (m : Option (Sheet A)) (c : A) {p : ℕ} (hp : p.Prime)
    {G₀ : Type} [Group G₀] [Finite G₀] (L : Torsor C.B G₀) :
    ∃ (N : ℕ) (T : Finset A), ∀ {G : Type} [Group G] [Finite G] (F : Torsor C.B G),
      Reduces p F L → ∀ (e : ℕ+), Pitch C c G e → ∀ y : F,
      ∃ (M : ℕ) (U : Finset A), ∀ (b : A →+* qbar), Clear C c b →
        ∀ {χ}, IsVoice m C c b F e χ → ∀ (v : Emb qbar) (a : ℝ),
          N * rate m C c T b G v ≤ a → ∀ i : Bool → ℤ,
            v.abv ((χ y).coeff i) ≤
              Real.exp (M * (start U b v + chord C c b v + a / e.val) + a * weight e i) := by
  have := rootLaw
  obtain ⟨N, T, _, all⟩ := stock m c L
  refine ⟨N, T, fun F red e he y => ?_⟩
  have r := all hp F red e he
  obtain ⟨M, U, k⟩ := r.rich_coeff (fun _ =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) rate_nn) (by positivity)) y
  refine ⟨M, U, fun b hb χ h v a ha j => ?_⟩
  rw [← Emb.norm_cHom]
  rw [weight_grain, ← mul_div_assoc, ← div_mul_eq_mul_div]
  refine bias_cauchy _ e _ (averaging v) _ (fun u nu => ?_)
  let i : Site C c := ⟨b, hb, v, u, nu.le⟩
  have small : N * rate m C c T b _ v / e.val ≤ a / e.val :=
    div_le_div_of_nonneg_right ha (by positivity)
  exact k i (h.strand v.cHom u) small _

end

end SectionConjecture.LogBound.MarkedCharts
