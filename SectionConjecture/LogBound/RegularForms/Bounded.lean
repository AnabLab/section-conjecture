import SectionConjecture.LogBound.RegularForms.Descent
import SectionConjecture.LogBound.RegularForms.Entries
import SectionConjecture.LogBound.RegularForms.Growth
import SectionConjecture.LogBound.MovingGates.RadialDifferential

/-!
# Logarithmic entries for the scalar tape

Trperiod 779–815. Fix the base inverse and the normalized section.
The horizontal and vertical primitives descend after the same
parameter scaling. Their derivatives satisfy the estimates required
for the weight one part of the tape at every place.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open SAV AV Vertical Vertical.Family FormalExtension InverseChart MvPowerSeries
open OAI.NumberTheory.Transcendence Arith PeriodBounds Real MovingGates.Radial

theorem bounded {F J : Type} [Field F] [NumberField F] (φ : F →+* qbar)
    {g : MvPowerSeries J F} {B : ℝ} (hi : ∀ j d, IsIntegral ℤ (coeff d (pderiv j g)))
    (hc : ∀ (e : F →ₐ[ℚ] ℂ) (j : J) (d : J →₀ ℕ),
      ‖e (coeff d (pderiv j g))‖ ≤ exp (B * (d.degree + 1))) :
    Ground.Bounded φ 1 g B := by
  rw [Ground.Bounded, ite_eq_right one_ne_zero]
  intro v j d
  by_cases hv : v.base = none
  · rw [Emb.arch, ite_eq_left hv]
    rcases v with ⟨b, e⟩
    change b = none at hv
    subst b
    exact hc ((show qbar →+* ℂ from e).comp φ).toRatAlgHom j d
  · rw [Emb.arch, ite_eq_right hv, exp_zero]
    exact (Emb.isIntegral_iff _).mp ((hi j d).map φ.toIntAlgHom) v hv

variable {k σ ρ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Fintype σ] [Finite ρ] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} {L : Type} [NormedField L] [Algebra k L]
  (A : Law s L) {f : O.R →ₐ[k] b.Series} (P : Primitive s e) (z : ρ → O.R)

include A in
theorem bounded_entries (hu : Algebra.adjoin k (Set.range u) = ⊤) (hf : b.IsInverse f) :
    ∃ (d : ((ρ ⊕ Fin n) × b.J) → Regular O.origin) (D : ArithmeticChart b d),
      ∀ (F : IntermediateField ℚ k) [NumberField F], D.ground.field ≤ F →
      ∀ m : ℕ, 0 < m → D.ground.den ∣ m →
      ∃ (B : ℝ) (g : ρ ⊕ Fin n → MvPowerSeries b.J F), 0 ≤ B ∧ ∀ i,
        MvPowerSeries.map F.val.toRingHom (g i) = scale b.J (m ^ 2 : k) (entries P z i) ∧
        ∀ φ : F →+* qbar, Ground.Bounded φ 1 (g i) B := by
  obtain ⟨d, hd⟩ := regular_entries A P z hf
  obtain ⟨D⟩ := ArithmeticChart.exists_for b d hu
  refine ⟨d, D, fun F _ hF m hm hdm => ?_⟩
  have hz (i) : constantCoeff (scale b.J (m ^ 2 : k) (entries P z i)) = 0 :=
    (scale_constant _ _).trans (entries_zero P z i)
  choose g hg hi using fun i => descend (hz i) (derivative_integral D hf hd hF hm hdm i)
  obtain ⟨B, hB, hb⟩ := derivative_growth D hf hd hm hg
  exact ⟨B, g, hB, fun i => ⟨hg i, fun φ => bounded φ (hi i) (fun e => hb e i)⟩⟩

end SectionConjecture.LogBound.RegularForms
