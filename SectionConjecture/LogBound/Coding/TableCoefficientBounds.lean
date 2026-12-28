import SectionConjecture.LogBound.PhysicalRatios.Witness
import SectionConjecture.LogBound.TorusExpansion.ArcConvergence

/-!
# Coefficient bounds at the complex embedding of a realized table

Retain the two archimedean premises of SmallColumns.realize. For
the second one any descended equation suffices, since descent is
unique. The extra cost of division is independent of the table.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns

open Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials MovingGates.Radial Arith PeriodBounds
open OAI.NumberTheory.RankCircuits.EC

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}

omit [NumberField F] in
/-- Fix a single bound for the inverse at every place. -/
theorem inverse_height (τ : F →+* qbar) (hθ : θ ≠ 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ o : Emb qbar, o.abv (τ θ)⁻¹ ≤ exp H := by
  have hn := (map_ne_zero_iff τ τ.injective).mpr hθ
  obtain ⟨U, hU⟩ := (Emb.light_log (τ θ)⁻¹).bounded
  refine ⟨max U 0, le_max_right .., fun o => ?_⟩
  apply (log_le_iff_le_exp (o.abv.pos (inv_ne_zero hn))).mp
  exact (le_abs_self _).trans ((hU o).trans (le_max_left ..))

/-- Cost of dividing by the prescribed power of the linear time factor. -/
def divisionCost (R : ℕ) (H : ℝ) : ℝ := ((2 * R - 1 : ℕ) : ℝ) * (H + log 2)

private theorem arch_coefficients (τ : F →+* qbar) (e : F →ₐ[ℚ] ℂ)
    {C L : ℝ} {f : PowerSeries F} (hf : Arch C L (PowerSeries.map τ f)) :
    w∞.CoeffBound (fun _ : Unit => exp (-L)) (PowerSeries.map e.toRingHom f) (exp C) := by
  apply TorusExpansion.coeffBound_of_exp
  intro i
  rw [PowerSeries.coeff_map]
  exact Arch.conjugate τ hf e i

set_option maxHeartbeats 400000 in
/-- Coefficient estimates for the input arc and the quotient at the same radius. -/
theorem Table.playback_coefficients
    (U : Table ι q b T W d hR sel v anchor a B m c k E x)
    (τ : F →+* qbar) (e : F →ₐ[ℚ] ℂ)
    {A L C H : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hθ : θ ≠ 0)
    (hH : 0 ≤ H) (hinv : ∀ o : Emb qbar, o.abv (τ θ)⁻¹ ≤ exp H)
    (hC : (a : ℝ) ^ R + R * (1 + A) ≤ C)
    (hx : ∀ i, Arch A L (PowerSeries.map τ (x i)))
    (he : ∀ l, ∃ P : MvPolynomial V.α F, MvPolynomial.map ι P = E l ∧
      Arch C (L + 1) (PowerSeries.map τ (MvPolynomial.eval₂ PowerSeries.C x P))) :
    let r := exp (-(L + 1 + divisionCost R H))
    let M := exp (C + divisionCost R H)
    (∀ l, w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (arc (R := R) a x l)) M) ∧
    (∀ l, w∞.CoeffBound (fun _ : Unit => r)
      (PowerSeries.map e.toRingHom (U.quotient l)) M) := by
  let _ := V.fin
  intro r M
  have hD : 0 ≤ divisionCost R H :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hH (log_nonneg (by norm_num)))
  constructor
  · intro l
    apply arch_coefficients τ e
    intro o ho i
    refine (arc_arch τ a hA hL hx l o ho i).trans (exp_le_exp.mpr ?_)
    exact add_le_add (hC.trans (le_add_of_nonneg_right hD))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (Nat.cast_nonneg _))
  · intro l
    obtain ⟨P, hp, hP⟩ := he l
    have eq : P = U.equation l := MvPolynomial.map_injective ι ι.injective
      (hp.trans (U.descends l).symm)
    rw [eq, U.divides, map_mul, map_pow, map_sub, PowerSeries.map_X, PowerSeries.map_C] at hP
    exact arch_coefficients τ e (Arch.div_pow
      ((map_ne_zero_iff τ τ.injective).mpr hθ) hH hinv hP (by positivity))

end SectionConjecture.LogBound.Coding.SmallColumns
