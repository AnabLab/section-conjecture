import SectionConjecture.LogBound.PriceChange.FibrePool
import SectionConjecture.LogBound.SeedEstimates.BranchDepths
import SectionConjecture.LogBound.MarkedCharts.SeedFrames

/-!
# The scalar bill at a common cusp order

Trchoice 89–104 and 348–425. Retain the ink already used to price
the receiver pairs. The local height of the pooled ink is uniform
over the tower. Its global charge uses the logarithm of the common
order, which bounds the logarithm of each factor as well.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open TorusCharts SAV AV Vertical MarkedCharts MovingGates Transport Adapter SeedEstimates
open Real (log)
open scoped Classical

namespace TraceCharts.OverSpread

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  (X : OverSpread S W C) {d : ℕ} (u : Fin (d + 1) → J)

/-- Pay both the scalar field table and the global height of the original
pool. The natural number for the field test is fixed by the reserved
cusp depth and the format. Neither bound uses the number of paths. -/
theorem ordered_pool [CharZero k] [Fintype (Sol C.P.zeroPoint (C.P.Cover B.ring))]
    (hc : S.c ∈ S.C.holes) (F : Finset S.A) {κ : ℝ} (hκ : 1 ≤ κ)
    (a D C₀ : ℝ) (jets depth : ℕ) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ (R : ℕ) (D₀ : ℝ), 0 ≤ D₀ ∧
    ∀ (χ : k →+* qbar) {A : Type} [Group A] [Fintype A]
      (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀)
      (e : ℕ+) (he : Nat.card A ∣ e.val)
      (w : Sol C.P.zeroPoint (C.P.Cover B.ring) → Ink W.Var),
      (∀ x, Emb.Budget (w x).s.val
        (κ * routeCost r F ((X.levelAt χ x hc T hT).withOrder e he))) →
      (∀ x (τ : qbar →+* ℂ), (w x).s (Emb.ofCompleted none τ) ≤ D) →
      ∀ j ≤ jets, ∀ m ≤ depth,
        let p := (Ink.fibre w).cuspPool e j
        branchBound C₀ p.tax m ≤ branchBound C₀ (10 * (jets + 1)) depth ∧
        (∀ τ : qbar →+* ℂ, p.w.s (Emb.ofCompleted none τ) ≤ D₀) ∧
        ∀ H : ℝ, 1 ≤ H → log (e : ℕ) ≤ a * H → p.Charged m H R := by
  intro r
  let Z := Sol C.P.zeroPoint (C.P.Cover B.ring)
  obtain ⟨b, hb, cost⟩ := X.routeCost_level u hc F
  obtain ⟨N, hN⟩ := exists_nat_ge (κ * (b + 2 * a))
  let R := max (2 * (2 ^ depth * (10 * (jets + 1)))) (Fintype.card Z * N + 1)
  refine ⟨R, max 0 (Fintype.card Z * D + 1), le_max_left _ _, ?_⟩
  intro χ A _ _ T hT e he w paid localBound j hj m hm p
  refine ⟨?_, fun τ => (Ink.fibre_local w (fun x => localBound x τ)).trans
    (le_max_right _ _), ?_⟩
  · change branchBound _ (10 * (j + 1)) _ ≤ _
    unfold branchBound
    gcongr
  intro H hH ha
  have hnonneg := zero_le_one.trans hH
  refine ⟨?_, hH, ?_⟩
  · change 2 * (2 ^ m * (10 * (j + 1))) ≤ R
    refine le_trans ?_ (le_max_left _ _)
    gcongr
  have large : (Fintype.card Z : ℝ) * N + 1 ≤ R := by
    exact_mod_cast (le_max_right _ _ : Fintype.card Z * N + 1 ≤ R)
  refine le_trans (Ink.fibre_mean w (R := N) hH ?_) (mul_le_mul_of_nonneg_right large hnonneg)
  intro x
  have card : log (Nat.card A) ≤ log (e : ℕ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < Nat.card A from Nat.card_pos))
      (by exact_mod_cast Nat.le_of_dvd e.pos he)
  let M := X.levelAt χ x hc T hT
  have shift : routeCost r F (M.withOrder e he) + log (Nat.card A) =
      routeCost r F M + log (e : ℕ) := by
    have std : M.e.val = Nat.card A := rfl
    simp only [routeCost, MarkedChart.withOrder, std]
    ring
  calc
    _ ≤ κ * routeCost r F (M.withOrder e he) := (paid x).cost
    _ ≤ κ * ((b + 2 * a) * H) := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hκ)
      have hcost : routeCost r F M ≤ b + 2 * log (Nat.card A) := cost χ x T hT
      linarith only [hcost, shift, card, ha, le_mul_of_one_le_right hb hH]
    _ ≤ N * H := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hN hnonneg

end TraceCharts.OverSpread
namespace SeedEstimates

open Filter Construction Port GridEstimates

/-- A single threshold for all the charged pools, including those
selected after the retained index. Both the ordinary pitch and the
full cusp pitch have strict convergence at every embedding. -/
theorem scalar_air (w : Regime) {D μ : ℝ} (hD : 0 ≤ D) (hμ : 0 < μ) :
    ∀ᶠ k : ℝ in atTop, ∀ (p : Pool), (∀ τ, p.w.s (arch τ) ≤ D) →
      ∀ β ∈ Set.Icc μ w.βmax, ∀ η ≤ μ, ∀ σ,
        p.w.s (arch σ) ≤ D * k ^ (β - η) ∧
        p.Aired σ (pitch k w.C β) ∧ p.Aired σ (fun _ => w.C * k) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), orderedDepths w,
    (tendsto_rpow_atTop hμ).eventually_gt_atTop D] with k hk order large
  intro p h β hβ η hη σ
  have air : p.Aired σ (pitch k w.C β) :=
    aired_of_lower hk (order β hβ.2) hβ.1 ((h σ).trans_lt large)
  exact ⟨(h σ).trans (le_mul_of_one_le_right hD
    (Real.one_le_rpow hk (sub_nonneg.mpr (hη.trans hβ.1)))), air, fun _ => air false⟩

end SeedEstimates
end SectionConjecture.LogBound
