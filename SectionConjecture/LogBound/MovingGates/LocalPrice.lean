import SectionConjecture.LogBound.MovingGates.Lit

/-!
# The price of a fixed route on a working compact

Trmark 269–304 and trchoice §23.1. At the chosen complex embedding
the reciprocal distances to other holes are regular functions on the
translated cover. The term at a hole itself vanishes. All levels
use the finite list of regular functions supplied by `lit_route`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open CompositeHeights (arcSlope light_arcSlope)
open MarkedCharts
open Real (log)
open scoped Classical

namespace LocalPrice

variable {S : Bottom} {L R T : Type} [CommRing R] [TopologicalSpace T]
  {P : Set T} (x : T → R →+* ℂ) (π : S.A →+* R) (r : Route S L)

theorem fee_arch (τ : qbar →+* ℂ) (b : qbar) :
    fee (Emb.ofCompleted none τ) b = log (max 1 ‖τ b‖) := by
  rw [fee, ← Emb.norm_cHom, Emb.cHom_ofCompleted]

/-- The group order does not contribute to the cost at infinity. -/
theorem group_fee (τ : qbar →+* ℂ) (n : ℕ) :
    fee (Emb.ofCompleted none τ) ((n : qbar)⁻¹) = 0 := by
  rw [fee_arch, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  by_cases h : n = 0
  · simp [h]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [max_eq_left (inv_le_one_of_one_le₀ hn), Real.log_one]

private theorem fee_bound (hP : IsCompact P)
    (hc : ∀ a, ContinuousOn (fun t => x t a) P) (a : R) :
    ∃ B : ℝ, ∀ t ∈ P, log (max 1 ‖x t a‖) ≤ B := by
  obtain ⟨B, h⟩ := hP.exists_bound_of_continuousOn (hc a)
  exact ⟨log (max 1 B), fun t ht => Real.log_le_log (by positivity)
    (max_le_max_left _ (h t ht))⟩

theorem start_bound (hP : IsCompact P)
    (hc : ∀ a, ContinuousOn (fun t => x t a) P) (F : Finset S.A) :
    ∃ B : ℝ, ∀ (q : S.A →+* qbar) (τ : qbar →+* ℂ) (t : T), t ∈ P →
      τ.comp q = (x t).comp π → start F q (Emb.ofCompleted none τ) ≤ B := by
  choose b hb using fun a => fee_bound x hP hc (π a)
  refine ⟨1 + ∑ a ∈ F, b a, fun q τ t ht h => ?_⟩
  unfold start
  refine add_le_add (Emb.arch_le _ zero_le_one) (Finset.sum_le_sum fun a _ => ?_)
  rw [fee_arch, show τ (q a) = x t (π a) from RingHom.congr_fun h a]
  exact hb a t ht

private theorem inverse_bound (hP : IsCompact P)
    (hc : ∀ a, ContinuousOn (fun t => x t a) P) (c a : S.A)
    (ha : a ≠ c → IsUnit (π c - π a)) :
    ∃ B : ℝ, ∀ (q : S.A →+* qbar) (τ : qbar →+* ℂ) (t : T), t ∈ P →
      τ.comp q = (x t).comp π → fee (Emb.ofCompleted none τ) ((q c - q a)⁻¹) ≤ B := by
  by_cases e : a = c
  · subst a
    exact ⟨0, fun q τ t ht h => by rw [fee_arch]; simp⟩
  let u := (ha e).unit
  obtain ⟨B, hb⟩ := fee_bound x hP hc (↑u⁻¹ : R)
  refine ⟨B, fun q τ t ht h => ?_⟩
  have hv : τ (q c - q a) = x t (u : R) := by
    change _ = x t (π c - π a)
    rw [map_sub, map_sub, show τ (q c) = x t (π c) from RingHom.congr_fun h c,
      show τ (q a) = x t (π a) from RingHom.congr_fun h a]
  have hu : (x t (u : R))⁻¹ = x t (↑u⁻¹ : R) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, Units.mul_inv, map_one]
  rw [fee_arch, map_inv₀, hv, hu]
  exact hb t ht

theorem chords_bound (hP : IsCompact P)
    (hc : ∀ a, ContinuousOn (fun t => x t a) P)
    (hu : ∀ i, ∀ a ∈ S.C.holes, a ≠ r.centre i → IsUnit (π (r.centre i) - π a)) :
    ∃ B : ℝ, ∀ (q : S.A →+* qbar) (τ : qbar →+* ℂ) (t : T), t ∈ P →
      τ.comp q = (x t).comp π →
      ∑ i, chord S.C (r.centre i) q (Emb.ofCompleted none τ) ≤ B := by
  choose b hb using fun i (a : S.C.holes) =>
    inverse_bound x π hP hc (r.centre i) a.val (hu i a.val a.property)
  refine ⟨∑ i, ∑ a : S.C.holes, b i a, fun q τ t ht h => ?_⟩
  refine Finset.sum_le_sum fun i _ => ?_
  rw [chord, ← Finset.sum_attach]
  exact Finset.sum_le_sum fun a _ => hb i a q τ t ht h

/-- A single local constant before the level, markings and embedding.
The exact price identity also supplies the global route budget. -/
theorem lit_compact (W : Coords S) (hP : IsCompact P)
    (hc : ∀ a, ContinuousOn (fun t => x t a) P)
    (hu : ∀ i, ∀ a ∈ S.C.holes, a ≠ r.centre i → IsUnit (π (r.centre i) - π a)) :
    ∃ (K : ℝ) (F : Finset S.A) (D : ℝ), 1 ≤ K ∧ 0 ≤ D ∧
      ∀ M : MarkedChart S, r.Fit M → ∃ w : Ink W.Var,
        (∀ v, w.s v = K * (start F M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v)) ∧
        (∀ v j, w.h v j = w.s v) ∧ (∀ γ : r.Markings M W, Lit w r γ) ∧
        ∀ (τ : qbar →+* ℂ) t, t ∈ P → τ.comp M.q = (x t).comp π →
          w.s (Emb.ofCompleted none τ) ≤ D := by
  obtain ⟨K, F, hK, h⟩ := lit_route W r
  obtain ⟨A, hA⟩ := start_bound x π hP hc F
  obtain ⟨B, hB⟩ := chords_bound x π r hP hc hu
  obtain ⟨C, hC⟩ := (light_arcSlope r.arc).bounded
  refine ⟨K, F, max 0 (K * (A + B + 1 + C)), hK, le_max_left .., fun M hM => ?_⟩
  obtain ⟨w, hw, hh, hl⟩ := h M hM
  refine ⟨w, hw, hh, hl, fun τ t ht he => ?_⟩
  rw [hw, group_fee, add_zero, show wild (Emb.ofCompleted none τ).base M.e = 1 by
    change wild none _ = 1
    simp [wild]]
  refine le_trans ?_ (le_max_right ..)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (add_le_add (hA M.q τ t ht he) (hB M.q τ t ht he)) le_rfl)
    ((le_abs_self _).trans (hC _))) (zero_le_one.trans hK)

end LocalPrice
end SectionConjecture.LogBound.MovingGates
