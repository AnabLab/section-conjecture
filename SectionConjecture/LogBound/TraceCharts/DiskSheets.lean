import Mathlib.Analysis.Complex.Liouville
import OAI.NumberTheory.Transcendence.PeriodBounds.EtalePackets.DiskBranches
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Sheets over the chart polydisk and their Taylor coefficients

Trmark 463–472. A principal chart (`Presentation.Solved`) gives a polydisk of radius
`exp (-C (1 + L))`. Over it a finite étale algebra over a domain has all its sheets on the
whole polydisk: they are holomorphic and list every fibre bijectively, so the marking at the
centre is one of them ("all higher root charts are unramified over the corresponding complex
polydisks"). The sheets are those of openai/math `EtalePackets.branches`.

A single bound on all points of the fibres bounds every sheet. `Cut.algebra_le` gives such a
bound. Cauchy's estimate along complex lines then bounds the Taylor coefficients on the smaller
closed polydisk, with one constant for all sheets (`DiskSheets.depth_coeff_le`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Metric OAI.NumberTheory.Transcendence

variable {σ : Type} [Fintype σ]

/-- Cauchy's estimate along a complex line. Let `f` be holomorphic on the polydisk
`ball c ρ` with bound `M`, and let the closed disk of radius `r` about `z` in the direction
`v` lie inside it. Then the Taylor coefficients of `t ↦ f (z + t • v)` at `0` decay like
`M / r ^ n`. -/
theorem line_coeff_le {f : (σ → ℂ) → ℂ} {c z v : σ → ℂ} {ρ r M : ℝ}
    (hf : DifferentiableOn ℂ f (ball c ρ)) (hM : ∀ w ∈ ball c ρ, ‖f w‖ ≤ M)
    (hr : 0 < r) (hz : ‖z - c‖ + r * ‖v‖ < ρ) (n : ℕ) :
    ‖PowerSeries.coeff n (taylorSeries 0 fun t : ℂ => f (z + t • v))‖ ≤ M / r ^ n := by
  have hm (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) r) : z + t • v ∈ ball c ρ := by
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_ball, dist_eq_norm, show z + t • v - c = (z - c) + t • v by abel]
    calc ‖(z - c) + t • v‖ ≤ ‖z - c‖ + ‖t‖ * ‖v‖ := (norm_add_le _ _).trans_eq (by
            rw [norm_smul])
      _ ≤ ‖z - c‖ + r * ‖v‖ := by gcongr
      _ < ρ := hz
  have hd : DifferentiableOn ℂ (fun t : ℂ => f (z + t • v)) (closedBall 0 r) :=
    hf.comp (by fun_prop) hm
  have hc : DiffContOnCl ℂ (fun t : ℂ => f (z + t • v)) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball 0 hr.ne']
  exact norm_coeff_taylorSeries_le hr hc
    (fun t ht => hM _ (hm t (sphere_subset_closedBall ht))) n

variable {R : Type} [CommRing R] (A : Type) [CommRing A] [Algebra R A]

/-- The sheets of `A` over the polydisk `ball c ρ` above a family `p` of points of the
base. They are holomorphic, list the fibre bijectively at every point of the polydisk, and
every continuous family of points above `p` is one of them. -/
structure DiskSheets (c : σ → ℂ) (ρ : ℝ) (p : (σ → ℂ) → R →+* ℂ) where
  /-- The sheet with index `i` at the point `z`. -/
  b : Fin (Module.finrank R A) → (σ → ℂ) → A →+* ℂ
  holo : ∀ i a, AnalyticOnNhd ℂ (fun z => b i z a) (ball c ρ)
  list : ∀ z ∈ ball c ρ,
    Set.BijOn (fun i => b i z) Set.univ {f | ∀ x, f (algebraMap R A x) = p z x}
  lift : ∀ v : (σ → ℂ) → A →+* ℂ, (∀ a, ContinuousOn (fun z => v z a) (ball c ρ)) →
    (∀ z ∈ ball c ρ, ∀ x, v z (algebraMap R A x) = p z x) →
    ∃! i, Set.EqOn v (b i) (ball c ρ)

namespace DiskSheets

variable {A} {c : σ → ℂ} {ρ : ℝ} {p : (σ → ℂ) → R →+* ℂ}

/-- A finite étale algebra over a domain has its sheets over every polydisk on which the
base point varies holomorphically. -/
theorem nonempty [IsDomain R] [Module.Finite R A] [Algebra.Etale R A] (hρ : 0 < ρ)
    (hp : ∀ x, AnalyticOnNhd ℂ (fun z => p z x) (ball c ρ)) :
    Nonempty (DiskSheets A c ρ p) := by
  obtain ⟨b, hb, hl, hu⟩ := PeriodBounds.EtalePackets.branches A ⟨c, mem_ball_self hρ⟩
    isOpen_ball (convex_ball c ρ) p hp
  exact ⟨⟨b, hb, hl, hu⟩⟩

variable (S : DiskSheets A c ρ p)
include S

/-- The marking at the centre is one of the sheets. -/
theorem centre (hρ : 0 < ρ) {q : A →+* ℂ} (hq : ∀ x, q (algebraMap R A x) = p c x) :
    ∃ i, S.b i c = q := by
  obtain ⟨i, -, hi⟩ := (S.list c (mem_ball_self hρ)).surjOn hq
  exact ⟨i, hi⟩

/-- Each sheet lies above the base point. -/
theorem above (i : Fin (Module.finrank R A)) {z : σ → ℂ} (hz : z ∈ ball c ρ) (x : R) :
    S.b i z (algebraMap R A x) = p z x :=
  (S.list z hz).mapsTo (Set.mem_univ i) x

/-- **Cauchy's estimate on every sheet.** One bound `M` on all points of the fibres over the
polydisk bounds the Taylor coefficients of every sheet along every complex line. -/
theorem coeff_le {a : A} {M : ℝ}
    (hM : ∀ z ∈ ball c ρ, ∀ φ : A →+* ℂ, (∀ x, φ (algebraMap R A x) = p z x) → ‖φ a‖ ≤ M)
    (i : Fin (Module.finrank R A)) {z v : σ → ℂ} {r : ℝ} (hr : 0 < r)
    (hz : ‖z - c‖ + r * ‖v‖ < ρ) (n : ℕ) :
    ‖PowerSeries.coeff n (taylorSeries 0 fun t : ℂ => S.b i (z + t • v) a)‖ ≤ M / r ^ n :=
  line_coeff_le (fun w hw => ((S.holo i a) w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => hM w hw _ (S.above i hw)) hr hz n

/-- **The Taylor coefficients at a trace depth** (trmark 463–472). On the polydisk of radius
`exp (-C (1 + L))` with the bound `exp (B (1 + L))` on the fibres, the coefficients along
unit directions at points of the closed polydisk of a third of the radius are at most
`3 ^ n * exp ((B + n C) (1 + L))`. The constant is the same for all sheets. -/
theorem depth_coeff_le {B C L : ℝ} (hρ : ρ = Real.exp (-C * (1 + L))) {a : A}
    (hM : ∀ z ∈ ball c ρ, ∀ φ : A →+* ℂ, (∀ x, φ (algebraMap R A x) = p z x) →
      ‖φ a‖ ≤ Real.exp (B * (1 + L)))
    (i : Fin (Module.finrank R A)) {z v : σ → ℂ} (hz : z ∈ closedBall c (ρ / 3))
    (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (taylorSeries 0 fun t : ℂ => S.b i (z + t • v) a)‖ ≤
      3 ^ n * Real.exp ((B + n * C) * (1 + L)) := by
  have hpos : 0 < ρ := hρ ▸ Real.exp_pos _
  rw [mem_closedBall, dist_eq_norm] at hz
  have hd : ‖z - c‖ + ρ / 3 * ‖v‖ < ρ := by
    nlinarith [norm_nonneg v]
  refine (S.coeff_le hM i (by positivity) hd n).trans_eq ?_
  rw [div_pow, div_div_eq_mul_div, mul_comm, mul_div_assoc, hρ, ← Real.exp_nat_mul,
    ← Real.exp_sub]
  ring_nf

end DiskSheets

end
end SectionConjecture.LogBound.TraceCharts
