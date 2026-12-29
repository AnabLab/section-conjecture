import SectionConjecture.LogBound.TateSeeds.TateVertices
import SectionConjecture.LogBound.TateSeeds.TateFixed
import SectionConjecture.LogBound.TateSeeds.TateRim
import SectionConjecture.LogBound.TateSeeds.CuspEdges

/-!
# Scalar routes after the choice of a marked fibre

Trcal 114–124, 194–232 and trchoice 348–425. The compact reference
regions give a uniform gap and a coordinate bound before the pitch is
selected. The same inequalities must survive restriction to the cusp
line for every order, row and phase of the measured packet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open SurfaceMetric DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical Adapter BoundaryCosts.Physical Filter
open scoped Classical

variable {w : CuspRoute Unit} {σ : qbar →+* ℂ} {P : Pool} {S : Bool → ℝ}

/-- The two endpoint markings agree before restriction. Only the
interior markings are required to be stationary. -/
structure Stops (w : CuspRoute Unit) : Prop where
  long : 2 ≤ w.r.n
  start : w.r.centre 0 = w.S.c
  arc : w.r.arc 0 = Polynomial.X
  mid : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0
  loop : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1

/-- Coordinate bounds on the actual reference region. The lower
bounds concern only distinct neighbouring stops, the punctures and
the two fixed points used for the comparison. -/
structure Separated (w : CuspRoute Unit) (σ : qbar →+* ℂ) (δ R : ℝ) : Prop where
  cusp : w.S.c ∈ w.S.C.holes
  radius : ‖σ (w.M.q w.S.c)‖ + 1 ≤ R
  gap : ∀ i ∈ w.S.C.holes, σ (w.M.q i) = σ (w.M.q w.S.c) ∨
    δ ≤ ‖σ (w.M.q i) - σ (w.M.q w.S.c)‖
  aux : ∀ i ∈ w.S.C.holes, δ ≤ ‖σ (w.M.q i) - σ (w.M.q w.S.c) - 1‖
  bound : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → ‖σ (w.M.q (w.r.centre j))‖ ≤ R
  inside : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → ∀ i ∈ w.S.C.holes,
    δ ≤ dist (σ (w.M.q (w.r.centre j))) (σ (w.M.q i))
  step : ∀ j : Fin w.r.n, j.castSucc ≠ 0 → j.succ ≠ Fin.last w.r.n →
    δ ≤ dist (σ (w.M.q (w.r.centre j.castSucc))) (σ (w.M.q (w.r.centre j.succ)))

variable (wet : ∀ (θ : Circle) j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))

/-- The restricted vertices with their original arithmetic markings. -/
abbrev markedAt (θ : Circle) :=
  evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) (wet θ)

local notation "vtx" => markedAt wet

/-- The part needed by both the shifted period trip and the annular
comparison. Each conclusion refers to the same restricted points. -/
structure Cleared (k D : ℝ) : Prop where
  base : w.centre wet = σ.comp w.M.q
  first : ∀ θ j, ((vtx) θ j).comp (Jet.origin w.S.C w.M.F) = w.centre wet
  closed : ∀ θ, (vtx) θ (Fin.last w.r.n) = (vtx) θ 0
  fixed : ∀ θ j, w.r.arc j = 0 → (vtx) θ j = (vtx) 1 j
  coord : ∀ θ j, j ≠ 0 → j ≠ Fin.last w.r.n →
    ((vtx) θ j (Jet.coord w.S.C w.M.F)) = w.centre wet (w.r.centre j)
  small : 4 * Real.exp (-S false) ≤ 1
  clear : ∀ i ∈ w.S.C.holes, w.centre wet i = w.centre wet w.S.c ∨
    4 * Real.exp (-S false) ≤ ‖w.centre wet i - w.centre wet w.S.c‖
  apart : ∀ i ∈ w.S.C.holes,
    4 * Real.exp (-S false) ≤ ‖w.centre wet i - w.centre wet w.S.c - 1‖
  edges : ∀ (U : TopologicalSpace.Opens ℂ),
    (∀ z : ℂ, z ∈ U ↔ ∀ h ∈ w.S.C.holes, z ≠ w.centre wet h) →
    ∀ θ (j : Fin w.r.n), Edges U ((vtx) θ j.castSucc (Jet.coord w.S.C w.M.F)) ((vtx) θ j.succ (Jet.coord w.S.C w.M.F)) D k

/-- Metric comparison at the chosen pitch. An open ball still avoids
the cusp when its radius is exactly the distance to the cusp. -/
private theorem separated_edges {δ R D k r : ℝ} (long : 2 ≤ w.r.n)
    (hs : w.Separated σ δ R) (hD : R ≤ D) (small : 4 * r ≤ 1)
    (gap : 4 * r ≤ δ) (low : Real.exp (-D * k) ≤ r)
    (U : TopologicalSpace.Opens ℂ)
    (cut : ∀ z : ℂ, z ∈ U ↔ ∀ i ∈ w.S.C.holes, z ≠ σ (w.M.q i))
    (q : Fin (w.r.n + 1) → ℂ)
    (hq0 : dist (q 0) (σ (w.M.q w.S.c)) = r)
    (hql : q (Fin.last w.r.n) = q 0)
    (hqp : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → q j = σ (w.M.q (w.r.centre j))) :
    ∀ j : Fin w.r.n, Edges U (q j.castSucc) (q j.succ) D k := by
  have hr := (Real.exp_pos _).trans_le low
  have first : ‖q 0‖ ≤ D ∧
      ∀ i ∈ w.S.C.holes, Real.exp (-D * k) ≤ dist (σ (w.M.q i)) (q 0) := by
    constructor
    · rw [dist_eq_norm] at hq0
      linarith only [small, hD, hs.radius, hq0, norm_sub_norm_le (q 0) (σ (w.M.q w.S.c))]
    · intro i hi
      rcases hs.gap i hi with eq | sep
      · rw [eq, dist_comm, hq0]
        exact low
      rw [← dist_eq_norm] at sep
      linarith only [low, hr, gap, sep, hq0,
        dist_triangle (σ (w.M.q i)) (q 0) (σ (w.M.q w.S.c))]
  have clear : ∀ j, ‖q j‖ ≤ D ∧
      ∀ i ∈ w.S.C.holes, Real.exp (-D * k) ≤ dist (σ (w.M.q i)) (q j) := by
    intro j
    by_cases hj : j = 0
    · rw [hj]
      exact first
    by_cases hl : j = Fin.last w.r.n
    · rw [hl, hql]
      exact first
    rw [hqp j hj hl]
    refine ⟨(hs.bound j hj hl).trans hD, fun i hi => ?_⟩
    rw [dist_comm]
    linarith only [hr, low, gap, hs.inside j hj hl i hi]
  have ball : ∀ i, Metric.ball (q i) (Real.exp (-D * k)) ⊆ (U : Set ℂ) := by
    intro i z hz
    refine (cut z).2 fun a ha eq => ?_
    rw [eq] at hz
    exact (not_lt.2 ((clear i).2 a ha)) (Metric.mem_ball.1 hz)
  have far : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → Real.exp (-D * k) ≤ dist (q j) (q 0) := by
    intro j hj hl
    have hd : δ ≤ dist (q j) (σ (w.M.q w.S.c)) := by
      rw [hqp j hj hl]
      exact hs.inside j hj hl _ hs.cusp
    linarith only [hr, low, gap, hd, hq0, dist_triangle (q j) (q 0) (σ (w.M.q w.S.c))]
  intro j
  refine ⟨(clear _).1, (clear _).1, ball _, ball _, ?_⟩
  by_cases hj : j.castSucc = 0
  · have hl : j.succ ≠ Fin.last w.r.n := by
      intro he
      have h₀ : j.val = 0 := congrArg Fin.val hj
      have h₁ : j.val + 1 = w.r.n := congrArg Fin.val he
      omega
    rw [hj, dist_comm]
    exact far _ (Fin.succ_ne_zero _) hl
  by_cases hl : j.succ = Fin.last w.r.n
  · rw [hl, hql]
    exact far _ hj (Fin.castSucc_ne_last _)
  rw [hqp _ hj (Fin.castSucc_ne_last _), hqp _ (Fin.succ_ne_zero _) hl]
  linarith only [hr, low, gap, hs.step j hj hl]

/-- **Goal for the scalar seats.** Trcal 114–124, 194–232. Get one threshold before the
marked lifts. Choose it so that four times the radius is at most
both the fixed gap and one. Use `issued_vertices` and
`fixed_evaluations` to read the endpoints and the stationary stops.
Adapt the proof of `cusp_edges` to the uniform gap and
the supplied coordinate bounds. The statement of `cusp_edges` fixes its
threshold after the configuration is known. Here the threshold must
work before that choice. The depth may equal the pitch.
The caller is `calibrated_stops`. -/
theorem uniform_clearance {δ R C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ k : ℝ in atTop, ∀ D ≥ max C R,
      ∀ (w : CuspRoute Unit) (σ : qbar →+* ℂ), w.Stops → w.Separated σ δ R →
      ∀ (P : Pool), P.e = w.M.e → ∀ (S : Bool → ℝ), S false = C * k →
      ∀ (wet : ∀ (θ : Circle) j f,
        Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f)),
      Cleared wet k D := by
  have tend : Tendsto (fun k : ℝ => 4 * Real.exp (-C * k)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hC))).const_mul 4
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    tend.eventually (ge_mem_nhds (lt_min one_pos hδ))] with k hk bound
  intro D hD w σ st hs P order S hS wet
  have both : 4 * Real.exp (-S false) ≤ min 1 δ := by
    rw [hS, ← neg_mul]
    exact bound
  obtain ⟨small, gap⟩ := le_min_iff.mp both
  have low : Real.exp (-D * k) ≤ Real.exp (-S false) := by
    rw [hS, neg_mul]
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      ((le_max_left C R).trans hD) hk))
  have issued := fun θ : Circle =>
    w.issued_vertices st.start st.arc st.mid st.loop P order S σ θ (wet θ)
  have base : w.centre wet = σ.comp w.M.q := (issued 1).1 0
  refine ⟨base, ?_, fun θ => (issued θ).2.1, ?_, ?_, small, ?_, ?_, ?_⟩
  · intro θ j
    rw [base]
    exact (issued θ).1 j
  · intro θ j
    exact (w.fixed_evaluations σ (P.tint S (pair 1 θ) ∘ cuspSlot)
      (P.tint S (pair 1 1) ∘ cuspSlot) (wet θ) (wet 1) j).2
  · intro θ j hj hl
    rw [base]
    exact (issued θ).2.2.2 j hj hl
  · rw [base]
    exact fun i hi => (hs.gap i hi).imp_right (gap.trans ·)
  · rw [base]
    exact fun i hi => gap.trans (hs.aux i hi)
  · intro U cut θ
    rw [base] at cut
    exact separated_edges st.long hs ((le_max_right C R).trans hD) small gap low U cut
      (fun j => markedAt wet θ j (Jet.coord w.S.C w.M.F)) (issued θ).2.2.1
      (RingHom.congr_fun (issued θ).2.1 _) (issued θ).2.2.2

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
