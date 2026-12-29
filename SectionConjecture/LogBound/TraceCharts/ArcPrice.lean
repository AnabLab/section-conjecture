import SectionConjecture.LogBound.LocalSplitting.PairOrigins
import SectionConjecture.LogBound.TraceCharts.DiagramPrice
import SectionConjecture.LogBound.MovingGates.OddPrice
import SectionConjecture.LogBound.MarkedCharts.SeedFrames

/-!
# One route price at the arc centres

At the lifts of the algebraic origin, one price for every path has
bounded slopes simultaneously at all complex embeddings
and at the places over every odd prime.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.OverSpread

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts MovingGates Arith
open scoped Classical

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  (X : OverSpread S W C) {d : ℕ} (u : Fin (d + 1) → J)

/-- The common root order may vary with the level. Its odd part
divides a fixed integer chosen before the chart constants. -/
theorem lit_arc_all_of_dvd [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes) (C₀ : ℕ) (hC : 0 < C₀) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ (K : ℝ) (F : Finset S.A) (D : ℝ), 1 ≤ K ∧ 0 ≤ D ∧
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
      {A : Type} [Group A] [Fintype A] (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀)
      (e : ℕ+) (he : Nat.card A ∣ e.val) (_hd : ∃ a : ℕ, e.val ∣ C₀ * 2 ^ a),
      let M := (X.levelAt χ x hc T hT).withOrder e he
      ∃ w : Ink W.Var, Emb.Budget w.s.val (K * routeCost r F M) ∧
        (∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
          (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
        (∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ D) ∧
        ∀ p : Nat.Primes, p.val ≠ 2 → ∀ o : Emb qbar, o.base = some p → w.s o ≤ D := by
  let Z := Sol C.P.zeroPoint (C.P.Cover B.ring)
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite Z := Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  let : TopologicalSpace Z := ⊥
  let : DiscreteTopology Z := ⟨rfl⟩
  let σ₀ := algebraMap ℚ ℂ
  have h := LocalSplitting.Receiver.Pullback.compact_embeddings σ₀ k
  intro r
  obtain ⟨K, F, D₁, hK, hD, H⟩ := LocalPrice.lit_compact
    (fun t : Z × Sol σ₀ k => t.2.toRingHom.comp t.1.toRingHom) X.base r W
    (Set.finite_univ.isCompact.prod h)
    (fun a => continuousOn_prod_of_discrete_left.mpr fun x =>
      (Sol.continuous_apply (x a)).continuousOn) (fun i => X.clearOver (u i))
  obtain ⟨D₂, -, hb⟩ :=
    LocalPrice.odd_bound_of_dvd r hK F (fun x : Z => x.toRingHom.comp X.base) C₀ hC
  refine ⟨K, F, max D₁ D₂, hK, hD.trans (le_max_left ..), ?_⟩
  intro χ x A _ _ T hT e he hd M
  obtain ⟨τ, hτ⟩ := exists_embedding_comp k χ σ
  have hq : τ.comp M.q = (σ.comp x.toRingHom).comp X.base := X.atLift_comp χ x hτ
  have hr : r.Fit M := X.route_fit _ τ hq _ _
  obtain ⟨w, hw, -, hl, ha⟩ := H M hr
  exact ⟨w, route_budget (r := r) (M := M) (w := w) (T := F) hK hw,
    fun j shear => X.lit_of_surjective u hu hr hl j shear (X.route_fit _ τ hq _ _),
    fun τ => (ha τ (x, Sol.equivAlgHom.symm (τ.comp χ).toRatAlgHom)
      ⟨Set.mem_univ _, Set.mem_univ _⟩ rfl).trans (le_max_left ..),
    fun p hp o ho => (hb M hd χ x rfl w hw p hp o ho).trans (le_max_right ..)⟩

/-- Both local bounds and the global budget hold for the same ink,
with constants independent of the lift, ground embedding and level. -/
theorem lit_arc_all [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ (K : ℝ) (F : Finset S.A) (D : ℝ), 1 ≤ K ∧ 0 ≤ D ∧
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
      {A : Type} [Group A] [Fintype A] (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀),
      let M := X.levelAt χ x hc T hT
      ∃ w : Ink W.Var, Emb.Budget w.s.val (K * routeCost r F M) ∧
        (∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
          (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
        (∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ D) ∧
        ∀ p : Nat.Primes, p.val ≠ 2 → ∀ o : Emb qbar, o.base = some p → w.s o ≤ D := by
  obtain ⟨K, F, D, hK, hD, h⟩ := X.lit_arc_all_of_dvd u hu hc (Nat.card S.G₀) Nat.card_pos
  refine ⟨K, F, D, hK, hD, ?_⟩
  intro χ x A _ _ T hT M
  obtain ⟨a, ha⟩ := M.card_eq_mul_two_pow
  exact h χ x T hT M.e dvd_rfl ⟨a, dvd_of_eq ha⟩

/-- The compatible case uses only the existence of a ground embedding,
which already implies algebraicity. -/
theorem lit_arc [CharZero k] (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ (K : ℝ) (F : Finset S.A) (D : ℝ), 1 ≤ K ∧ 0 ≤ D ∧
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
      {A : Type} [Group A] [Fintype A] (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀),
      let M := X.levelAt χ x hc T hT
      ∃ w : Ink W.Var, Emb.Budget w.s.val (K * routeCost r F M) ∧
        (∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
          (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
        (∀ τ : qbar →+* ℂ, τ.comp χ = σ → w.s (Emb.ofCompleted none τ) ≤ D) ∧
        ∀ p : Nat.Primes, p.val ≠ 2 → ∀ o : Emb qbar, o.base = some p → w.s o ≤ D := by
  intro r
  by_cases h : Nonempty (k →+* qbar)
  · obtain ⟨ι⟩ := h
    have := Algebra.IsAlgebraic.of_injective ι.toRatAlgHom ι.injective
    obtain ⟨K, F, D, hK, hD, H⟩ := X.lit_arc_all u hu hc
    refine ⟨K, F, D, hK, hD, ?_⟩
    intro χ x A _ _ T hT M
    obtain ⟨w, hw, hl, ha, hp⟩ := H χ x T hT
    exact ⟨w, hw, hl, fun τ _ => ha τ, hp⟩
  exact ⟨1, ∅, 0, le_rfl, le_rfl, fun χ => (h ⟨χ⟩).elim⟩

end SectionConjecture.LogBound.TraceCharts.OverSpread
