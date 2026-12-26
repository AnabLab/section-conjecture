import SectionConjecture.LogBound.TraceCharts.DiagramPrice
import SectionConjecture.LogBound.MovingGates.OddPrice

/-!
# One route price at the arc centres

At the lifts of the algebraic origin, one price for every path has
bounded slopes simultaneously at the compatible complex embeddings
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

/-- Both local bounds and the global budget hold for the same ink,
with constants independent of the lift, ground embedding and level. -/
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
  let Z := Sol C.P.zeroPoint (C.P.Cover B.ring)
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite Z := Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  let : TopologicalSpace Z := ⊥
  let : DiscreteTopology Z := ⟨rfl⟩
  intro r
  obtain ⟨K, F, D₁, hK, hD, H⟩ := LocalPrice.lit_compact
    (fun x : Z => σ.comp x.toRingHom) X.base r W Set.finite_univ.isCompact
    (fun _ => continuous_of_discreteTopology.continuousOn) (fun i => X.clearOver (u i))
  obtain ⟨D₂, -, hb⟩ := LocalPrice.odd_bound r hK F (fun x : Z => x.toRingHom.comp X.base)
  refine ⟨K, F, max D₁ D₂, hK, hD.trans (le_max_left ..), ?_⟩
  intro χ x A _ _ T hT M
  have hr : r.Fit M := X.levelAt_fit χ x hc T hT _ _
  obtain ⟨w, hw, -, hl, ha⟩ := H M hr
  exact ⟨w, route_budget (r := r) (M := M) (w := w) (T := F) hK hw,
    fun j shear => X.lit_of_surjective u hu hr hl j shear (X.levelAt_fit χ x hc T hT _ _),
    fun τ hτ => (ha τ x (Set.mem_univ _) (X.levelAt_comp χ x hc T hT hτ)).trans
      (le_max_left ..),
    fun p hp o ho => (hb M rfl χ x rfl w hw p hp o ho).trans (le_max_right ..)⟩

end SectionConjecture.LogBound.TraceCharts.OverSpread
