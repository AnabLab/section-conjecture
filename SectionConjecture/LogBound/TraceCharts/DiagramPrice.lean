import SectionConjecture.LogBound.TraceCharts.RouteCentre
import SectionConjecture.LogBound.TraceCharts.SelectedMarkings
import SectionConjecture.LogBound.MovingGates.LocalPrice
import SectionConjecture.LogBound.MovingGates.RouteBudget

/-!
# A common price for the entire diagram

Trmark 269–304 and trchoice 46–60. Traverse the finite vertex set once
to price all the paths. Any occurrence of a vertex, on any sheet, can
be read from this list. The repetitions, path lengths and label actions
therefore have no effect on the price of the individual markings.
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

/-- A price for a list containing every vertex prices each route in the diagram. -/
theorem lit_of_surjective (hu : Function.Surjective u) {M : MarkedChart S}
    (h : (X.route u (fun _ => Equiv.refl Unit)).Fit M) {w : Ink W.Var}
    (hl : ∀ γ : (X.route u (fun _ => Equiv.refl Unit)).Markings M W,
      Lit w (X.route u (fun _ => Equiv.refl Unit)) γ)
    {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
    (hr : (X.route j shear).Fit M) (γ : (X.route j shear).Markings M W) :
    Lit w (X.route j shear) γ := by
  obtain ⟨g, rfl⟩ := (hr.allMarkings W).surjective γ
  intro i
  obtain ⟨a, ha⟩ := hu (j i)
  have e := X.selected_same (fun _ => g i) h hr ha
  have hp := hl (X.selected (fun _ => g i) u _ h) a
  simp only [e] at hp
  exact hp

/-- A single local bound for the whole compact, with a global budget
computed on the same finite list of vertices. -/
theorem lit_family (hu : Function.Surjective u)
    {T : Type} [TopologicalSpace T] (x : T → C.P.Cover B.ring →+* ℂ)
    {P : Set T} (hP : IsCompact P) (hx : ∀ a, ContinuousOn (fun t => x t a) P) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ (K : ℝ) (F : Finset S.A) (D : ℝ), 1 ≤ K ∧ 0 ≤ D ∧
    ∀ M : MarkedChart S, r.Fit M → ∃ w : Ink W.Var,
      (∀ v j, w.h v j = w.s v) ∧ Emb.Budget w.s.val (K * routeCost r F M) ∧
      (∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y),
        (X.route j shear).Fit M → ∀ γ : (X.route j shear).Markings M W,
          Lit w (X.route j shear) γ) ∧
      ∀ (τ : qbar →+* ℂ) t, t ∈ P → τ.comp M.q = (x t).comp X.base →
        w.s (Emb.ofCompleted none τ) ≤ D := by
  intro r
  obtain ⟨K, F, D, hK, hD, H⟩ := LocalPrice.lit_compact x X.base r W hP hx
    (fun i => X.clearOver (u i))
  refine ⟨K, F, D, hK, hD, fun M hr => ?_⟩
  obtain ⟨w, hw, hh, hl, hb⟩ := H M hr
  exact ⟨w, hh, route_budget (r := r) (M := M) (w := w) (T := F) hK hw,
    fun j shear => X.lit_of_surjective u hu hr hl j shear, hb⟩

/-- At the algebraic origin there are only finitely many lifts on the
fixed translated cover. The constant is chosen before the embedding
of the ground field, the lift, the frame torsor and the reduction. -/
theorem lit_level [CharZero k] (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ (K : ℝ) (F : Finset S.A) (D : ℝ), 1 ≤ K ∧ 0 ≤ D ∧
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
      {A : Type} [Group A] [Fintype A] (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀),
      let M := X.levelAt χ x hc T hT
      ∃ w : Ink W.Var, Emb.Budget w.s.val (K * routeCost r F M) ∧
        (∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
          (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
        ∀ τ : qbar →+* ℂ, τ.comp χ = σ → w.s (Emb.ofCompleted none τ) ≤ D := by
  let Z := Sol C.P.zeroPoint (C.P.Cover B.ring)
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite Z := Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  let : TopologicalSpace Z := ⊥
  let : DiscreteTopology Z := ⟨rfl⟩
  intro r
  obtain ⟨K, F, D, hK, hD, H⟩ := X.lit_family u hu (fun x : Z => σ.comp x.toRingHom)
    (Set.finite_univ.isCompact) (fun _ => continuous_of_discreteTopology.continuousOn)
  refine ⟨K, F, D, hK, hD, ?_⟩
  intro χ x A _ _ T hT M
  obtain ⟨w, -, hw, hl, hb⟩ := H M (X.levelAt_fit χ x hc T hT _ _)
  exact ⟨w, hw, fun j shear => hl j shear (X.levelAt_fit χ x hc T hT _ _),
    fun τ hτ => hb τ x (Set.mem_univ _) (X.levelAt_comp χ x hc T hT hτ)⟩

end SectionConjecture.LogBound.TraceCharts.OverSpread
