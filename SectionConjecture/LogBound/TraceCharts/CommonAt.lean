import SectionConjecture.LogBound.TraceCharts.CommonPrice
import SectionConjecture.LogBound.InverseChart.UniformChart

/-!
# The common price at the selected complex embedding

Trmark 119–141, trperiod 982–1013 and trchoice 46–60. On the finite
cover, apply the uniform Taylor estimate to the marked coordinates.
The compact on the underlying pair chart controls both the inverse
chart and the marked vertices, with the same global price for all
the marked routes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.OverSpread

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts MovingGates Arith
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open scoped Classical

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  (X : OverSpread S W C) {d : ℕ} (u : Fin (d + 1) → J)
  {A : Type} [CommRing A] (m : Localization.Away C.P.d →+* A)
  {k₀ : Type} [Field k₀] [Algebra k₀ A] {σ₀ : k₀ →+* ℂ}
  {Y Z : Type} [Fintype Y] [Fintype Z]
  [Algebra (MvPolynomial Z k) (Cover m (C.P.Cover B.ring))]
  [Algebra.Etale (MvPolynomial Z k) (Cover m (C.P.Cover B.ring))]

local notation "R" => Cover m (C.P.Cover B.ring)
local notation "π" => RingHom.comp (fromCover m (C.P.Cover B.ring)) X.base

/-- Feed the compact membership supplied by `compact_pairMap_cover`
at the actual reading. The global route budget and both local bounds
use the same centre. No positive-degree coefficient test is needed. -/
theorem lit_common_at (hu : Function.Surjective u)
    {P : Set (Sol σ₀ A)} (hP : IsCompact P) (η : Z → Option Y) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ (K : ℝ) (F : Finset S.A) (D H : ℝ), 1 ≤ K ∧ 0 ≤ D ∧ 0 ≤ H ∧
    ∀ (q : R →+* qbar) (M : MarkedChart S), M.q = q.comp π →
      ∀ τ : qbar →+* ℂ, (∃ b ∈ P, (τ.comp q).comp (algebraMap A R) = b.toRingHom) →
      ∃ w : Ink W.Var, Emb.Budget w.s.val (K * routeCost r F M) ∧
        (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm V),
          (X.route j shear).Fit M ∧ ∀ γ : (X.route j shear).Markings M W,
            Lit w (X.route j shear) γ) ∧
        w.s (Emb.ofCompleted none τ) ≤ D ∧
        ∀ l : Lift k q η, (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ H := by
  intro r
  obtain ⟨K, F, D, H, hK, hD, hH, price⟩ := X.lit_common u m hu hP η
    (fun f v => InverseChart.uniform_chart (k := k) f v η (π ∘ W.u))
  refine ⟨K, F, D, H, hK, hD, hH, ?_⟩
  rintro q M he τ ⟨b, hb, e⟩
  obtain ⟨w, hw, hl, h⟩ := price q M he ⟨τ, b, hb, e⟩
  exact ⟨w, hw, hl, h τ b hb e⟩

end SectionConjecture.LogBound.TraceCharts.OverSpread
