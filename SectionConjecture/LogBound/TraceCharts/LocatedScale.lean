import SectionConjecture.LogBound.TraceCharts.ArcScale
import SectionConjecture.LogBound.LocalSplitting.CorrectedDistance

/-!
# One time scale for comparison and the ordinary inverse chart

Trperiod 982–1013. Enlarge the comparison depth to control the
chosen list of ordinary functions. The time scale can be increased
to pay the new depth without changing the original price bounds.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.OverSpread

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts MovingGates Arith
open LocalSplitting Receiver
open Real (exp log)
open scoped Classical

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  {X : OverSpread S W C} {d : ℕ} {u : Fin (d + 1) → J}

/-- Once a positive separation radius has been chosen, a single
depth and time threshold work at all origin lifts and all levels. -/
theorem ArcScale.located [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {hc : S.c ∈ S.C.holes} {A Z : Type} [CommRing A] [Fintype Z]
    [Algebra (MvPolynomial Z k) A] [Algebra.Etale (MvPolynomial Z k) A]
    {π : S.A →+* A} {q : Sol C.P.zeroPoint (C.P.Cover B.ring) → A →+* k}
    {p : Nat.Primes} {ρ : ℝ} (h : X.ArcScale (Z := Z) u hc π q p ρ) (hρ : ρ < 1)
    {Y : Type} [Finite Y] (a : Y → A) {ε : ℝ} (hε : 0 < ε) :
  let t := X.route u (fun _ => Equiv.refl Unit)
  ∃ (K : ℝ) (F : Finset S.A) (D R r R₀ : ℝ) (c₀ : ℕ),
    1 ≤ K ∧ 0 ≤ D ∧ 0 ≤ R ∧ 0 ≤ r ∧ 0 ≤ R₀ ∧
    ∀ c : ℕ, c₀ ≤ c →
      exp (-(c * log p.val)) * (1 - ρ)⁻¹ ≤ exp (-R₀) / 2 ∧
      ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
        {G : Type} [Group G] [Fintype G]
        (T : Torsor S.C.B G) (hT : Reduces 2 T S.F₀),
        let M := X.levelAt χ x hc T hT
        ∃ w : Ink W.Var, Emb.Budget w.s.val (K * routeCost t F M) ∧
          (∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
            (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
          (∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ D) ∧
          ∀ l : Lift k (χ.comp (q x)) (some : Z → Option Z),
            Locates l a ε R₀ ∧
            ∃ (U : Control l.map (π ∘ W.u)) (V : Control (marked W ((χ.comp (q x)).comp π)) W.u),
            ∀ o : Emb qbar, (l.feasible W π).lowest o ≤ R ∧
              chartDepth W.Var (V.slope o) 0 ≤ r ∧ chartDepth Z (U.slope o) r ≤ R₀ ∧
              (o.base = some p → (l.feasible W π).lowest o + w.s o ≤ c * log p.val) := by
  intro t
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite (Sol C.P.zeroPoint (C.P.Cover B.ring)) :=
    Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  obtain ⟨K, F, D, R, r, R₀, c₀, hK, hD, hR, hr, hR₀, hl⟩ := h
  obtain ⟨R₁, h₁⟩ := exists_locating_depth (Z := Z) q a hε
  obtain ⟨c₁, ht⟩ := exists_time_scale p hρ (max R₀ R₁)
  refine ⟨K, F, D, R, r, max R₀ R₁, max c₀ c₁, hK, hD, hR, hr,
    hR₀.trans (le_max_left ..), fun c hcc => ?_⟩
  obtain ⟨hc₀, hc₁⟩ := max_le_iff.mp hcc
  refine ⟨ht c hc₁, ?_⟩
  intro χ x G _ _ T hT M
  obtain ⟨w, hw, hlit, ha, hf⟩ := (hl c hc₀).2 χ x T hT
  refine ⟨w, hw, hlit, ha, fun l => ⟨h₁ _ (le_max_right ..) χ x l, ?_⟩⟩
  obtain ⟨U, V, hv⟩ := hf l
  refine ⟨U, V, fun o => ?_⟩
  obtain ⟨hlow, hV, hU, hp⟩ := hv o
  exact ⟨hlow, hV, hU.trans (le_max_left ..), hp⟩

end SectionConjecture.LogBound.TraceCharts.OverSpread
