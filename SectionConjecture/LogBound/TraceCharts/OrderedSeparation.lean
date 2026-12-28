import SectionConjecture.LogBound.TraceCharts.DivisionScale

/-!
# Separating the translated centres at a common root order

Trperiod 982–1013. Increase the convergence depth once to cover
the two lists of functions and the receiver slope at the original
time threshold. The order can still vary at subsequent levels.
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

/-- Locate the ordinary coordinates and the extra functions together.
For the full translated cover use the pullbacks of `indicator` for
`b`. The strict bound feeds `Corrected.marks` at the same roots. -/
theorem OrderedArcScale.separate [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {hc : S.c ∈ S.C.holes} {A Z : Type} [CommRing A] [Fintype Z]
    [Algebra (MvPolynomial Z k) A] [Algebra.Etale (MvPolynomial Z k) A]
    {π : S.A →+* A} {q : Sol C.P.zeroPoint (C.P.Cover B.ring) → A →+* k}
    {p : Nat.Primes} {ρ : ℝ} {C₀ : ℕ} (h : X.OrderedArcScale (Z := Z) u hc π q p ρ C₀) (hρ : ρ < 1)
    {Y Γ : Type} [Finite Y] [Finite Γ] (a : Y → A) (b : Γ → A) {ε : ℝ} (hε : 0 < ε) :
  let t := X.route u (fun _ => Equiv.refl Unit)
  ∃ (K : ℝ) (F : Finset S.A) (D R r R₀ : ℝ) (c₀ : ℕ),
    1 ≤ K ∧ 0 ≤ D ∧ 0 ≤ R ∧ 0 ≤ r ∧ 0 ≤ R₀ ∧
    ∀ c : ℕ, c₀ ≤ c →
      exp (-(c * log p.val)) * (1 - ρ)⁻¹ ≤ exp (-R₀) / 2 ∧
      ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
        {G : Type} [Group G] [Fintype G]
        (T : Torsor S.C.B G) (hT : Reduces 2 T S.F₀)
        (e : ℕ+) (he : Nat.card G ∣ e.val) (_hd : ∃ a : ℕ, e.val ∣ C₀ * 2 ^ a),
        let M := (X.levelAt χ x hc T hT).withOrder e he
        ∃ w : Ink W.Var, Emb.Budget w.s.val (K * routeCost t F M) ∧
          (∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
            (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
          (∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ D) ∧
          ∀ l : Lift k (χ.comp (q x)) (some : Z → Option Z),
            Locates l a ε R₀ ∧ Locates l b (1 / 3) R₀ ∧
            ∃ (U : Control l.map (π ∘ W.u)) (V : Control (marked W ((χ.comp (q x)).comp π)) W.u),
            ∀ o : Emb qbar, (l.feasible W π).lowest o ≤ R ∧
              chartDepth W.Var (V.slope o) 0 ≤ r ∧ chartDepth Z (U.slope o) r ≤ R₀ ∧
              (o.base = some p → w.s o < r ∧
                (l.feasible W π).lowest o + w.s o ≤ c * log p.val) := by
  intro t
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite (Sol C.P.zeroPoint (C.P.Cover B.ring)) :=
    Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  obtain ⟨K, F, D, R, r, R₀, c₀, hK, hD, hR, hr, hR₀, hd⟩ := h
  obtain ⟨R₁, loc⟩ := exists_locating_depth (Z := Z) q (Sum.elim a b)
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 3))
  have hlog : 0 < log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  let d₀ := (c₀ : ℝ) * log p.val + 1
  have hpos : 0 ≤ d₀ := by unfold d₀; positivity
  let R₂ := max (R₀ + d₀) R₁
  obtain ⟨c₁, hc₁⟩ := exists_time_scale p hρ R₂
  refine ⟨K, F, D, R, r + d₀, R₂, max c₀ c₁, hK, hD, hR, add_nonneg hr hpos,
    (add_nonneg hR₀ hpos).trans (le_max_left ..), fun c hc => ?_⟩
  obtain ⟨hc₀, hc⟩ := max_le_iff.mp hc
  refine ⟨hc₁ c hc, ?_⟩
  intro χ x G' _ _ T hT e he hdiv M
  obtain ⟨w, hw, hl, ha, hf⟩ := (hd c₀ le_rfl).2 χ x T hT e he hdiv
  refine ⟨w, hw, hl, ha, fun l => ?_⟩
  obtain ⟨U, V, h⟩ := hf l
  obtain ⟨ha, hb⟩ := (loc R₂ (le_max_right ..) χ x l).both
  refine ⟨ha, hb, U, V, fun o => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h o
  refine ⟨h₁, h₂.trans (le_add_of_nonneg_right hpos), ?_, fun ho => ?_⟩
  · apply le_trans _ (le_max_left ..)
    unfold chartDepth at h₃ ⊢
    linarith only [h₃]
  · refine ⟨?_, (h₄ ho).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc₀) hlog.le)⟩
    unfold d₀
    linarith only [h₄ ho, (l.feasible W π).lowest.nonneg o, hr]

end SectionConjecture.LogBound.TraceCharts.OverSpread
