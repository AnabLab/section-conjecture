import SectionConjecture.LogBound.TraceCharts.ArcPrice
import SectionConjecture.LogBound.LocalSplitting.ConjugatePrice
import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback
import SectionConjecture.LogBound.LocalSplitting.ArcMajorant

/-!
# A uniform time scale on the pair chart

Trperiod 982–1013 and trchoice 46–60. The maximum of the two required
time scales works across all embeddings of the ground field.
One pays for the chart and the route at the reserved prime. The other
ensures convergence on both chart rings.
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
  (X : OverSpread S W C) {d : ℕ} (u : Fin (d + 1) → J)

/-- Simultaneous price and depth bounds above a family of origin lifts.
The chosen time scale may be increased after the estimates are fixed. -/
def ArcScale (hc : S.c ∈ S.C.holes)
    {A Z : Type} [CommRing A] [Fintype Z]
    [Algebra (MvPolynomial Z k) A] [Algebra.Etale (MvPolynomial Z k) A]
    (π : S.A →+* A) (q : Sol C.P.zeroPoint (C.P.Cover B.ring) → A →+* k)
    (p : Nat.Primes) (ρ : ℝ) : Prop :=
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
            ∃ (U : Control l.map (π ∘ W.u)) (V : Control (marked W ((χ.comp (q x)).comp π)) W.u),
            ∀ o : Emb qbar, (l.feasible W π).lowest o ≤ R ∧
              chartDepth W.Var (V.slope o) 0 ≤ r ∧ chartDepth Z (U.slope o) r ≤ R₀ ∧
              (o.base = some p → (l.feasible W π).lowest o + w.s o ≤ c * log p.val)

private theorem arc_scale_of_centres [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hu : Function.Surjective u)
    (hc : S.c ∈ S.C.holes)
    {A Z : Type} [CommRing A] [Fintype Z]
    [Algebra (MvPolynomial Z k) A] [Algebra.Etale (MvPolynomial Z k) A]
    (π : S.A →+* A) (q : Sol C.P.zeroPoint (C.P.Cover B.ring) → A →+* k)
    {p : Nat.Primes} (hp : p.val ≠ 2) {ρ : ℝ} (hρ : ρ < 1) :
    X.ArcScale (Z := Z) u hc π q p ρ := by
  unfold ArcScale
  intro t
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite (Sol C.P.zeroPoint (C.P.Cover B.ring)) :=
    Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  obtain ⟨K, F, D, hK, hD, hw⟩ := X.lit_arc_all u hu hc
  obtain ⟨R, r, R₀, hR, hr, hR₀, hl⟩ := Lift.finite_embeddings (k := k) W π q (some : Z → Option Z)
  obtain ⟨c₁, h₁⟩ := exists_time_scale p hρ R₀
  obtain ⟨c₂, h₂⟩ := exists_nat_gt ((R + D) / log p.val)
  refine ⟨K, F, D, R, r, R₀, max c₁ c₂, hK, hD, hR, hr, hR₀, fun c h => ?_⟩
  obtain ⟨h₁c, h₂c⟩ := max_le_iff.mp h
  refine ⟨h₁ c h₁c, ?_⟩
  intro χ x G _ _ T hT M
  obtain ⟨w, hb, ht, ha, hpw⟩ := hw χ x T hT
  refine ⟨w, hb, ht, ha, fun l => ?_⟩
  obtain ⟨U, V, hv⟩ := hl χ x l
  refine ⟨U, V, fun o => ?_⟩
  obtain ⟨hU, hV, hR'⟩ := hv o
  refine ⟨hU, hV, hR', fun ho => (add_le_add hU (hpw p hp o ho)).trans ?_⟩
  have hlog : 0 < log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  exact ((div_lt_iff₀ hlog).mp (h₂.trans_le (Nat.cast_le.mpr h₂c))).le

/-- The time scale works for every lift of the origin and every level
torsor. All prices and depth tests are for the same pulled back point. -/
theorem arc_scale [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes)
    {A Z : Type} [CommRing A] [Algebra k A] [Fintype Z]
    (m : Localization.Away C.P.d →+* A) (a : Z → A)
    (he : (MvPolynomial.aeval (R := k) a).toRingHom.Etale)
    (p₀ : A →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
    {p : Nat.Primes} (hp : p.val ≠ 2) {ρ : ℝ} (hρ : ρ < 1) :
    let E := C.P.Cover B.ring
    let := Pullback.coordinates (k := k) m E a
    have := C.P.etale B.ring
    have := Pullback.cover_etale m E a he
    let π := (Pullback.fromCover m E).comp X.base
    let q (x : Sol C.P.zeroPoint E) := ((Pullback.fibre m p₀ hm).symm x).toRingHom
    π (W.u 0) = 0 ∧ (∀ χ : k →+* qbar, ∀ x, (χ.comp (q x)).comp π = X.atLift χ x) ∧
      X.ArcScale (Z := Z) u hc π q p ρ := by
  intro E inst hE hA π q
  exact ⟨Pullback.sigma m W X.base X.base_sigma, fun χ => Pullback.origin_comp m p₀ χ X.base hm,
    X.arc_scale_of_centres (Z := Z) u hu hc π q hp hρ⟩

end SectionConjecture.LogBound.TraceCharts.OverSpread
