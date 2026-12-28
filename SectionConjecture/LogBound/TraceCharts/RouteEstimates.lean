import SectionConjecture.LogBound.TraceCharts.ArcScale
import SectionConjecture.LogBound.TraceCharts.CommonAt

/-!
# Route estimates on both readings of a physical chart

Trmark 119–141, 465–483 and trperiod 982–1013. The compact is taken
on the ordinary pair chart. Only the internal reading has to lie over
the compact. At the origin all complex embeddings work and all places
above the designated prime are controlled at the same time.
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
  {A : Type} [CommRing A] [Algebra k A] (m : Localization.Away C.P.d →+* A)
  {k₀ : Type} [Field k₀] [Algebra k₀ A] {σ₀ : k₀ →+* ℂ}
  {Y Z : Type} [Fintype Y] [Fintype Z]

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Cover m N₁
local notation "π" => RingHom.comp (fromCover m N₁) X.base

/-- The bounds for both lists are chosen before increasing the level or
choosing the compatible embedding, the lifts, or the walk. -/
theorem route_estimates_of_dvd [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes)
    (a : Z → A) (he : (MvPolynomial.aeval (R := k) a).toRingHom.Etale)
    (p₀ : A →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
    {p : Nat.Primes} (hp : p.val ≠ 2) {ρ : ℝ} (hρ : ρ < 1)
    {P : Set (Sol σ₀ A)} (hP : IsCompact P) (η : Z → Option Y)
    (C₀ : ℕ) (hC : 0 < C₀) :
    let := coordinates (k := k) m N₁ a
    have := C.P.etale B.ring
    have := cover_etale m N₁ a he
    ∃ (D₀ K₀ : ℝ) (c₀ : ℕ), 0 ≤ D₀ ∧ 0 ≤ K₀ ∧
    ∀ c ≥ c₀, ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint N₁)
      {G₀ : Type} [Group G₀] [Fintype G₀] (F : Torsor S.C.B G₀) (hF : Reduces 2 F S.F₀)
      (e : ℕ+) (he₀ : Nat.card G₀ ∣ e.val) (_hd : ∃ a : ℕ, e.val ∣ C₀ * 2 ^ a)
      (q' : R₁ →+* qbar) (M' : MarkedChart S), M'.q = q'.comp π →
    ∀ τ : qbar →+* ℂ, (∃ b ∈ P, (τ.comp q').comp (algebraMap A R₁) = b.toRingHom) →
    let q := origin m p₀ χ ((fibre m p₀ hm).symm x)
    let M := (X.levelAt χ x hc F hF).withOrder e he₀
    ∃ w w' : Ink W.Var,
      (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm V)
        (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
      (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm V)
        (γ : (X.route j shear).Markings M' W), Lit w' (X.route j shear) γ) ∧
      w.s (Emb.ofCompleted none τ) ≤ D₀ ∧ w'.s (Emb.ofCompleted none τ) ≤ D₀ ∧
      (∀ l : Lift k q (some : Z → Option Z),
        (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ K₀ ∧
        ∀ o : Emb qbar, o.base = some p →
          (l.feasible W π).lowest o + w.s o ≤ c * Real.log p.val) ∧
      ∀ l : Lift k q' η, (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ K₀ := by
  intro inst hN het
  obtain ⟨-, -, h⟩ := X.arc_scale_of_dvd u hu hc m a he p₀ hm hp hρ C₀ hC
  obtain ⟨_, _, D, R, _, _, c₀, _, hD, hR, _, _, ha⟩ := h
  obtain ⟨_, _, D', R', _, _, _, hb⟩ := X.lit_common_at u m hu hP η
  refine ⟨max D D', max R R', c₀, hD.trans (le_max_left _ _), hR.trans (le_max_left _ _), ?_⟩
  intro c hcc χ x G₀ _ _ F hF e he₀ hd q' M' hM' τ hτ q M
  obtain ⟨w, _, hl, hw, hf⟩ := (ha c hcc).2 χ x F hF e he₀ hd
  obtain ⟨w', _, hl', hw', hf'⟩ := hb q' M' hM' τ hτ
  refine ⟨w, w', hl, fun j shear => (hl' j shear).2, (hw τ).trans (le_max_left _ _),
    hw'.trans (le_max_right _ _), fun l => ?_, fun l => (hf' l).trans (le_max_right _ _)⟩
  obtain ⟨_, _, hest⟩ := hf l
  exact ⟨(hest _).1.trans (le_max_left _ _), fun o => (hest o).2.2.2⟩

/-- The bounds for both lists are chosen before increasing the level or
choosing the compatible embedding, the lifts, or the walk. -/
theorem route_estimates [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes)
    (a : Z → A) (he : (MvPolynomial.aeval (R := k) a).toRingHom.Etale)
    (p₀ : A →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
    {p : Nat.Primes} (hp : p.val ≠ 2) {ρ : ℝ} (hρ : ρ < 1)
    {P : Set (Sol σ₀ A)} (hP : IsCompact P) (η : Z → Option Y) :
    let := coordinates (k := k) m N₁ a
    have := C.P.etale B.ring
    have := cover_etale m N₁ a he
    ∃ (D₀ K₀ : ℝ) (c₀ : ℕ), 0 ≤ D₀ ∧ 0 ≤ K₀ ∧
    ∀ c ≥ c₀, ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint N₁)
      {G₀ : Type} [Group G₀] [Fintype G₀] (F : Torsor S.C.B G₀) (hF : Reduces 2 F S.F₀)
      (q' : R₁ →+* qbar) (M' : MarkedChart S), M'.q = q'.comp π →
    ∀ τ : qbar →+* ℂ, (∃ b ∈ P, (τ.comp q').comp (algebraMap A R₁) = b.toRingHom) →
    let q := origin m p₀ χ ((fibre m p₀ hm).symm x)
    let M := X.levelAt χ x hc F hF
    ∃ w w' : Ink W.Var,
      (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm V)
        (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
      (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm V)
        (γ : (X.route j shear).Markings M' W), Lit w' (X.route j shear) γ) ∧
      w.s (Emb.ofCompleted none τ) ≤ D₀ ∧ w'.s (Emb.ofCompleted none τ) ≤ D₀ ∧
      (∀ l : Lift k q (some : Z → Option Z),
        (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ K₀ ∧
        ∀ o : Emb qbar, o.base = some p →
          (l.feasible W π).lowest o + w.s o ≤ c * Real.log p.val) ∧
      ∀ l : Lift k q' η, (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ K₀ := by
  intro inst hN het
  obtain ⟨D, R, c₀, hD, hR, h⟩ :=
    X.route_estimates_of_dvd u m hu hc a he p₀ hm hp hρ hP η (Nat.card S.G₀) Nat.card_pos
  refine ⟨D, R, c₀, hD, hR, ?_⟩
  intro c hcc χ x G₀ _ _ F hF
  let M := X.levelAt χ x hc F hF
  obtain ⟨i, hi⟩ := M.card_eq_mul_two_pow
  exact h c hcc χ x F hF M.e dvd_rfl ⟨i, dvd_of_eq hi⟩

end SectionConjecture.LogBound.TraceCharts.OverSpread
