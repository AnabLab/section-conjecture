import SectionConjecture.LogBound.TraceCharts.LocatedScale
import SectionConjecture.LogBound.LocalSplitting.PairPatch

/-!
# Pricing the actual open pair chart

Trperiod 982–1013. On the translated cover the origin under addition
is the chosen point of the principal chart. Keep its whole fibre and
prepare the common depth for the list of ordinary generators.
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


attribute [local instance] PairPatch.ring PairPatch.alg

variable {Y : Type} [Finite Y] {v : Y → O.R} {ν : InverseChart.Parameters O.origin v}
    (P : PairPatch O C.P.d (v ∘ ν.index) ν.coord)

local notation "m" => P.plus.toRingHom
local notation "E" => C.P.Cover B.ring
local notation "Z" => ν.J ⊕ ν.J
local notation "A" => Pullback.Cover m E
local notation "args" => Sum.elim (P.left ∘ v ∘ ν.index) (P.right ∘ ν.coord)

omit [Finite Y] in
/-- The pair origin lifts the actual base point used to define the
fibre of the translated cover. -/
theorem pair_zero :
    P.atOrigin.toRingHom.comp m = C.P.zeroPoint := by
  refine IsLocalization.ringHom_ext (Submonoid.powers C.P.d) (RingHom.ext fun x => ?_)
  exact (P.zero x).trans
    (Division.Fractions.lift_apply C.P.d O.origin (isUnit_iff_ne_zero.mpr C.P.regular) x).symm

section Right

variable {I₀ : Type} [Fintype I₀] (w : I₀ → P.A)
local notation "mixed" => Sum.elim (P.left ∘ v ∘ ν.index) w
local notation "vars" => ν.J ⊕ I₀

/-- Price the same origin lifts with an independent right chart, for
example the centred functions from the ground perturbation. Only the
étaleness of the mixed chart enters the estimate. -/
theorem pair_scale_right [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (het : (MvPolynomial.aeval (R := k) mixed).toRingHom.Etale)
    (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes)
    {p : Nat.Primes} (hp : p.val ≠ 2) {ρ : ℝ} (hρ : ρ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let := Pullback.coordinates (k := k) m E mixed
    have := C.P.etale B.ring
    have := Pullback.cover_etale m E mixed het
    let π := (Pullback.fromCover m E).comp X.base
    let q (x : Sol C.P.zeroPoint E) :=
      ((Pullback.fibre m P.atOrigin (pair_zero (C := C) P)).symm x).toRingHom
    π (W.u 0) = 0 ∧ (∀ χ : k →+* qbar, ∀ x, (χ.comp (q x)).comp π = X.atLift χ x) ∧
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
            ∀ l : Lift k (χ.comp (q x)) (some : vars → Option vars),
              Locates l (fun i => algebraMap P.A A (P.left (v i))) ε R₀ ∧
              ∃ (U : Control l.map (π ∘ W.u)) (V : Control (marked W ((χ.comp (q x)).comp π)) W.u),
              ∀ o : Emb qbar, (l.feasible W π).lowest o ≤ R ∧
                chartDepth W.Var (V.slope o) 0 ≤ r ∧ chartDepth vars (U.slope o) r ≤ R₀ ∧
                (o.base = some p → (l.feasible W π).lowest o + w.s o ≤ c * log p.val) := by
  intro inst hE hA π q
  obtain ⟨hπ, hq, h⟩ := X.arc_scale u hu hc m mixed het P.atOrigin
    (pair_zero (C := C) P) hp hρ
  exact ⟨hπ, hq, h.located hρ (fun i => algebraMap P.A A (P.left (v i))) hε⟩

end Right

/-- The controls and the marking at the very same origin lift. -/
theorem pair_scale [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes)
    {p : Nat.Primes} (hp : p.val ≠ 2) {ρ : ℝ} (hρ : ρ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    let := Pullback.coordinates (k := k) m E args
    have := C.P.etale B.ring
    have := Pullback.cover_etale m E args P.etale
    let π := (Pullback.fromCover m E).comp X.base
    let q (x : Sol C.P.zeroPoint E) :=
      ((Pullback.fibre m P.atOrigin (pair_zero (C := C) P)).symm x).toRingHom
    π (W.u 0) = 0 ∧ (∀ χ : k →+* qbar, ∀ x, (χ.comp (q x)).comp π = X.atLift χ x) ∧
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
              Locates l (fun i => algebraMap P.A A (P.left (v i))) ε R₀ ∧
              ∃ (U : Control l.map (π ∘ W.u)) (V : Control (marked W ((χ.comp (q x)).comp π)) W.u),
              ∀ o : Emb qbar, (l.feasible W π).lowest o ≤ R ∧
                chartDepth W.Var (V.slope o) 0 ≤ r ∧ chartDepth Z (U.slope o) r ≤ R₀ ∧
                (o.base = some p → (l.feasible W π).lowest o + w.s o ≤ c * log p.val) := by
  exact pair_scale_right (X := X) (C := C) P (P.right ∘ ν.coord) P.etale hu hc hp hρ hε

end SectionConjecture.LogBound.TraceCharts.OverSpread
