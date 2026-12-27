import SectionConjecture.LogBound.TraceCharts.DiagramPrice
import SectionConjecture.LogBound.LocalSplitting.ReceiverPrice
import SectionConjecture.LogBound.LocalSplitting.ReceiverCompact

/-!
# The moving price over the common patch

Trmark 119–141 and trchoice 46–60. Use the same working compact
for the inverse chart and for the vertex prices. The input compact
is on the pair patch. Pull it back through the finite cover to keep
all the lifts, including when the compatible embedding varies.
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

open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback

variable {A : Type} [CommRing A] (m : Localization.Away C.P.d →+* A)
  {k₀ : Type} [Field k₀] [Algebra k₀ A] {σ₀ : k₀ →+* ℂ}
  {Y Z : Type} [Fintype Y]
  [Algebra (MvPolynomial Z k) (Cover m (C.P.Cover B.ring))]
  [Algebra.Etale (MvPolynomial Z k) (Cover m (C.P.Cover B.ring))]

local notation "R" => Cover m (C.P.Cover B.ring)
local notation "π" => RingHom.comp (fromCover m (C.P.Cover B.ring)) X.base

/-- The common rate and the route price are bounded before specifying
the point of the patch, the lift, its marked level or its embedding.
The coefficient hypothesis concerns just positive degrees on a
bounded family of centres. -/
theorem lit_common (hu : Function.Surjective u)
    {P : Set (Sol σ₀ A)} (hP : IsCompact P) (η : Z → Option Y)
    (ht : ∀ {T : Type} (f : T → R →+* MvPowerSeries Y qbar)
      (v : T → AbsoluteValue qbar ℝ),
      (∀ t c, ∃ b : qbar, f t (algebraMap (MvPolynomial Z k) R (MvPolynomial.C c)) =
        MvPowerSeries.C b) →
      (∀ t i, ∃ b : qbar, f t (coord k R i) =
        MvPowerSeries.C b + (η i).elim 0 MvPowerSeries.X) →
      (∀ a : R, ∃ B : ℝ, ∀ t, v t (MvPowerSeries.constantCoeff (f t a)) ≤ B) →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t j (d : Y →₀ ℕ), d ≠ 0 →
        v t (MvPowerSeries.coeff d (f t (π (W.u j)))) ≤ Real.exp (D * d.degree)) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ (K : ℝ) (F : Finset S.A) (D H : ℝ), 1 ≤ K ∧ 0 ≤ D ∧ 0 ≤ H ∧
    ∀ (q : R →+* qbar) (M : MarkedChart S), M.q = q.comp π →
      (∃ (τ : qbar →+* ℂ) (b : Sol σ₀ A), b ∈ P ∧
        (τ.comp q).comp (algebraMap A R) = b.toRingHom) →
      ∃ w : Ink W.Var, Emb.Budget w.s.val (K * routeCost r F M) ∧
        (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm V),
          (X.route j shear).Fit M ∧ ∀ γ : (X.route j shear).Markings M W,
            Lit w (X.route j shear) γ) ∧
        ∀ (τ : qbar →+* ℂ) (b : Sol σ₀ A), b ∈ P →
          (τ.comp q).comp (algebraMap A R) = b.toRingHom →
          w.s (Emb.ofCompleted none τ) ≤ D ∧
            ∀ l : Lift k q η, (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ H := by
  have := C.P.finite B.ring
  obtain ⟨T, tT, x, Q, hQ, hx, hmem⟩ := compact_family m (C.P.Cover B.ring) σ₀ hP
  let y (t : T) := (x t).comp (fromCover m (C.P.Cover B.ring))
  obtain ⟨H, hH, hs⟩ := Lift.uniform (k := k) W π x hQ hx η ht
  obtain ⟨K, F, D, hK, hD, hw⟩ := X.lit_family u hu y hQ (fun a => hx _)
  intro r
  refine ⟨K, F, D, H, hK, hD, hH, ?_⟩
  rintro q M he ⟨τ, b, hb, eq⟩
  have hc (τ : qbar →+* ℂ) (t : T) (h : τ.comp q = x t) :
      τ.comp M.q = (y t).comp X.base := by
    rw [he, ← RingHom.comp_assoc, h]
    rfl
  obtain ⟨t, -, ht⟩ := hmem _ _ hb eq
  have hfit {n : ℕ} {V : Type} (j : Fin (n + 1) → J) (shear : Fin (n + 1) → Equiv.Perm V) :=
    X.route_fit (y t) τ (hc τ t ht) j shear
  obtain ⟨w, -, hw', hl, ha⟩ := hw M (hfit _ _)
  refine ⟨w, hw', fun j shear => ⟨hfit j shear, hl j shear (hfit j shear)⟩, ?_⟩
  intro τ' b' hb' eq'
  obtain ⟨t', ht', he'⟩ := hmem _ _ hb' eq'
  exact ⟨ha τ' t' ht' (hc τ' t' he'), fun l => hs q l τ' t' ht' he'⟩

end SectionConjecture.LogBound.TraceCharts.OverSpread
