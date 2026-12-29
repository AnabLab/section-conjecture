import SectionConjecture.LogBound.MovingGates.ChartInputs
import SectionConjecture.LogBound.MovingGates.ChartArc

/-!
# The designated series of the physical arc, with the centre removed

Trperiod 779–848 and 982–1013. Use the digit rule and chart of the tape
itself. At each finite place over p the initial scaling allows a zero
time slope. The estimate elsewhere is uniform in the targets and in the
choice of designated slot.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open MarkedCharts
open CompositeHeights (Airy)

namespace Radial.Ground.Rule

open scoped Classical

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {A L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a A L) (y : D → Small φ v U.t b)

/-- The actual series of one tape slot, less its value at the origin. -/
def increment (i : V) (m : ℕ) : qbar :=
  φ (PowerSeries.coeff m (U.arc w c P y i - PowerSeries.C (P.center i)))

theorem increment_eq (i : V) :
    U.increment w c P y i = coeff p c
      (grouped (lifted φ (w i) (P.coeff i)) (φ ∘ U.d) (U.digits ∘ y)) := by
  funext m
  rw [increment, ← PowerSeries.coeff_map, map_sub, arc, coordinate_map, PowerSeries.map_C,
    add_sub_cancel_left, series, PowerSeries.coeff_mk]

theorem increment_zero (i : V) : U.increment w c P y i 0 = 0 := by
  rw [increment_eq, coeff_zero]

theorem increment_mem {E : IntermediateField ℚ qbar} (hE : ∀ x, φ x ∈ E) (i : V) (m : ℕ) :
    U.increment w c P y i m ∈ E := hE _

/-- The archimedean rate before the scale factor, common to all slots. -/
def rate (D : Type) [Fintype D] (L : ℝ) : ℝ :=
  Real.log (Fintype.card D) + (L + 1) + U.D + 1

theorem rate_nonneg (D : Type) [Fintype D] (hL : 0 ≤ L) : 0 ≤ U.rate D L := by
  have := U.nonneg
  unfold rate
  positivity

variable {J : Type} [Fintype J] (e : J → ℕ+) (t r : J) (n : ℕ)

theorem input {d : Axes J} {E : IntermediateField ℚ qbar}
    (hE : ∀ x, φ x ∈ E) (ht : t ∈ d.free) (hr : r ∈ d.free) (i : V) :
    d.Input E (Axes.corrected e t r n (U.increment w c P y i)) :=
  Axes.input_corrected e ht hr n (U.increment_mem w c P y hE i) (U.increment_zero w c P y i)

theorem argument {X : Type} (I : Type) [Fintype I] (s : Subst X J qbar)
    (q : Ink X) (C : Airy qbar) (T : Option Nat.Primes → Finset J)
    (hL : 0 ≤ L) (ht : t ∈ s.new) (hr : r ∈ s.new) (he : ∀ l, r ∉ T l)
    (hp : ∀ l, t ∈ T l → l = some p)
    (hsmall : ∀ o : Emb qbar, o.base = some p → C o + q.s o ≤ c * Real.log p.val)
    (i : V) :
    s.Argument I q C (slope p c (U.rate_nonneg D hL) n) n T e (Function.Embedding.refl J)
      (Axes.corrected e t r n (U.increment w c P y i)) := by
  have hg := grouped_bound _ (φ ∘ U.d) (U.digits ∘ y) (by positivity : 0 ≤ L + 1)
    U.nonneg (lifted_bound φ (w i) (P.growth i)) U.bound n
  have h := Radial.argument p c (U.rate_nonneg D hL) n I q C s T e
    (Function.Embedding.refl J) t r hg ht hr he hp hsmall
  rw [increment_eq]
  rwa [rename_refl] at h

/-- At a corrected point one recovers exactly the designated coordinate,
less its value at the origin. The additive error may vanish. -/
theorem eval_corrected {K : Type} [NormedField K] [CompleteSpace K]
    (σ : qbar →+* K) (z : J → K) (i : V) (θ x : K) (ht : z t ^ (e t : ℕ) = θ)
    (hr : z r ^ (e r : ℕ) =
      x - (PowerSeries.trunc (n + 1) (U.arc w c P y i)).eval₂ (σ.comp φ) θ) :
    eval σ z (Axes.corrected e t r n (U.increment w c P y i)) =
      x - σ (φ (P.center i)) := by
  have h := eval_arc (Function.Embedding.refl J) σ z t r (e t) (e r) n
    (U.increment w c P y i) ht hr
  rw [rename_refl] at h
  rw [Axes.corrected, h]
  simp only [increment, map_sub, PowerSeries.trunc_apply, Nat.Ico_zero_eq_range,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, RingHom.comp_apply,
    sub_mul, Finset.sum_sub_distrib, PowerSeries.coeff_C]
  simp [apply_ite φ, apply_ite σ, ite_mul]

end Radial.Ground.Rule
end SectionConjecture.LogBound.MovingGates
