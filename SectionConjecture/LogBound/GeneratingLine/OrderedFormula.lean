import SectionConjecture.LogBound.GeneratingLine.ReferenceDivisor
import SectionConjecture.LogBound.GeneratingLine.OrderedAvoid
import SectionConjecture.LogBound.GeneratingLine.OrderedAt

/-!
Order the punctures after pulling the horizontal coordinates back to
the prescribed base. The distinguished point may be on the zero section
of a moving family. Only one principal open through that point is used.
-/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {R : Type} [CommRing R]
local notation "A" => MvPolynomial ι E
local notation "σ₀" => (algebraMap E ℂ)

/-- A finite free étale ordering on an open neighbourhood of the chosen
point, including a lift of the point and the exact equation of the holes. -/
structure Ordering (π : R →+* ℂ) (p : R[X]) where
  d : R
  keep : π d ≠ 0
  T : Type
  [ring : CommRing T]
  [nt : Nontrivial T]
  [alg : Algebra (Localization.Away d) T]
  [fin : Module.Finite (Localization.Away d) T]
  [free : Module.Free (Localization.Away d) T]
  [etale : Algebra.Etale (Localization.Away d) T]
  line : PuncturedLineData T
  cusp : line.cusp
  aux : line.aux = 1
  large : line.large
  unit : Tˣ
  equation : line.divisor = p.map ((algebraMap (Localization.Away d) T).comp
    (algebraMap R (Localization.Away d))) * C unit.val
  point : T →+* ℂ
  lies : point.comp ((algebraMap (Localization.Away d) T).comp
    (algebraMap R (Localization.Away d))) = π

attribute [instance] Ordering.ring Ordering.nt Ordering.alg Ordering.fin Ordering.free Ordering.etale

namespace Ordering
variable {π : R →+* ℂ} {p : R[X]} (o : Ordering π p)

def incl : R →+* o.T :=
  (algebraMap (Localization.Away o.d) o.T).comp (algebraMap R (Localization.Away o.d))

theorem avoids (s : o.T →+* ℂ) (z : ℂ) :
    (∀ a ∈ o.line.holes, z ≠ s a) ↔ (p.map (s.comp o.incl)).eval z ≠ 0 :=
  ordered_avoids p o.incl o.line o.unit o.equation s z

theorem invert {q : R[X]} (h : ∃ n : ℕ, q ∣ p ^ n) :
    IsUnit (q.eval₂ ((algebraMap o.T o.line.B).comp o.incl) o.line.w) :=
  ordered_unit p o.incl o.line o.unit o.equation h

end Ordering

/-- The reference degree is attained even after a horizontal base change.
Consequently no generic shrinking can remove the designated point. -/
theorem Formula.order_over [IsDomain R] (P : Formula c v) (l r : ι) (g : A)
    (face : ∃ h, g = MvPolynomial.X l * MvPolynomial.X r * h)
    (x : ι → ℂ) (xl : x l = 0) (xr : x r = 0)
    (hg : GoodHoles P (MvPolynomial.map σ₀ g) x)
    (f : A →+* R) (π : R →+* ℂ)
    (hπ : π.comp f = (MvPolynomial.aeval x).toRingHom) :
    ∃ d : E[X], d ∣ P.D ∧ (∃ n : ℕ, P.D ∣ d ^ n) ∧
      Nonempty (Ordering π ((P.holes l r g d).map f)) := by
  obtain ⟨d, hd, he, deg, large, sep, aux⟩ := P.holes_reference l r g face x xl xr hg
  let p := P.holes l r g d
  have hv : (p.map f).map π = p.map (MvPolynomial.aeval x).toRingHom := by
    rw [map_map, hπ]
  have hh : (p.map f).natDegree = p.natDegree :=
    le_antisymm natDegree_map_le (by rw [← deg]; exact hv ▸ natDegree_map_le)
  have hz : (p.map f).eval 0 = 0 := by
    have h := eval_map_apply (p := p) f 0
    rw [P.holes_zero, _root_.map_zero] at h
    exact h
  obtain ⟨s, hs, T, _, _, _, _, _, _, C₀, cusp, h₁, hl, u, eq⟩ :=
    ordered_at π (p.map f) (by rw [hv, deg, hh]) (by rw [hh]; exact large)
      (hv.symm ▸ sep) (by rw [hv]; exact aux) hz
  obtain ⟨t, ht⟩ := lift_ordered_at π hs T
  exact ⟨d, hd, he, ⟨⟨s, hs, T, C₀, cusp, h₁, hl, u, eq, t, ht⟩⟩⟩

/-- On each complex lift, the excluded points are exactly zero, the
fixed poles, and the pullback of the complement under the same formula. -/
theorem Formula.ordered_fibre (P : Formula c v) (l r : ι) (g : A)
    (face : ∃ h, g = MvPolynomial.X l * MvPolynomial.X r * h)
    (d : E[X]) (hd : d ∣ P.D) (he : ∃ n : ℕ, P.D ∣ d ^ n)
    {π : R →+* ℂ} (f : A →+* R) (o : Ordering π ((P.holes l r g d).map f))
    (s : o.T →+* ℂ) (b : ι → ℂ)
    (hs : (s.comp o.incl).comp f = (MvPolynomial.aeval b).toRingHom) (w : ℂ) :
    (∀ a ∈ o.line.holes, w ≠ s a) ↔
      w ≠ 0 ∧ aeval w P.D ≠ 0 ∧
      MvPolynomial.eval (P.atPoint (Formula.onFace l r b) w) (MvPolynomial.map σ₀ g) ≠ 0 := by
  rw [o.avoids, map_map, hs]
  exact P.holes_iff l r g face d hd he b w

/-- Choose the generating line and order its punctures on one neighbourhood
of the prescribed horizontal point. The same line is used for all loops. -/
theorem ordered_formula [IsDomain R] (dense : DenseRange (algebraMap E ℂ))
    (c v : ι → E) (K : Set (ι → ℂ)) (hK : IsCompact K)
    (x : ι → ℂ) (l r : ι) (hlr : l ≠ r)
    (xl : x l = 0) (xr : x r = 0) (vl : v l = 1) (vr : v r = 1)
    (p : MvPolynomial ι E) (face : MvPolynomial.aeval x p ≠ 0)
    (aux : chartOpen l r p (σ₀ ∘ c))
    {J : Type} [Finite J] (γ : J → Path (σ₀ ∘ c) (σ₀ ∘ c)) (δ : ℝ) (hδ : 0 < δ)
    (f : A →+* R) (π : R →+* ℂ) (hπ : π.comp f = (MvPolynomial.aeval x).toRingHom) :
    ∃ (P : Formula c v) (g : A) (d : E[X]) (o : Ordering π ((P.holes l r g d).map f)),
      Shadows P K γ δ ∧ GoodHoles P (MvPolynomial.map σ₀ g) x ∧
      d ∣ P.D ∧ (∃ n : ℕ, P.D ∣ d ^ n) ∧
      (∃ h, g = MvPolynomial.X l * MvPolynomial.X r * h) ∧
      (∀ y, MvPolynomial.eval y (MvPolynomial.map σ₀ g) ≠ 0 ↔ chartOpen l r p y) ∧
      ∀ (s : o.T →+* ℂ) (b : ι → ℂ),
        (s.comp o.incl).comp f = (MvPolynomial.aeval b).toRingHom →
        ∀ w : ℂ, (∀ a ∈ o.line.holes, w ≠ s a) ↔
          w ≠ 0 ∧ aeval w P.D ≠ 0 ∧ chartOpen l r p (P.atPoint (Formula.onFace l r b) w) := by
  obtain ⟨P, g, hP, hg, hface, hopen⟩ :=
    ground_formula dense c v K hK x l r hlr xl xr vl vr p face aux γ δ hδ
  obtain ⟨d, hd, he, ⟨o⟩⟩ := P.order_over l r g hface x xl xr hg f π hπ
  refine ⟨P, g, d, o, hP, hg, hd, he, hface, hopen, fun s b hs w => ?_⟩
  rw [P.ordered_fibre l r g hface d hd he f o s b hs, hopen]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
