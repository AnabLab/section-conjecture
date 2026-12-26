import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift
import Mathlib.Algebra.Ring.GeomSum

/-!
# The normalized root in the two Legendre pullbacks

The nonlinear term of the second pullback is an étale unit germ
equal to one at the origin. Its chosen root is unique and preserved
under every coefficient map, including conjugation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PowerSeries

variable {R : Type} [CommRing R] {m : ℕ}

private theorem eq_root (hm : IsUnit (m : R)) {u v : R⟦X⟧}
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (he : u ^ m = v ^ m) : u = v := by
  have h : IsUnit (∑ i ∈ Finset.range m, u ^ i * v ^ (m - 1 - i)) := by
    rw [isUnit_iff_constantCoeff]
    simpa [map_sum, hu, hv] using hm
  apply sub_eq_zero.mp
  apply h.mul_left_cancel
  rw [mul_zero, geom_sum₂_mul, he, sub_self]

/-- The unique m-th root of a series with constant term one, in
the branch with constant term one. -/
theorem root_one (hm : m ≠ 0) (hi : IsUnit (m : R)) {d : R⟦X⟧}
    (h : constantCoeff d = 1) :
    ∃! u : R⟦X⟧, constantCoeff u = 1 ∧ u ^ m = d := by
  let P : EtRoot R⟦X⟧ := ⟨m, hm, d, isUnit_iff_constantCoeff.mpr (h ▸ isUnit_one),
    isUnit_iff_constantCoeff.mpr (by simpa using hi)⟩
  let y := P.lift constantCoeff 1 (by change (1 : R) ^ m = constantCoeff d; rw [one_pow, h])
  let s := Curves.Taylor.lift (RingHom.id R⟦X⟧) y.toRingHom (fun a => (y.commutes a).symm)
  have hc : constantCoeff (s P.root) = 1 := (Curves.Taylor.constantCoeff_lift _ _ _ _).trans
    (P.lift_root _ _ _)
  have hp : s P.root ^ m = d := by
    change s P.root ^ P.n = P.t
    rw [← map_pow, P.root_pow, show s (algebraMap _ _ P.t) = P.t from
      Curves.Taylor.lift_algebraMap _ _ _ _]
  exact ⟨s P.root, ⟨hc, hp⟩, fun u hu => eq_root hi hu.1 hc (hu.2.trans hp.symm)⟩

/-- The Möbius denominator in the common root coordinate s. -/
def denominator (y : R) (m : ℕ) : R⟦X⟧ := 1 + C (y - 1) * X ^ m

theorem mobius_root (hm : m ≠ 0) (hi : IsUnit (m : R)) (y : R) :
    ∃! u : R⟦X⟧, constantCoeff u = 1 ∧ u ^ m * denominator y m = 1 := by
  have hc : constantCoeff (denominator y m) = 1 := by simp [denominator, zero_pow hm]
  let d := (isUnit_iff_constantCoeff.mpr (hc ▸ isUnit_one) : IsUnit (denominator y m)).unit
  have hd : constantCoeff (↑(d⁻¹) : R⟦X⟧) = 1 := by
    have h := congrArg (constantCoeff (R := R)) d.inv_val
    rw [map_mul, show constantCoeff d.val = 1 from hc, mul_one, map_one] at h
    exact h
  obtain ⟨u, ⟨hu, he⟩, _⟩ := root_one hm hi hd
  have h : u ^ m * denominator y m = 1 := by rw [he]; exact d.inv_val
  exact ⟨u, ⟨hu, h⟩, fun v hv =>
    eq_root hi hv.1 hu (d.isUnit.mul_right_cancel (hv.2.trans h.symm))⟩

/-- The normalized choice commutes with coefficient maps. -/
theorem map_mobius_root {S : Type} [CommRing S] (f : R →+* S) (hm : m ≠ 0)
    (hi : IsUnit (m : R)) {y : R} {u : R⟦X⟧} {v : S⟦X⟧}
    (hu : constantCoeff u = 1 ∧ u ^ m * denominator y m = 1)
    (hv : constantCoeff v = 1 ∧ v ^ m * denominator (f y) m = 1) :
    PowerSeries.map f u = v := by
  apply (mobius_root hm (by simpa using hi.map f) (f y)).unique _ hv
  constructor
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hu.1, map_one]
  · simpa [denominator] using congrArg (PowerSeries.map f) hu.2

/-- The two expressions for the Legendre coordinate agree exactly,
including the common multiplier c. The source root variable is X. -/
theorem mobius_pull (c y β : R) (hβ : β ^ m = y) {u : R⟦X⟧}
    (hu : u ^ m * denominator y m = 1) :
    C c * (C β * X * u) ^ m * denominator y m = C (c * y) * X ^ m := by
  rw [mul_pow, mul_pow, ← map_pow, hβ, map_mul, mul_assoc, mul_assoc,
    hu, mul_one, mul_assoc]

end SectionConjecture.LogBound.KummerPanel
