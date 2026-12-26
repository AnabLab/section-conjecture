import SectionConjecture.LogBound.LegendreBlock.Holes
import SectionConjecture.LogBound.MarkedCharts.LineModel

/-!
# Descent of the coordinates along with the holes

The first moving hole h satisfies (2-y)h = 2. It is a unit by
separation from the cusp. Consequently any subring carrying the
punctured line also carries y = 2 - 2/h.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Holes

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open MarkedCharts Polynomial

variable {I A R : Type} [CommRing A] [CommRing R]
    {C : PuncturedLineData R} {y : I → R} (d : Holes C y)

include d in
theorem descend (P : PuncturedLineData A) (f : A →+* R) (inj : Function.Injective f)
    (aux : f P.aux = C.aux) (holes : f '' (P.holes : Set A) = C.holes) :
    ∃ z : I → A, (∀ i, f (z i) = y i) ∧ Holes P z := by
  have up {a : A} (ha : f a ∈ C.holes) : a ∈ P.holes := by
    have : f a ∈ f '' (P.holes : Set A) := by rw [holes]; exact ha
    obtain ⟨b,hb,eq⟩ := this
    exact inj eq ▸ hb
  have down {b : R} (hb : b ∈ C.holes) : ∃ a ∈ P.holes, f a = b := by
    change b ∈ f '' (P.holes : Set A)
    rw [holes]
    exact hb
  have zero : (0 : A) ∈ P.holes := up (by rw [map_zero]; exact d.cusp)
  have raw (i : I) : ∃ a, f a = y i := by
    obtain ⟨b,hb,_,_,e⟩ := d.moving i 1 (.inl rfl)
    obtain ⟨a,ha,rfl⟩ := down hb
    rw [Nat.cast_one, one_mul] at e
    have ne : a ≠ 0 := by
      intro h
      apply d.two
      rw [← e, h, map_zero, mul_zero]
    have hu : IsUnit a := by simpa using P.sep a ha 0 zero ne
    obtain ⟨u,hu⟩ := hu
    have h : 2 * f (↑u⁻¹) = 2 - y i := by
      nth_rw 1 [← e]
      rw [mul_assoc, ← map_mul, ← hu, Units.mul_inv, map_one, mul_one]
    exact ⟨2 - 2 * ↑u⁻¹, by rw [map_sub, map_mul, map_ofNat, h, sub_sub_cancel]⟩
  choose z hz using raw
  refine ⟨z,hz,inj (aux.trans (d.aux.trans (map_one f).symm)),zero,
    up (by rw [map_ofNat]; exact d.pos), up (by rw [map_neg,map_ofNat]; exact d.neg),
    fun e => d.two (by simpa only [map_ofNat,map_zero] using congrArg f e), ?_⟩
  intro i j hj
  obtain ⟨b,hb,hp,hn,e⟩ := d.moving i j hj
  obtain ⟨a,ha,rfl⟩ := down hb
  refine ⟨a,ha,fun h => hp (by rw [h,map_ofNat]),fun h => hn (by rw [h,map_neg,map_ofNat]),?_⟩
  apply inj
  rw [map_mul, map_sub, map_mul, map_ofNat, map_natCast, hz]
  exact e

/-- Apply descent on the very model used for the marked vertices. -/
theorem on_model {k E J : Type} [Field k] [CharZero k] [CommRing E] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R} {q : R →+* E} {w : J → E}
    (M : LineModel f p q C 0 w) (d : Holes C y) :
    M.cusp = 0 ∧ ∃ z : I → M.D.R, (∀ i, M.D.incl (z i) = y i) ∧ Holes M.line z :=
  ⟨M.D.inj (M.cusp_eq.trans (map_zero M.D.incl).symm),
    d.descend M.line M.D.incl M.D.inj M.aux_eq M.holes_eq⟩

end
end SectionConjecture.LogBound.LegendreBlock.Holes
