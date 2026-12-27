import SectionConjecture.LogBound.LegendreBlock.Common
import SectionConjecture.LogBound.LegendreBlock.RegularFibre

/-!
# The actual punctures at c = 1/2

Besides the cusp and ±2, remove the sections 2/(2-jy) for j = 1,2,3.
Use equations in the base ring, so the statement survives restriction
to an arbitrary complex point. Separation of the sections already
prevents collisions of the two triples in the reciprocal coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

variable {R I : Type} [CommRing R]

/-- The sections needed for these blocks may be part of a larger list. -/
structure Holes (C : PuncturedLineData R) (y : I → R) : Prop where
  aux : C.aux = 1
  cusp : C.cusp
  pos : 2 ∈ C.holes
  neg : -2 ∈ C.holes
  two : (2 : R) ≠ 0
  moving (i : I) (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 3) :
    ∃ h ∈ C.holes, h ≠ 2 ∧ h ≠ -2 ∧ (2 - j * y i) * h = 2

namespace Holes

variable {C : PuncturedLineData R} {y : I → R} (d : Holes C y)

include d

theorem large : C.large :=
  Finset.one_lt_card.mpr ⟨2, d.pos, 0, d.cusp, d.two⟩

theorem yz (f : R →+* ℂ) (i : I) : f (y i) ≠ 0 := by
  obtain ⟨h,hh,_,_,e⟩ := d.moving i 1 (.inl rfl)
  have cl := ((C.clear h hh).map f).ne_zero
  rw [map_sub, d.aux, map_one, sub_ne_zero] at cl
  intro hy
  have m := congrArg f e
  push_cast at m
  simp only [map_mul, map_sub, map_ofNat, hy, mul_zero, sub_zero] at m
  exact cl (mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num) ((mul_one _).trans m.symm))

/-- Every moving puncture in the reciprocal coordinate has a hole
on the original line, separated from both constant sections. -/
theorem removed (f : R →+* ℂ) (i : I) {r : ℂ} (hr : r ∈ punctures 2 (f (y i))) :
    ∃ h : ↥C.holes, f h ≠ 2 ∧ f h ≠ -2 ∧ r * f h = 2 := by
  have p : ∃ j : ℕ, (j = 1 ∨ j = 2 ∨ j = 3) ∧ r = 2 - j * f (y i) := by
    rw [triple (d.yz f i)] at hr
    rcases hr with h|h|h
    · exact ⟨2,.inr (.inl rfl), by rw [h]; norm_num⟩
    · exact ⟨1,.inl rfl, by rw [h]; push_cast; ring⟩
    · exact ⟨3,.inr (.inr rfl), by rw [show r = 2 + (-1 - 2) * f (y i) from h]; push_cast; ring⟩
  obtain ⟨j,hj,rfl⟩ := p
  obtain ⟨h,hh,hp,hn,e⟩ := d.moving i j hj
  refine ⟨⟨h,hh⟩, ?_, ?_, ?_⟩
  · simpa only [map_sub, map_ofNat, sub_ne_zero] using ((C.sep h hh 2 d.pos hp).map f).ne_zero
  · simpa only [map_sub, map_neg, map_ofNat, sub_ne_zero] using
      ((C.sep h hh (-2) d.neg hn).map f).ne_zero
  · simpa only [map_mul, map_sub, map_ofNat, map_natCast] using congrArg f e

theorem apart (f : R →+* ℂ) (i : I) :
    Disjoint (punctures 2 (f (y i))) (punctures 2 1) := by
  refine Set.disjoint_left.mpr fun r hr hs => ?_
  obtain ⟨h,hp,hn,e⟩ := d.removed f i hr
  change inverseCoord 2 1 r = 0 ∨ inverseCoord 2 1 r ^ 2 = 1 at hs
  rw [inverseCoord_one, sq_eq_one_iff] at hs
  rcases hs with h0|h1|h1
  · norm_num [h0] at e
  · exact hp (by simpa [h1] using e)
  · exact hn (by rw [h1, neg_one_mul] at e; exact neg_eq_iff_eq_neg.mp e)

omit d in
private theorem reciprocal (E : IntermediateField ℚ ℂ) : (((2 : E)⁻¹ : E) : ℂ)⁻¹ = 2 := by
  rw [IntermediateField.coe_inv, inv_inv]
  exact map_ofNat E.subtype 2

theorem common (E : IntermediateField ℚ ℂ) : Common C ((2 : E)⁻¹) y where
  aux := d.aux
  cusp := d.cusp
  large := d.large
  apart f i := by simpa only [reciprocal E] using d.apart f i
  regular f i w hw := by
    have hw0 : w ≠ 0 := by simpa using hw ⟨0, d.cusp⟩
    have hw2 : w ≠ 2 := by simpa only [map_ofNat] using hw ⟨2, d.pos⟩
    have hwm : w ≠ -2 := by simpa only [map_neg, map_ofNat] using hw ⟨-2, d.neg⟩
    have two : (2 : ℂ) ≠ 0 := by norm_num
    have h : 2 / w ∉ Pair.domain ((2 : E)⁻¹) (f (y i)) := by
      simp only [Pair.domain, reciprocal E]
      rintro (hm|hc)
      · obtain ⟨h,_,_,eq⟩ := d.removed f i hm
        apply hw h
        rw [div_mul_eq_mul_div, div_eq_iff hw0] at eq
        exact (mul_left_cancel₀ two eq).symm
      · change inverseCoord 2 1 (2/w) = 0 ∨ inverseCoord 2 1 (2/w) ^ 2 = 1 at hc
        rw [inverseCoord_one, sq_eq_one_iff] at hc
        rcases hc with e|e|e
        · exact div_ne_zero two hw0 e
        · exact hw2 (by simpa using ((div_eq_iff hw0).mp e).symm)
        · exact hwm (by rw [div_eq_iff hw0, neg_one_mul] at e; exact neg_eq_iff_eq_neg.mp e.symm)
    simpa only [reciprocal E, div_div_cancel₀ two] using Pair.legal
      (c := (2 : E)⁻¹) (by norm_num) (d.yz f i) h

end Holes
end
end SectionConjecture.LogBound.LegendreBlock
