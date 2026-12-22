import SectionConjecture.LogBound.Kummer.FieldIndex
import SectionConjecture.LogBound.Kummer.Row

/-!
# Fixed-field hypotheses for Proposition 11.1 (`prop:kummer2`)

The homothety and rational endomorphism assertions concern the
original number field only. In particular there is no hypothesis
on the rate of growth of any integral index.
-/

open SAV Module

namespace SectionConjecture.LogBound.Kummer

open Two

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K] {A : AbVar F}

/-- Change only the group, preserving the integral lattice. -/
def Order.overField (E : Order (absolute (K := K) A)) (L : IntermediateField F K) :
    Order (action A L) where
  lattice := E.lattice
  defined f hf g x := E.defined f hf g.val x

/-- The rational hypotheses over the fixed field of definition. -/
structure FixedImage (E : Order (absolute (K := K) A)) : Prop where
  rational : RationalControl (rep (absolute A)) (imageOrder E.lattice)
  scalar : ∃ b, Homothety (rep (absolute (K := K) A)) b

variable [CharZero F] [IsAlgClosed K]

/-- Both losses are affine functions of the exponent t bounding the
index. The three constants are chosen once for the fixed target. -/
theorem FixedImage.estimates {E : Order (absolute (K := K) A)} (h : FixedImage E) :
    ∃ b c D : ℕ, ∀ (L : IntermediateField F K) (t : ℕ),
      PowerIndex (rep (absolute A)) (rep (action A L)) t →
      Scalars (action A L) (b + t) ∧ ∀ P, (∀ g, action A L g P = P) →
        (E.overField L).RowBound P (c + t * D) := by
  obtain ⟨r, hr⟩ := AV.tate_card A K 2
  obtain ⟨hf, hfree, hfin, _⟩ := of_card hr
  obtain ⟨b, hb⟩ := h.scalar
  obtain ⟨c, hc⟩ := h.rational.integralAverage
  refine ⟨b, c, 3 * finrank ℤ_[2] (T (A.Point K)), fun L t ht =>
    ⟨ht.scalars hf hb, fun P hp => ?_⟩⟩
  exact IntegralAverage.rows (E := E.overField L) hc ht hf hp

end
end SectionConjecture.LogBound.Kummer
