import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Valuation rings from finite projective charts

Dominate the local ring of a special-fiber point by a valuation ring,
then pass from finitely many membership constraints to all of them.
These are the two compactness steps used for Pop–Stix, Theorem 26.
-/

namespace SectionConjecture.Standard

open Filter

/-- Membership equivalences between specified pairs can be imposed simultaneously
on a valuation subring if each finite set of first coordinates can be handled.
The prescribed inclusions and exclusions are kept throughout, as in the
compactness argument of Pop–Stix, Theorem 26 (arXiv:1111.1354, §5.1.2). -/
theorem exists_valuationSubring_of_finite_membership_constraints {M : Type*} [Field M]
    (A B : Set M) (D : Set (M × M))
    (h : ∀ S : Finset M, ∃ V : ValuationSubring M,
      (∀ a ∈ A, a ∈ V) ∧ (∀ b ∈ B, b ∉ V) ∧
        ∀ x ∈ S, ∀ y, (x, y) ∈ D → (y ∈ V ↔ x ∈ V)) :
    ∃ V : ValuationSubring M, (∀ a ∈ A, a ∈ V) ∧ (∀ b ∈ B, b ∉ V) ∧
      ∀ x y, (x, y) ∈ D → (y ∈ V ↔ x ∈ V) := by
  classical
  choose W hW using h
  let U := Ultrafilter.of (atTop : Filter (Finset M))
  have hU : (U : Filter (Finset M)) ≤ atTop := Ultrafilter.of_le _
  let V : ValuationSubring M :=
    { carrier := {x | ∀ᶠ S in (U : Filter (Finset M)), x ∈ W S}
      zero_mem' := Eventually.of_forall fun S ↦ (W S).zero_mem
      one_mem' := Eventually.of_forall fun S ↦ (W S).one_mem
      add_mem' := by
        intro x y hx hy
        filter_upwards [hx, hy] with S hxS hyS
        exact add_mem hxS hyS
      mul_mem' := by
        intro x y hx hy
        filter_upwards [hx, hy] with S hxS hyS
        exact mul_mem hxS hyS
      neg_mem' := by
        intro x hx
        filter_upwards [hx] with S hxS
        exact neg_mem hxS
      mem_or_inv_mem' := fun x ↦ Ultrafilter.eventually_or.mp
        (Eventually.of_forall fun S ↦ (W S).mem_or_inv_mem x) }
  refine ⟨V, ?_, ?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun S ↦ (hW S).1 a ha
  · intro b hb hV
    obtain ⟨S, hS⟩ := Eventually.exists hV
    exact (hW S).2.1 b hb hS
  · intro x y hxy
    have hx : ∀ᶠ S in (U : Filter (Finset M)), x ∈ S := hU (eventually_finset_mem_atTop x)
    exact eventually_congr (hx.mono fun S hxS ↦ (hW S).2.2 x hxS y hxy)

end SectionConjecture.Standard

namespace SectionConjecture.Standard

/-- Lift an affine chart point of a projective model to a valuation, in the
localization argument of Pop–Stix, arXiv:1111.1354v1, §5.1.2. The coordinates
nonvanishing at the point are exactly the coordinates of maximal value. -/
theorem exists_valuationSubring_of_projective_chart {M : Type*} [Field M]
    (A : Set M) (p : M) (D T : Finset M) (hp : p ≠ 0) (hT : T.Nonempty)
    (hTD : T ⊆ D) (hD : 0 ∉ D) :
    let R := Subring.closure (A ∪ {x | ∃ d ∈ D, ∃ t ∈ T, x = d / t})
    ∀ (I : Ideal R), I ≠ ⊤ → p ∈ Subtype.val '' (I : Set R) →
      (∀ d ∈ D, d ∉ T → ∀ t ∈ T, d / t ∈ Subtype.val '' (I : Set R)) →
      ∃ W : ValuationSubring M, (∀ a ∈ A, a ∈ W) ∧ p⁻¹ ∉ W ∧
        ∀ x ∈ D, x ∈ T ↔ ∀ d ∈ D, W.valuation d ≤ W.valuation x := by
  intro R I hI hpI hvan
  obtain ⟨W, hRW, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hpos {t : M} (ht : t ∈ T) : 0 < W.valuation t :=
    zero_lt_iff.mpr ((W.valuation.ne_zero_iff).mpr fun h => hD (h ▸ hTD ht))
  refine ⟨W, fun a ha => hRW (Subring.subset_closure (Or.inl ha)),
    (W.mem_nonunits_iff_or.mp (hIW hpI)).resolve_left hp, fun x hx => ?_⟩
  constructor
  · intro hxT d hd
    have hm : d / x ∈ W :=
      hRW (Subring.subset_closure (Or.inr ⟨d, hd, x, hxT, rfl⟩))
    have h := (W.valuation_le_one_iff _).mpr hm
    rw [map_div₀] at h
    simpa only [one_mul] using (div_le_iff₀ (hpos hxT)).mp h
  · intro hmax
    by_contra hxT
    obtain ⟨t, ht⟩ := hT
    have h := W.mem_nonunits_iff.mp (hIW (hvan x hx hxT t ht))
    rw [map_div₀] at h
    have hlt : W.valuation x < W.valuation t := by
      simpa only [one_mul] using (div_lt_iff₀ (hpos ht)).mp h
    exact hlt.not_ge (hmax t (hTD ht))

end SectionConjecture.Standard
