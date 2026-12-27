import SectionConjecture.LogBound.TorusLevels.MatchedGates

/-!
# Prescribed and shared roots of the two H lists

Proof-InternalSpecialization §1 and trperiod 935–943. The receiver chooses
the specified roots on the time and error axes. On the remaining axes it
uses the common tuple with rotation one.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.HLeaves

variable {p : ℕ} [Fact p.Prime] {m n d : ℕ} [NeZero n] [NeZero d]
  {wit : SuccessWitness p m} {C A : RowFamily m} (H : HLeaves wit C A n d)

/-- The alignment needed by `HLeaves.hV_at_forward`, from the shared
sampling and cusp axes of the issued rows and the three equalities of
`FiveData.receiver_at_roots` with rotation one. -/
theorem atRoots_of_prescribed (y : A.L → ℂ_[p]) (z : C.L → ℂ_[p])
    (s c : wit.R.B) (hne : s ≠ c)
    (hs : H.ψb s = H.js) (hc : H.ψb c = H.jc)
    (hs' : H.ψa (.inr s) = H.js') (hc' : H.ψa (.inr c) = H.jc')
    (hseed : H.ψSb () = H.jc) (hseed' : H.ψSa () = H.jc')
    (hζ : A.ι H.ζ' = C.ι H.ζ)
    (ht : y (H.ψa (.inl wit.R.time)) = wit.R.a wit.R.time)
    (he : ∀ x, x ≠ wit.R.time → y (H.ψa (.inl x)) = wit.R.a x)
    (hb : ∀ i, y (H.ψa (.inr i)) = 1 * z (H.ψb i)) :
    H.AtRoots y z := by
  have hj : H.js' ≠ H.jc' := fun e =>
    hne (Sum.inr_injective (H.ψa.injective (hs'.trans (e.trans hc'.symm))))
  have hj' : H.js ≠ H.jc := fun e => hne (H.ψb.injective (hs.trans (e.trans hc.symm)))
  refine
    { hj := hj
      hj' := hj'
      hζ := by rw [hζ]
      ha := fun x => ?_
      hb := fun i => (hb i).trans (one_mul _)
      hsA := fun x e => Sum.inl_ne_inr (H.ψa.injective (e.trans hs'.symm))
      hcA := fun x e => Sum.inl_ne_inr (H.ψa.injective (e.trans hc'.symm))
      hs := fun i => ?_
      hc := fun i => ?_
      hyS := ?_
      hsS := fun i => ?_
      hcS := fun i => ?_ }
  · -- A time or error coordinate: split on whether it is the time coordinate.
    by_cases hx : x = wit.R.time
    · subst hx
      exact ht
    · exact he x hx
  · rw [← hs', ← hs, H.ψa.injective.eq_iff, H.ψb.injective.eq_iff, Sum.inr.injEq]
  · rw [← hc', ← hc, H.ψa.injective.eq_iff, H.ψb.injective.eq_iff, Sum.inr.injEq]
  · -- The seed sits at the cusp on both rows, where the rotation is one.
    funext u
    cases u
    rw [Function.comp_apply, Function.comp_apply, hseed', hseed, ← hc', ← hc]
    exact (hb c).trans (one_mul _)
  · cases i
    rw [hseed', hseed]
    exact iff_of_false (fun e => hj e.symm) (fun e => hj' e.symm)
  · cases i
    rw [hseed', hseed]
    exact iff_of_true rfl rfl

end SectionConjecture.LogBound.LocalSplitting.HLeaves
