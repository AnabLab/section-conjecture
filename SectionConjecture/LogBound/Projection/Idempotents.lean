import Mathlib.RingTheory.SimpleModule.Basic

/-!
# A finite choice of endomorphisms for Proposition 11.1

Take coordinates in the decomposition of the left regular module.
For every nonzero x there is a coordinate idempotent e on whose
image x has a left inverse. The list is fixed before x.
-/

open Module

namespace SectionConjecture.LogBound.Kummer

noncomputable section

/-- If x annihilates a point, it can be recovered from its projection
by 1 − e, using 1 − yx as the recovery map. -/
theorem finite_idempotents (R : Type) [Ring R] [IsSemisimpleRing R] :
    ∃ (n : ℕ) (e : Fin n → R), (∀ i, e i ≠ 0 ∧ IsIdempotentElem (e i)) ∧
      ∀ x : R, x ≠ 0 → ∃ i y, y * x * e i = e i := by
  classical
  obtain ⟨n, S, f, hs⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R R
  let e (i : Fin n) := f.symm (DFinsupp.single i (f 1 i))
  have he (i) : f (e i) = DFinsupp.single i (f 1 i) := f.apply_symm_apply _
  have hv (x : R) (i : Fin n) : x • (f 1 i) = f x i := by
    change (x • f 1) i = _
    rw [← f.map_smul, smul_eq_mul, mul_one]
  have hp (x : R) (i : Fin n) : f (x * e i) = DFinsupp.single i (f x i) := by
    rw [← smul_eq_mul, f.map_smul, he]
    apply DFinsupp.ext
    intro j
    by_cases h : i = j
    · subst j
      simp [hv]
    · simp [DFinsupp.single_apply, h]
  refine ⟨n, e, fun i => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · have := IsSimpleModule.nontrivial R (S i)
    obtain ⟨v, hv⟩ := exists_ne (0 : S i)
    obtain ⟨z, hz⟩ := f.surjective (DFinsupp.single i v)
    intro h
    have h₀ := hp z i
    rw [h, mul_zero, map_zero, hz, DFinsupp.single_eq_same] at h₀
    apply hv
    simpa using congrArg (fun w : Π₀ j, S j => w i) h₀.symm
  · unfold IsIdempotentElem
    apply f.injective
    rw [hp, he, DFinsupp.single_eq_same]
  · obtain ⟨i, hi⟩ := DFinsupp.ne_iff.mp (show f x ≠ 0 from (map_ne_zero_iff f f.injective).mpr hx)
    obtain ⟨y, hy⟩ := IsSimpleModule.toSpanSingleton_surjective R (m := f x i) hi (f 1 i)
    refine ⟨i, y, f.injective ?_⟩
    rw [hp, he, ← smul_eq_mul, f.map_smul]
    exact congrArg (DFinsupp.single i) hy

end
end SectionConjecture.LogBound.Kummer
