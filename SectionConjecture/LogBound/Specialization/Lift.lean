import SectionConjecture.LogBound.Equations.Principal

/-!
# A unique specialization on the original affine model

For the comparison in Lemma 12.2 (`lem:equations`) a closed point
gives a homomorphism out of the coordinate algebra. The graph field
itself need not embed into the residue field. Shrink the original
model once so the auxiliary coordinate algebra specializes uniquely
and any prescribed nonzero element remains nonzero.
-/

namespace SectionConjecture.LogBound.Specialization

open Equations

noncomputable section

variable {k L M σ : Type} [Field k] [Field L] [Algebra k L] [Field M] [Algebra k M]
  {R S : Subalgebra k L} (i : R ≤ S)

/-- Every function in the larger algebra is a fraction with
denominator a power of d. -/
theorem fraction {d : R} {hd : R.val d ≠ 0} (h : S ≤ (Principal.eval d hd).range)
    (u : S) : ∃ (m : ℕ) (a : R), u * Subalgebra.inclusion i d ^ m = Subalgebra.inclusion i a := by
  obtain ⟨x, hx⟩ := h u.property
  change Principal.eval d hd x = u.val at hx
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj d x
  refine ⟨m, a, Subtype.ext ?_⟩
  have he := congrArg (Principal.eval d hd) ha
  rw [map_mul, map_pow, Principal.eval_map, Principal.eval_map, hx] at he
  exact he

/-- The values on the smaller algebra determine the extension
whenever the denominator stays nonzero. -/
theorem unique {d : R} {hd : R.val d ≠ 0} (h : S ≤ (Principal.eval d hd).range)
    {f : R →ₐ[k] M} (hf : f d ≠ 0) {g g' : S →ₐ[k] M}
    (hg : ∀ x, g (Subalgebra.inclusion i x) = f x)
    (hg' : ∀ x, g' (Subalgebra.inclusion i x) = f x) : g = g' := by
  apply AlgHom.ext
  intro u
  obtain ⟨m, a, ha⟩ := fraction i h u
  apply mul_right_cancel₀ (pow_ne_zero m hf)
  have h₁ := congrArg g ha
  have h₂ := congrArg g' ha
  rw [map_mul, map_pow, hg, hg] at h₁
  rw [map_mul, map_pow, hg', hg'] at h₂
  exact h₁.trans h₂.symm

/-- A nonzero numerator in the original ring forces the requested
nonvanishing at every extension of the same closed point. -/
theorem shrink {a : σ → L} {S : Subalgebra k L} (hS : S.FG)
    (i : Algebra.adjoin k (Set.range a) ≤ S)
    (hs : S ≤ (IntermediateField.adjoin k (Set.range a)).toSubalgebra)
    (u : S) (hu : u ≠ 0) :
    ∃ e : Algebra.adjoin k (Set.range a), e ≠ 0 ∧
      ∀ {M : Type} [Field M] [Algebra k M] (f : Algebra.adjoin k (Set.range a) →ₐ[k] M),
        f e ≠ 0 → ∃ g : S →ₐ[k] M, (∀ x, g (Subalgebra.inclusion i x) = f x) ∧ g u ≠ 0 ∧
          ∀ g' : S →ₐ[k] M, (∀ x, g' (Subalgebra.inclusion i x) = f x) → g' = g := by
  obtain ⟨d, hd, h⟩ := spread_range hS hs
  obtain ⟨m, b, hb⟩ := fraction i h u
  have hd' : d ≠ 0 := fun h => hd (congrArg Subtype.val h)
  have hn : b ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hb
    exact mul_ne_zero hu (pow_ne_zero m (fun h => hd (congrArg Subtype.val h))) hb
  refine ⟨d * b, mul_ne_zero hd' hn, ?_⟩
  intro M _ _ f hf
  rw [map_mul, mul_ne_zero_iff] at hf
  obtain ⟨g, hg⟩ := Principal.extend d hd h i f hf.1
  refine ⟨g, hg, ?_, fun _ hg' => unique i h hf.1 hg' hg⟩
  intro hz
  apply hf.2
  rw [← hg, ← hb, map_mul, hz, zero_mul]

end
end SectionConjecture.LogBound.Specialization
