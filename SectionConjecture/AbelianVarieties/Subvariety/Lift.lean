import SectionConjecture.AbelianVarieties.Subvariety.Parameters

/-!
# Lifting parameters to an ambient affine chart

All coefficients here are in the ambient ring. The identity is modulo
the vanishing ideal and is cleared of denominators at the origin.
-/

open IsLocalRing

namespace SectionConjecture.AV.Subvariety

noncomputable section

variable {R : Type} [CommRing R]

variable {k : Type} [Field k] [Algebra k R]

/-- The local expansion of a regular function in parameters modulo the
ideal of the subvariety. -/
theorem lift_parameters (I : Ideal R) [IsRegularRing (R ⧸ I)]
    (o : R →ₐ[k] k) (ho : ∀ a ∈ I, o a = 0) :
    ∃ d : ℕ, (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) ∧
      ∃ b : Fin d → R, (∀ j, o (b j) = 0) ∧
        ∀ x : R, ∃ t : R, o t ≠ 0 ∧ ∃ w : Fin d → R,
          (∑ j, w j * b j) - t * (x - algebraMap k R (o x)) ∈ I := by
  let π := Ideal.Quotient.mk I
  let f := Ideal.Quotient.liftₐ I o ho
  let p := RingHom.ker f
  have hp : p.IsPrime := RingHom.ker_isPrime f
  obtain ⟨d, hd, a, ha, he⟩ := parameters p
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  choose b hb using fun j => hπ (a j)
  have hmem (r : R) : π r ∈ p ↔ o r = 0 := Iff.rfl
  refine ⟨d, hd, b, fun j => (hmem _).mp ((hb j).symm ▸ ha j), fun x => ?_⟩
  have hx : π (x - algebraMap k R (o x)) ∈ p := by
    rw [hmem, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  obtain ⟨t, ht, w, hw⟩ := he _ hx
  obtain ⟨t, rfl⟩ := hπ t
  choose v hv using fun j => hπ (w j)
  refine ⟨t, fun h => ht ((hmem _).mpr h), v, Ideal.Quotient.eq.mp ?_⟩
  change π _ = π _
  simp only [map_sum, map_mul, hb, hv]
  exact hw

end
end SectionConjecture.AV.Subvariety
