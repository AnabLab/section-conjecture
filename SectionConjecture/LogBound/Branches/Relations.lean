import SectionConjecture.LogBound.Branches.Algebraic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Preservation of all relations on the unmarked graph

Evaluation at the start of the segment is injective on the parameter
algebra by independence. The kernel stays zero on adjoining the lifted
roots, since a nonzero algebraic element divides a nonzero parameter
polynomial. Evaluation at the end of the segment thus defines a point
of the original graph, even when its equations are not individually
controlled by height or degree.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Branches

noncomputable section

variable {E B K ι : Type} [Field E] [CommRing B] [Field K] [Algebra E B] [Algebra E K]
  {A V : Subalgebra E B} {x : ι → B} {a : ι → K}

theorem parameters (e : B →ₐ[E] K) (ex : ∀ i, e (x i) = a i)
    (ha : AlgebraicIndependent E a) :
    Function.Injective (e.comp (Algebra.adjoin E (Set.range x)).val) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  have he : e.comp (aeval (R := E) x) = aeval a := by
    rw [comp_aeval]
    exact congrArg (aeval (R := E)) (funext ex)
  rintro ⟨_, P, rfl⟩ ⟨_, Q, rfl⟩ h
  change (e.comp (aeval x)) P = (e.comp (aeval x)) Q at h
  rw [he] at h
  rw [algebraicIndependent_iff_injective_aeval.mp ha h]

variable [IsDomain B] in
theorem faithful (e : B →ₐ[E] K) (he : Function.Injective (e.comp A.val))
    (hV : ∀ z ∈ V, IsAlgebraic A z) : Function.Injective (e.comp V.val) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  by_contra hn
  obtain ⟨b, hb, u, hu⟩ := (hV z.val z.property).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (show z.val ≠ 0 from fun h => hn (Subtype.ext h)))
  apply hb
  apply he
  rw [map_zero]
  change e (algebraMap A B b) = 0
  change e z.val = 0 at hz
  rw [hu, map_mul, hz, zero_mul]

/-- Transport the graph along e followed by t, recording the action
on every lift in V. -/
theorem transport (e t : B →ₐ[E] K) (he : Function.Injective (e.comp V.val))
    {S : Set K} (hS : ∀ z ∈ S, ∃ b ∈ V, e b = z) :
    ∃ u : Algebra.adjoin E S →ₐ[E] K, ∀ y b, b ∈ V → e b = y.val → u y = t b := by
  let f := e.comp V.val
  let g := AlgEquiv.ofInjective f he
  have le : Algebra.adjoin E S ≤ f.range := by
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨b,hb,eq⟩ := hS z hz
    exact ⟨⟨b,hb⟩,eq⟩
  refine ⟨(t.comp V.val).comp (g.symm.toAlgHom.comp (Subalgebra.inclusion le)), ?_⟩
  intro y b hb eq
  have h : Subalgebra.inclusion le y = g ⟨b,hb⟩ := Subtype.ext eq.symm
  change t (g.symm (Subalgebra.inclusion le y)).val = _
  rw [h, g.symm_apply_apply]

end
end SectionConjecture.LogBound.Branches
