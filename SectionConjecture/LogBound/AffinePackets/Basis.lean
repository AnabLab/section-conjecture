import SectionConjecture.LogBound.AffinePackets.Lifts
import SectionConjecture.LogBound.Equations.Chart

/-!
# Spreading the marked points over the affine algebra

The basis entries are algebraic over the field of definition. A
specialization of the affine algebra therefore acts on every basis
entry as one automorphism over that field. This verifies fullness
of the specialized marking, as required in (12.4).
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.Marking

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K] {A : AbVar F}
  {P : A.Point K} {S : Subalgebra F K} {h N : ℕ}

/-- Descent to a subalgebra containing the chosen chart entries. -/
theorem Coordinates.on_ring (c : Coordinates P) (he : c.entries ⊆ S) :
    ∃ y : A.Point S, A.map S.val y = P := by
  let g := c.f.codRestrict S (Equations.chart_range c.f c.spans he)
  have heq : S.val.comp g = c.f := rfl
  let y : A.Point c.C.R := Additive.ofMul c.C.inclusion
  refine ⟨A.map g y, ?_⟩
  rw [← A.map_comp, heq]
  exact c.point

/-- Every chosen coordinate of a torsion point is algebraic, even
before adjoining the graph field. -/
theorem Coordinates.torsion [CharZero F] [IsAlgClosed K] (c : Coordinates P)
    (hn : 0 < N) (hp : N • P = 0) : ∀ z ∈ c.entries, IsAlgebraic F z := by
  intro z hz
  have ha := c.algebraic (0 : A.Point (⊥ : IntermediateField F K)) hn
    (hp.trans (map_zero _).symm) z hz
  exact ha.restrictScalars F

namespace Basis

variable [NeZero N] [CharZero F] [IsAlgClosed K]

/-- Simultaneous specialization of a full marking. -/
theorem specialize (b : Basis h N (A.Point K)) (c : ∀ z, Coordinates (b.map z))
    (hc : ∀ z, (c z).entries ⊆ S)
    (u : Records h N → A.Point S) (hu : ∀ z, A.map S.val (u z) = b.map z)
    (t : S →ₐ[F] K) :
    ∃ b' : Basis h N (A.Point K), ∀ z, A.map t (u z) = b'.map z := by
  let W := ⋃ z, (c z).entries
  have hf : W.Finite := Set.finite_iUnion fun z => (c z).finite
  have ha : ∀ x ∈ W, IsAlgebraic F x := by
    intro x hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
    exact (c z).torsion (NeZero.pos N) (b.annihilated z) x hz
  let L := adjoin F W
  have ht : L.toSubalgebra ≤ S := by
    rw [show L.toSubalgebra = _ from adjoin_toSubalgebra_of_isAlgebraic ha]
    exact Algebra.adjoin_le (Set.iUnion_subset hc)
  let i : L →ₐ[F] S := Subalgebra.inclusion ht
  obtain ⟨σ, hσ⟩ := Fields.exists_extend_adjoin hf (t.comp i)
  refine ⟨b.extend (G := A) σ.toAlgHom (NeZero.pos N), fun z => ?_⟩
  obtain ⟨y, hy⟩ := (c z).descends L ((Set.subset_iUnion _ z).trans (subset_adjoin F W))
  have he : A.map i y = u z := by
    apply Equations.injective A S
    rw [← A.map_comp, hu]
    exact hy
  have hm : t.comp i = σ.toAlgHom.comp L.val := AlgHom.ext fun x => (hσ x).symm
  change A.map t (u z) = A.map σ.toAlgHom (b.map z)
  rw [← he, ← A.map_comp, hm, A.map_comp, hy]

end Basis

end
end SectionConjecture.LogBound.Marking
