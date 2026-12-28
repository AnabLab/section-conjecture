import SectionConjecture.Phase2.AllHigh.ColumnElimination
import SectionConjecture.Phase2.AllHigh.Directions
import SectionConjecture.Phase2.HighProjection.Rank
import SectionConjecture.Standard.RationalEndomorphisms
import Mathlib.LinearAlgebra.Countable

/-!
# Limiting abelian directions and fibers

For §3, `lem:ax-product` in *The Abelian Zilber–Pink Conjecture* (24 September 2026),
apply column elimination to the Lie representation of the endomorphism ring.
To pass from the tangent bound to a coset through each point, take a quotient up
to isogeny, apply the fiber dimension theorem, and remove torsion on the irreducible
piece through the point.
-/

open SAV Module

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection

/-- The represented endomorphisms form a countable family for the simultaneous
rank choice in §3, `lem:ax-product` of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `03-tangent.tex`, lines 200–212). -/
theorem countable_endRing {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (G : AbVar k) :
    Countable (endRing G) := by
  have : Module.Finite ℤ (endRing G) := Standard.finite_endomorphisms G k
  exact Finsupp.Countable.of_moduleFinite (R := ℤ)

/-- The image of a represented endomorphism is an abelian subvariety, as used
for the product directions in §3, `lem:ax-product` of *The Abelian Zilber–Pink
Conjecture* (24 September 2026, `03-tangent.tex`, lines 264–298). -/
theorem exists_endRing_image {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : AbVar k}
    (b : endRing G) : ∃ C : Subvariety G, ∀ p : G.Point k, p ∈ C.points ↔ ∃ z, hom b z = p := by
  obtain ⟨f, hf⟩ := rep b
  obtain ⟨C, hC⟩ := image_subgroup f hf
  exact ⟨C, fun p => by rw [Subvariety.mem_points C, hC, image_membership hf]⟩

section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k ℂ] {G : AbVar k}

/-- The tangent bound gives a closed irreducible piece of the coset fiber through each
point, using the quotient by the image of the direction endomorphism up to isogeny
(§3, `lem:ax-product`, lines 297–303 of *The Abelian Zilber–Pink Conjecture*). -/
theorem exists_coset_piece {Z : Set G.sch.left} (hZ : IsClosed Z) (hi : IsIrreducible Z)
    (T : Submodule ℂ (LieC G))
    (hT : ∀ f : endRing G, finrank ℂ (T ⊓ LinearMap.ker (lieEnd f) : Submodule ℂ (LieC G)) +
      dimN (act (rep f) '' Z) ≤ dimN Z)
    (b : endRing G) (C : Subvariety G)
    (hC : ∀ p : G.Point k, p ∈ C.points ↔ ∃ z, hom b z = p)
    (y : G.Point k) (hy : image y ∈ Z) :
    ∃ K : Set G.sch.left,
      (IsClosed K ∧ IsIrreducible K ∧ image y ∈ K ∧ K ⊆ Z ∩ (shift y).left ⁻¹' C.carrier) ∧
      (finrank ℂ (LinearMap.range (lieEnd b) ⊓ T : Submodule ℂ (LieC G)) : WithBot ℕ∞) ≤
        topologicalKrullDim K := by
  have hreg : RegularEnd G := fun _ hf => Standard.exists_regular hf
  obtain ⟨ψ, a, N, hN, hψb, hψ⟩ := hreg.exists_quotient b
  obtain ⟨D, hD⟩ := exists_lieHom G
  have hker : LinearMap.ker (lieEnd ψ) = LinearMap.range (lieEnd b) := by
    simpa only [hD] using ker_quotient D hN hψb hψ
  obtain ⟨n, hd, hlow, _⟩ := exists_fiber_dim (rep ψ) hZ hi
  obtain ⟨K, hKZ, hK, hiK, hyK, hψK, hn⟩ := hlow y hy
  have hsub : K ⊆ (shift y).left ⁻¹' C.carrier := by
    refine closed_subset_of_points hK (C.closed.preimage (shift y).left.continuous) fun p hp => ?_
    apply (mem_coset_iff C y p).mpr
    apply (hC (p - y)).mpr
    obtain ⟨z, hz⟩ := sub_mem_range (rep b) hK hiK hyK hN (fun q hq =>
      ⟨hom a (q - y), nsmul_eq_of_quotient hψ (by rw [map_sub, hψK q hq, sub_self])⟩) p hp
    exact ⟨z, hz.symm⟩
  refine ⟨K, ⟨hK, hiK, hyK, Set.subset_inter hKZ hsub⟩, ?_⟩
  have hbound := hT ψ
  rw [hker, hd, inf_comm T] at hbound
  rw [← dimN_eq hiK, Nat.cast_le]
  omega

end

noncomputable section

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k} [IsAlgClosed k]

/-- The action of the represented endomorphism ring on the Lie algebra. -/
def differentialAction (G : AbVar k) : endRing G →+* Module.End ℂ (LieC G) :=
  (exists_lieHom G).choose

/-- This action is given by the differential of each represented homomorphism. -/
theorem differentialAction_apply (b : endRing G) :
    differentialAction G b = lieEnd b := (exists_lieHom G).choose_spec b

/-- Each factor in the degeneration of an algebraic direction is the range of the
differential of an endomorphism (§3, `lem:ax-product`, lines 264–298). -/
theorem exists_flag_endomorphism [CharZero k] {s : ℕ} (X : Fin s → Fin s → endRing G)
    (j : Fin s) : ∃ b : endRing G,
      flagFactor (columnSpace (differentialAction G) X) j = LinearMap.range (lieEnd b) := by
  have hR : RegularEnd G := fun _ hf ↦ Standard.exists_regular hf
  have hreg (x : endRing G) : ∃ y : endRing G, ∃ N : ℕ, 0 < N ∧ x * y * x = N • x := by
    simpa only [smul_mul_assoc, one_mul] using hR.exists_inverse x
  obtain ⟨b, hb⟩ := exists_range_flagFactor (differentialAction G) hreg X j
  exact ⟨b, by rw [hb, differentialAction_apply]⟩

end

end SectionConjecture.Phase2.AllHigh
