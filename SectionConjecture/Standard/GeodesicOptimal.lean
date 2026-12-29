import SectionConjecture.AbelianVarieties.ClosedBaseChange
import SectionConjecture.AbelianVarieties.ShiftBaseChange
import SectionConjecture.AbelianVarieties.Subvariety.BaseChange
import SectionConjecture.AbelianVarieties.Subvariety.Component

/-!
# Geodesic-optimal subvarieties of a subvariety of an abelian variety

The geodesic closure of an irreducible closed subset `Z` of an abelian variety is the smallest
coset of an abelian subvariety which contains `Z`. The translating point need not be torsion. The
geodesic defect is `dim ⟨Z⟩_geo - dim Z`, and `Z ⊆ X` is geodesic-optimal in `X` if every larger
irreducible closed subset of `X` has a larger defect (P. Habegger, J. Pila, *O-minimality and
certain atypical intersections*, Ann. Sci. Éc. Norm. Supér. 49 (2016), §§4, 6). The directions of
the geodesic closures of the geodesic-optimal subvarieties of `X` form a finite set.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SAV

namespace SectionConjecture.Standard

open AV

section

variable {k : Type} [Field k] {G : AbVar k}

/-- The coset `z + H` of the abelian subvariety `H` is the geodesic closure of `Z`: the smallest
coset of an abelian subvariety which contains `Z`. The point `z` is taken in `Z`, so that every
coset which contains `Z` has the form `z + H'`. -/
structure IsGeodesicClosure (Z : Set G.sch.left) (z : G.Point k) (H : Subvariety G) : Prop where
  /-- The translating point is a point of `Z`. -/
  mem : image z ∈ Z
  /-- The set `Z` lies in `z + H`. -/
  subset : Z ⊆ (shift z).left ⁻¹' H.carrier
  /-- The coset `z + H` is the smallest one. -/
  le : ∀ H' : Subvariety G, Z ⊆ (shift z).left ⁻¹' H'.carrier → H.carrier ⊆ H'.carrier

/-- The closed irreducible subset `Z` of `X` is geodesic-optimal in `X`: every larger closed
irreducible subset `Z'` of `X` has a larger geodesic defect,
`dim ⟨Z⟩_geo - dim Z < dim ⟨Z'⟩_geo - dim Z'`. All these dimensions are finite, and the
inequality is written without subtraction. -/
structure IsGeodesicOptimal (X Z : Set G.sch.left) : Prop where
  /-- The subset is closed. -/
  closed : IsClosed Z
  /-- The subset is irreducible. -/
  irreducible : IsIrreducible Z
  /-- The subset lies in `X`. -/
  subset : Z ⊆ X
  /-- The defect grows strictly. -/
  lt : ∀ Z' : Set G.sch.left, IsClosed Z' → IsIrreducible Z' → Z ⊆ Z' → Z' ⊆ X → Z ≠ Z' →
    ∀ (z z' : G.Point k) (H H' : Subvariety G),
      IsGeodesicClosure Z z H → IsGeodesicClosure Z' z' H' →
        H.dim + topologicalKrullDim Z' < H'.dim + topologicalKrullDim Z

section Extension

variable {L : Type} [Field L] [Algebra k L] [IsAlgClosed k] [IsAlgClosed L]

/-- Minimality of a coset is preserved by base change. Every competing direction
over the larger field descends by rigidity. -/
theorem IsGeodesicClosure.baseChange [CharZero L] {Z : Set G.sch.left} {z : G.Point k}
    {H : Subvariety G} (h : IsGeodesicClosure Z z H) {H' : Subvariety (G.baseChange L)}
    (hH' : H'.carrier = (pullback.fst G.sch.hom (baseMap k L)) ⁻¹' H.carrier) :
    IsGeodesicClosure ((pullback.fst G.sch.hom (baseMap k L)) ⁻¹' Z)
      (toBaseChange (k := L) G (G.map (Algebra.ofId k L) z)) H' := by
  refine ⟨?_, ?_, fun C' hc => ?_⟩
  · erw [Set.mem_preimage, image_baseChange_point]
    exact h.mem
  · rw [← preimage_shift_baseChange z hH']
    exact Set.preimage_mono h.subset
  · obtain ⟨C, hC⟩ := C'.exists_of_baseChange
    rw [← preimage_shift_baseChange z hC] at hc
    rw [hH', hC]
    exact Set.preimage_mono (h.le C
      ((surjective_baseChange_fst (L := L) G).preimage_subset_preimage_iff.mp hc))

/-- The direction of a geodesic closure is independent of the chosen point. -/
theorem IsGeodesicClosure.carrier_eq {Z : Set G.sch.left} {z x : G.Point k}
    {H B : Subvariety G} (h : IsGeodesicClosure Z z H) (h' : IsGeodesicClosure Z x B) :
    H.carrier = B.carrier := by
  refine Set.Subset.antisymm (h.le B ?_) (h'.le H ?_)
  · rw [← B.coset_eq_of_mem x z (h'.subset h.mem)]
    exact h'.subset
  · rw [← H.coset_eq_of_mem z x (h.subset h'.mem)]
    exact h.subset

/-- The closure of the projection of a set through a base point has the descended
geodesic direction. A smaller coset would lift to one containing the original set. -/
theorem IsGeodesicClosure.closure_image [CharZero k] {W : Set (G.baseChange L).sch.left}
    {x : (G.baseChange L).Point L} {B' : Subvariety (G.baseChange L)}
    (h : IsGeodesicClosure W x B') {z : G.Point k}
    (hz : image (toBaseChange (k := L) G (G.map (Algebra.ofId k L) z)) ∈ W)
    {B : Subvariety G} (hB : B'.carrier = (pullback.fst G.sch.hom (baseMap k L)) ⁻¹' B.carrier) :
    IsGeodesicClosure (closure ((pullback.fst G.sch.hom (baseMap k L)) '' W)) z B := by
  let z' := toBaseChange (k := L) G (G.map (Algebra.ofId k L) z)
  refine ⟨subset_closure ⟨_, hz, image_baseChange_point z⟩, ?_, fun C hC => ?_⟩
  · refine closure_minimal ?_ (B.closed.preimage (shift z).left.continuous)
    erw [Set.image_subset_iff, preimage_shift_baseChange z hB,
      ← B'.coset_eq_of_mem x z' (h.subset hz)]
    exact h.subset
  · obtain ⟨C', hC'⟩ := C.exists_preimage_baseChange (L := L)
    have hw := Set.image_subset_iff.mp (Set.Subset.trans subset_closure hC)
    rw [preimage_shift_baseChange z hC'] at hw
    apply (surjective_baseChange_fst (L := L) G).preimage_subset_preimage_iff.mp
    rw [← hB, ← hC']
    exact h.le C' ((C'.coset_eq_of_mem z' x (hw h.mem)) ▸ hw)

/-- A geodesic-optimal closed subset remains optimal over a larger algebraically closed
field. For a strict enlargement upstairs, take the closure of its projection. This is a
strict enlargement downstairs of at least the same dimension, with the descended direction. -/
theorem IsGeodesicOptimal.baseChange [CharZero k] [CharZero L] {X Z : Set G.sch.left}
    (h : IsGeodesicOptimal X Z) (hX : IsClosed X) {z : G.Point k} {H : Subvariety G}
    (hz : IsGeodesicClosure Z z H) :
    IsGeodesicOptimal (G := G.baseChange L)
      ((pullback.fst G.sch.hom (baseMap k L)) ⁻¹' X)
      ((pullback.fst G.sch.hom (baseMap k L)) ⁻¹' Z) := by
  let π : (G.baseChange L).sch.left ⟶ G.sch.left := pullback.fst G.sch.hom (baseMap k L)
  have hπ : Function.Surjective π := surjective_baseChange_fst G
  refine ⟨h.closed.preimage π.continuous, irreducible_preimage_baseChange h.closed h.irreducible,
    Set.preimage_mono h.subset, ?_⟩
  intro W _ hWi hZW hWX hne a x A B' ha hx
  let T := closure (π '' W)
  have hT : IsClosed T := isClosed_closure
  have hTi : IsIrreducible T := (hWi.image π π.continuous.continuousOn).closure
  have hWT : W ⊆ π ⁻¹' T := Set.image_subset_iff.mp subset_closure
  have hZT : Z ⊆ T := hπ.preimage_subset_preimage_iff.mp (hZW.trans hWT)
  have hTX : T ⊆ X := closure_minimal (Set.image_subset_iff.mpr hWX) hX
  have hneT : Z ≠ T := by
    intro he
    exact hne (Set.Subset.antisymm hZW (show W ⊆ π ⁻¹' Z from he.symm ▸ hWT))
  obtain ⟨H', hH'⟩ := H.exists_preimage_baseChange (L := L)
  have hz' := hz.baseChange hH'
  have hA := ha.carrier_eq hz'
  obtain ⟨B, hB⟩ := B'.exists_of_baseChange
  have ht : IsGeodesicClosure T z B := hx.closure_image (hZW hz'.mem) hB
  have hdim : topologicalKrullDim W ≤ topologicalKrullDim T :=
    (Topology.IsEmbedding.inclusion hWT).isInducing.topologicalKrullDim_le.trans_eq
      (dim_preimage_baseChange (G := G) (L := L) hT)
  have hdimA : A.dim = H.dim := by
    unfold Subvariety.dim
    rw [hA, hH']
    exact dim_preimage_baseChange H.closed
  have hdimB : B'.dim = B.dim := by
    unfold Subvariety.dim
    rw [hB]
    exact dim_preimage_baseChange B.closed
  erw [hdimA, hdimB, dim_preimage_baseChange (G := G) (L := L) h.closed]
  exact lt_of_le_of_lt (add_le_add_right hdim H.dim) (h.lt T hT hTi hZT hTX hneT z z H B hz ht)

/-- Finiteness of geodesic directions descends along an extension of algebraically
closed fields. Pullback on carriers is injective because the projection is surjective. -/
theorem finite_geodesicOptimal_directions_of_baseChange [CharZero k] [CharZero L]
    {X : Set G.sch.left} (hX : IsClosed X) {D : Set (Subvariety (G.baseChange L))}
    (hD : D.Finite)
    (hdir : ∀ (Z : Set (G.baseChange L).sch.left) (z : (G.baseChange L).Point L)
      (H : Subvariety (G.baseChange L)),
      IsGeodesicOptimal ((pullback.fst G.sch.hom (baseMap k L)) ⁻¹' X) Z →
      IsGeodesicClosure Z z H → H ∈ D) :
    {C : Set G.sch.left | ∃ (Z : Set G.sch.left) (z : G.Point k) (H : Subvariety G),
      IsGeodesicOptimal X Z ∧ IsGeodesicClosure Z z H ∧ H.carrier = C}.Finite := by
  let π : (G.baseChange L).sch.left ⟶ G.sch.left := pullback.fst G.sch.hom (baseMap k L)
  have hinj : Function.Injective (Set.preimage π) :=
    Set.preimage_injective.mpr (surjective_baseChange_fst G)
  refine ((hD.image Subvariety.carrier).preimage hinj.injOn).subset ?_
  rintro _ ⟨Z, z, H, ho, hc, rfl⟩
  obtain ⟨H', hH'⟩ := H.exists_preimage_baseChange (L := L)
  exact ⟨H', hdir _ _ H' (ho.baseChange hX hc) (hc.baseChange hH'), hH'⟩

end Extension

end

/-- **Standard result.** For a subvariety of a complex abelian variety, the geodesic
closures of its geodesic-optimal subvarieties are translates of members of a finite set of
abelian subvarieties. P. Habegger and J. Pila, *O-minimality and certain atypical
intersections*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), 813–858, Proposition 6.1.
This is the input used in §3 of *The Abelian Zilber–Pink Conjecture*,
`lem:finite-directions` (`03-tangent.tex`, lines 380–386).

The proof in §6.1 uses Ax's theorem for the exponential map and definable families of
intersections. A search of Mathlib, openai/math and the other dependencies for Habegger,
geodesic optimality and weakly special subvarieties found no such result. The special
subvarieties in `OAI/AlgebraicGeometry/ZilberPink` do not cover arbitrary translates.
This needs further decomposition. -/
theorem finite_geodesicOptimal_directions_complex {A : AbVar ℂ}
    (X : Set A.sch.left) (hX : IsClosed X) (hXi : IsIrreducible X) :
    ∃ D : Set (Subvariety A), D.Finite ∧
      ∀ (Z : Set A.sch.left) (z : A.Point ℂ) (H : Subvariety A),
        IsGeodesicOptimal X Z → IsGeodesicClosure Z z H → H ∈ D := by
  sorry

variable {k : Type} [Field k] {G : AbVar k}

/-- Finiteness of geodesic directions over an algebraic closure of `ℚ`, by descent of
Habegger and Pila, Proposition 6.1, along an embedding into `ℂ`. -/
theorem finite_geodesicOptimal_directions [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    (X : Set G.sch.left) (hX : IsClosed X) (hXi : IsIrreducible X) :
    {C : Set G.sch.left | ∃ (Z : Set G.sch.left) (z : G.Point k) (H : Subvariety G),
      IsGeodesicOptimal X Z ∧ IsGeodesicClosure Z z H ∧ H.carrier = C}.Finite := by
  let : Algebra k ℂ := (IsAlgClosed.lift (R := ℚ) (S := k) (M := ℂ)).toRingHom.toAlgebra
  let π : (G.baseChange ℂ).sch.left ⟶ G.sch.left := pullback.fst G.sch.hom (baseMap k ℂ)
  obtain ⟨D, hD, hdir⟩ := finite_geodesicOptimal_directions_complex (A := G.baseChange ℂ)
    (π ⁻¹' X) (hX.preimage π.continuous) (irreducible_preimage_baseChange hX hXi)
  exact finite_geodesicOptimal_directions_of_baseChange hX hD hdir

end SectionConjecture.Standard
