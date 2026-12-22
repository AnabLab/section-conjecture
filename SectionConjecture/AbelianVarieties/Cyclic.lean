import SectionConjecture.AbelianVarieties.Cosets
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The connected cyclic closure is an abelian subvariety

For the deduction in Lemma 7.3 (`lem:zpopen`), the group law can be
handled by continuity of the translations and reflections individually.
We use no claim that the Zariski topology on a product of varieties is
the product topology.
-/

open CategoryTheory AlgebraicGeometry SAV TopologicalSpace
open scoped MonObj

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}

theorem spec_self (k : Type) [Field k] : (spec k k).hom = 𝟙 _ := Spec.map_id _

/-- The structure arrow over the base. -/
def base (G : AbVar k) : G.sch ⟶ spec k k :=
  Over.homMk (U := G.sch) (V := spec k k) G.sch.hom (by
    rw [spec_self, Category.comp_id])

@[simp] theorem comp_base (a : G.Point k) :
    Additive.toMul a ≫ base G = 𝟙 _ := by
  ext1
  change (Additive.toMul a).left ≫ G.sch.hom = _
  rw [Over.w]
  exact Spec.map_id _

/-- Reflection x ↦ a − x as a scheme morphism. -/
def reflect (a : G.Point k) : G.sch ⟶ G.sch :=
  (base G ≫ Additive.toMul a) / 𝟙 G.sch

theorem reflect_on (a b : G.Point k) :
    Additive.toMul b ≫ reflect a = Additive.toMul (a - b) := by
  rw [reflect, GrpObj.comp_div, ← Category.assoc, comp_base, Category.id_comp, Category.comp_id]
  rfl

theorem reflect_image (a b : G.Point k) : (reflect a).left (image b) = image (a - b) := by
  change ((Additive.toMul b ≫ reflect a).left) _ = _
  rw [reflect_on]
  rfl

def shift (a : G.Point k) : G.sch ⟶ G.sch :=
  𝟙 G.sch / (base G ≫ Additive.toMul a)

theorem shift_image (a b : G.Point k) : (shift a).left (image b) = image (b - a) := by
  have he : Additive.toMul b ≫ shift a = Additive.toMul (b - a) := by
    rw [shift, GrpObj.comp_div, ← Category.assoc, comp_base, Category.id_comp, Category.comp_id]
    rfl
  change ((Additive.toMul b ≫ shift a).left) _ = _
  rw [he]
  rfl

theorem shift_multiple (y : G.Point k) (n : ℤ) :
    Set.MapsTo (shift (n • y)).left (cyclicClosure y) (cyclicClosure y) := by
  apply Set.MapsTo.closure _ (shift (n • y)).left.continuous
  rintro _ ⟨m, rfl⟩
  exact ⟨m - n, by simp only [shift_image, sub_smul]⟩

theorem reflect_closure {y a : G.Point k} (ha : image a ∈ cyclicClosure y) :
    Set.MapsTo (reflect a).left (cyclicClosure y) (cyclicClosure y) := by
  apply closure_minimal _ (isClosed_closure.preimage (reflect a).left.continuous)
  rintro _ ⟨n, rfl⟩
  have h := shift_multiple y n ha
  rwa [Set.mem_preimage, reflect_image, ← shift_image]

theorem reflect_component {y a : G.Point k} (ha : image a ∈ cyclicComponent y) :
    Set.MapsTo (reflect a).left (cyclicComponent y) (cyclicComponent y) := by
  have h0 : image (0 : G.Point k) ∈ cyclicComponent y :=
    mem_connectedComponentIn (zero_mem_cyclicClosure y)
  have hs : cyclicComponent y ⊆ cyclicClosure y := connectedComponentIn_subset _ _
  have hc : _root_.IsPreconnected (cyclicComponent y) := isPreconnected_connectedComponentIn
  have hr : image a ∈ (reflect a).left '' cyclicComponent y :=
    ⟨_, h0, by rw [reflect_image, sub_zero]⟩
  have hi : (reflect a).left '' cyclicComponent y ⊆ cyclicClosure y :=
    (Set.image_mono hs).trans (reflect_closure (hs ha)).image_subset
  have ht := (hc.image _ (reflect a).left.continuous.continuousOn).subset_connectedComponentIn hr hi
  rw [← connectedComponentIn_eq ha] at ht
  exact Set.mapsTo_iff_image_subset.mpr ht

/-- The connected cyclic subgroup in (1.1) (`eq:ulcondition`). -/
def cyclicSubvariety (y : G.Point k) : Subvariety G where
  carrier := cyclicComponent y
  closed := by
    apply isClosed_of_closure_subset
    apply isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    · exact subset_closure (mem_connectedComponentIn (zero_mem_cyclicClosure y))
    · exact closure_minimal (connectedComponentIn_subset _ _) isClosed_closure
  connected := isConnected_connectedComponentIn_iff.mpr (zero_mem_cyclicClosure y)
  zero := mem_connectedComponentIn (zero_mem_cyclicClosure y)
  sub a b ha hb := (reflect_image a b) ▸ reflect_component ha hb

@[simp] theorem cyclicSubvariety_dim (y : G.Point k) :
    (cyclicSubvariety y).dim = cyclicDim y := rfl

theorem noetherian (G : AbVar k) : AlgebraicGeometry.IsNoetherian G.sch.left where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian G.sch.hom
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace G.sch.hom

/-- In the closure of the cyclic subgroup, some two distinct multiples
lie in the same irreducible component. Subtracting the smaller one gives
a positive multiple in the connected component of zero. -/
theorem cyclic_inDivisionHull (y : G.Point k) : (cyclicSubvariety y).inDivisionHull y := by
  let := noetherian G
  let H := cyclicClosure y
  have : Finite (irreducibleComponents H) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let v (n : ℕ) : H := ⟨image ((n : ℤ) • y), subset_closure ⟨n, rfl⟩⟩
  let C (n : ℕ) : irreducibleComponents H :=
    ⟨irreducibleComponent (v n), irreducibleComponent_mem_irreducibleComponents _⟩
  obtain ⟨m, n, hmn, he⟩ : ∃ m n : ℕ, m < n ∧ C m = C n := by
    obtain ⟨m, n, h, he⟩ := Finite.exists_ne_map_eq_of_infinite C
    rcases h.lt_or_gt with hl | hl
    · exact ⟨m, n, hl, he⟩
    · exact ⟨n, m, hl, he.symm⟩
  refine ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  let f : H → G.sch.left := fun p => (shift ((m : ℤ) • y)).left p.val
  have hf : Continuous f := (shift _).left.continuous.comp continuous_subtype_val
  have hi : _root_.IsPreconnected (f '' (C m).val) :=
    (C m).property.1.isConnected.isPreconnected.image f hf.continuousOn
  have h0 : image (0 : G.Point k) ∈ f '' (C m).val := by
    refine ⟨v m, mem_irreducibleComponent, ?_⟩
    change (shift _).left (image _) = _
    rw [shift_image, sub_self]
  have hs : f '' (C m).val ⊆ cyclicClosure y := by
    rintro _ ⟨z, _, rfl⟩
    exact shift_multiple y (m : ℤ) z.property
  apply hi.subset_connectedComponentIn h0 hs
  refine ⟨v n, he.symm ▸ (show v n ∈ (C n).val from mem_irreducibleComponent), ?_⟩
  change (shift _).left (image _) = image ((n - m) • y)
  rw [shift_image, ← sub_smul, ← Int.ofNat_sub hmn.le, Nat.cast_smul_eq_nsmul]

/-- The same cyclic component can be used in any ambient abelian
subvariety containing the point, as in Proposition 7.4. -/
theorem cyclicSubvariety_subset {y : G.Point k} {A : Subvariety G}
    (hy : image y ∈ A.carrier) : (cyclicSubvariety y).carrier ⊆ A.carrier := by
  refine (connectedComponentIn_subset (cyclicClosure y) _).trans
    (closure_minimal ?_ A.closed)
  rintro _ ⟨n, rfl⟩
  exact A.points.zsmul_mem (show y ∈ A.points from hy) n

end
end SectionConjecture.AV
