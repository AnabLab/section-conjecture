import SectionConjecture.AbelianVarieties.Subvariety.Slice
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.SubsetDimensionDrop

/-!
# Identity component of a closed subgroup on geometric points

In the slice argument the intersection with the vertical abelian
variety can be disconnected. We use its identity component and show
that it contains every difference from the irreducible slice.
-/

open CategoryTheory AlgebraicGeometry SAV TopologicalSpace

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G B : AbVar k} [IsAlgClosed k]

/-- A nonempty locally closed subset of an abelian variety over an
algebraically closed field has a point over that field. -/
theorem exists_point_of_nonempty {U : Set G.sch.left} (hu : U.Nonempty)
    (hc : IsLocallyClosed U) : ∃ x : G.Point k, image x ∈ U := by
  have : JacobsonSpace G.sch.left := LocallyOfFiniteType.jacobsonSpace G.sch.hom
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hu hc
  change IsClosed {x} at hxc
  let p : spec k k ⟶ G.sch := Over.homMk (pointOfClosedPoint G.sch.hom x hxc)
    ((pointOfClosedPoint_comp G.sch.hom x hxc).trans (spec_self k).symm)
  exact ⟨Additive.ofMul p, (congrArg (fun z => z ∈ U)
    (pointOfClosedPoint_apply G.sch.hom x hxc (default : PrimeSpectrum k))).mpr hx⟩

theorem closed_subset_of_points {U V : Set G.sch.left} (hu : IsClosed U) (hv : IsClosed V)
    (h : ∀ x : G.Point k, image x ∈ U → image x ∈ V) : U ⊆ V := by
  by_contra he
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp he
  obtain ⟨y, hy, hy'⟩ := exists_point_of_nonempty (G := G)
    (U := U ∩ Vᶜ) ⟨x, hx, hx'⟩ (hu.isLocallyClosed.inter hv.isOpen_compl.isLocallyClosed)
  exact hy' (h y hy)

open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.SubsetDimensionDrop

omit [IsAlgClosed k] in
theorem Subvariety.eq_univ_of_dim (C : Subvariety G) (hd : G.dim ≤ C.dim) :
    C.carrier = Set.univ := by
  have : IrreducibleSpace G.sch.left := inferInstanceAs (IrreducibleSpace G.toTC.toScheme)
  by_contra hc
  have h := G.toTC.finrank_tangentSpace_eq_dim
  have hlt := properClosed_topologicalKrullDim_lt _ C.closed hc _ h.ge
  exact hlt.not_ge (h.le.trans hd)

/-- The subgroup need not be connected. Its identity component is an
abelian subvariety in the sense used in Lemma 7.3. -/
def identityComponent (W : Set G.sch.left) (hw : IsClosed W)
    (h₀ : image (0 : G.Point k) ∈ W)
    (hsub : ∀ a b : G.Point k, image a ∈ W → image b ∈ W → image (a - b) ∈ W) :
    Subvariety G where
  carrier := connectedComponentIn W (image (0 : G.Point k))
  closed := by
    apply isClosed_of_closure_subset
    apply isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    · exact subset_closure (mem_connectedComponentIn h₀)
    · exact closure_minimal (connectedComponentIn_subset _ _) hw
  connected := isConnected_connectedComponentIn_iff.mpr h₀
  zero := mem_connectedComponentIn h₀
  sub a b ha hb := by
    let C := connectedComponentIn W (image (0 : G.Point k))
    have hs : C ⊆ W := connectedComponentIn_subset _ _
    have hr : image a ∈ (reflect a).left '' C :=
      ⟨_, mem_connectedComponentIn h₀, by rw [reflect_image, sub_zero]⟩
    have hi : (reflect a).left '' C ⊆ W := by
      apply Set.mapsTo_iff_image_subset.mp
      refine Set.MapsTo.mono_left ?_ hs
      exact closed_subset_of_points (G := G) hw (hw.preimage (reflect a).left.continuous)
        (fun y hy => by
          change (reflect a).left (image y) ∈ W
          rw [reflect_image]
          exact hsub a y (hs ha) hy)
    have ht := (isPreconnected_connectedComponentIn.image _
      (reflect a).left.continuous.continuousOn).subset_connectedComponentIn hr hi
    rw [← connectedComponentIn_eq ha] at ht
    exact ht ⟨_, hb, reflect_image a b⟩

end
end SectionConjecture.AV
