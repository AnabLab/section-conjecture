import Mathlib.Data.Fintype.Pigeonhole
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

/-- Some positive multiple of every point of a closed subgroup lies in its identity
component: the subgroup has finitely many irreducible components, and two of the multiples
`0, z, …, n • z` lie in the same one. -/
theorem exists_nsmul_mem_identityComponent {W : Set G.sch.left} (hW : IsClosed W)
    (h₀ : image (0 : G.Point k) ∈ W)
    (hsub : ∀ a b : G.Point k, image a ∈ W → image b ∈ W → image (a - b) ∈ W) :
    ∃ n : ℕ, 0 < n ∧ ∀ z : G.Point k, image z ∈ W →
      n • z ∈ (identityComponent W hW h₀ hsub).points := by
  classical
  let B := identityComponent W hW h₀ hsub
  let D : AddSubgroup (G.Point k) :=
    AddSubgroup.ofSub {z | image z ∈ W} ⟨0, h₀⟩ (fun a ha b hb ↦ by
      change image (a + -b) ∈ W
      rw [← sub_eq_add_neg]
      exact hsub a b ha hb)
  have : CompactSpace G.sch.left := QuasiCompact.compactSpace_of_compactSpace G.sch.hom
  have : IsNoetherian G.sch.left := { __ := LocallyOfFiniteType.isLocallyNoetherian G.sch.hom }
  obtain ⟨S, hSf, _, hSi, hSU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hW
  let : Fintype S := hSf.fintype
  let n := Fintype.card S
  have hdiff {Z : Set G.sch.left} (hZ : Z ∈ S) {a b : G.Point k}
      (ha : image a ∈ Z) (hb : image b ∈ Z) : b - a ∈ B.points := by
    have hZW : Z ⊆ W := hSU ▸ Set.subset_sUnion_of_mem hZ
    have hshift : Set.MapsTo (shift a).left W W :=
      closed_subset_of_points hW (hW.preimage (shift a).left.continuous) (fun u hu ↦ by
        change (shift a).left (image u) ∈ W
        rw [shift_image]
        exact hsub u a hu (hZW ha))
    have hz : image (0 : G.Point k) ∈ (shift a).left '' Z :=
      ⟨_, ha, by rw [shift_image, sub_self]⟩
    change image (b - a) ∈ connectedComponentIn W (image (0 : G.Point k))
    have hc := (hSi Z hZ).2.isPreconnected.image _ (shift a).left.continuous.continuousOn
    exact hc.subset_connectedComponentIn hz (hshift.mono_left hZW).image_subset
      ⟨_, hb, shift_image a b⟩
  refine ⟨n.factorial, Nat.factorial_pos n, fun z hz ↦ ?_⟩
  have hm (i : Fin (n + 1)) : ∃ Z : S, image (i.val • z) ∈ Z.val := by
    have hi : image (i.val • z) ∈ W := D.nsmul_mem (show z ∈ D from hz) i.val
    rw [hSU] at hi
    obtain ⟨Z, hZ, hi⟩ := Set.mem_sUnion.mp hi
    exact ⟨⟨Z, hZ⟩, hi⟩
  choose Z hZ using hm
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (n + 1), i < j ∧ Z i = Z j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt Z (by simp [n])
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  have hd : (j.val - i.val) • z ∈ B.points := by
    rw [sub_nsmul _ (Fin.le_iff_val_le_val.mp hij.le)]
    exact hdiff (Z i).property (hZ i) (he.symm ▸ hZ j)
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij)
    ((Nat.sub_le ..).trans (Nat.le_of_lt_succ j.isLt))
  rw [ht, mul_comm, mul_smul]
  exact B.points.nsmul_mem hd t

end
end SectionConjecture.AV
