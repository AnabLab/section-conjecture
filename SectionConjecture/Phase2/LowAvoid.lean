import Mathlib.Data.Fintype.Pigeonhole
import SectionConjecture.Phase2.GenericSequence
import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.AbelianVarieties.Subvariety.Component

/-!
# Avoidance of torsion cosets under represented maps

For the low factor in §2 of the abelian Zilber–Pink preprint, the pullback of a
torsion coset is covered on geometric points by finitely many torsion cosets.
Multiplication by a common integer sends the closed inverse image of the
underlying subgroup into its identity component.
-/

open AlgebraicGeometry CategoryTheory Filter SAV TopologicalSpace

namespace SectionConjecture.Phase2

open AV

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k}

/-- For the low factor of §2, `prop:sequence-implies-nondensity`, a generic
sequence avoids a torsion coset after applying a represented map whose image
meets the complement of the underlying subgroup. -/
theorem ZariskiGeneric.eventually_avoid_image [CharZero k] {X : Set G.sch.left}
    {x : ℕ → G.Point k} (hg : ZariskiGeneric X x) (hn : NoProperTorsionCoset G X)
    (e : G.Point k →+ G.Point k) (he : Represented e) (C : TorsionCoset G)
    (hproper : ∃ t, e t ∉ C.B.points) : ∀ᶠ i in atTop, e (x i) ∉ C.points := by
  obtain ⟨f, hf⟩ := he
  let W := f.left ⁻¹' C.B.carrier
  have hW : IsClosed W := C.B.closed.preimage f.left.continuous
  have hm (y : G.Point k) : image y ∈ W ↔ e y ∈ C.B.points := by
    change f.left (image y) ∈ C.B.carrier ↔ image (e y) ∈ C.B.carrier
    rw [show image (e y) = f.left (image y) by
      unfold image
      rw [hf]
      rfl]
  have h₀ : image (0 : G.Point k) ∈ W := (hm 0).mpr (by simp)
  have hsub (a b : G.Point k) (ha : image a ∈ W) (hb : image b ∈ W) :
      image (a - b) ∈ W := (hm (a - b)).mpr (by
        rw [map_sub]
        exact C.B.points.sub_mem ((hm a).mp ha) ((hm b).mp hb))
  let B := identityComponent W hW h₀ hsub
  have hB : B.dim < G.dim := lt_of_not_ge fun h ↦ by
    obtain ⟨t, ht⟩ := hproper
    have htB : image t ∈ B.carrier := (B.eq_univ_of_dim h).symm ▸ Set.mem_univ _
    exact ht ((hm t).mp (connectedComponentIn_subset _ _ htB))
  obtain ⟨a, ha, haW⟩ := exists_nsmul_mem_identityComponent hW h₀ hsub
  obtain ⟨b, hb, hτ⟩ := C.torsion
  let N := a * b
  have hN : 0 < N := Nat.mul_pos ha hb
  have hNB {y : G.Point k} (hy : e y ∈ C.points) : N • y ∈ B.points := by
    rw [show N = a * b from rfl, mul_smul]
    apply haW
    apply (hm (b • y)).mpr
    have hp := C.B.points.nsmul_mem (show e y - C.τ ∈ C.B.points from hy) b
    rw [smul_sub, hτ, sub_zero] at hp
    rwa [map_nsmul]
  let T : Set (G.Point k) := {y | N • y = 0}
  let : Finite T := (PowAPI.finite G k hN).to_subtype
  let C' (t : T) : TorsionCoset G := ⟨B, t.val, N, hN, t.property⟩
  have hav : ∀ᶠ i in atTop, ∀ t : T, x i ∉ (C' t).points := Filter.eventually_all.mpr
    (fun t ↦ hg.eventually_notMem_torsionCoset hn (C' t) hB)
  filter_upwards [hav] with i hi
  intro hy
  obtain ⟨z, hz⟩ := (B.range_embed (N • x i)).mpr (hNB hy)
  obtain ⟨w, hw⟩ := PowAPI.surj B.variety k hN z
  change N • w = z at hw
  let t : T := ⟨x i - B.embed w, by
    change N • (x i - B.embed w) = 0
    rw [smul_sub, ← map_nsmul, hw, hz, sub_self]⟩
  apply hi t
  change x i - (x i - B.embed w) ∈ B.points
  rw [sub_sub_cancel]
  exact (B.range_embed _).mp ⟨w, rfl⟩

end
end SectionConjecture.Phase2
