import SectionConjecture.AbelianVarieties.Subvariety.Vertical
import SectionConjecture.PartI.CyclicDim

/-!
# No proper torsion coset contains the slice

The proof of Proposition 7.4 (`prop:omit`) uses Lemma 7.3 inside H × B.
A coset containing {P} × U has subgroup D containing the whole second
factor by the difference hypothesis. Killing the translating point by n
puts (nP,0) in D. The connected cyclic closure of nP still has dimension
at least dim H, so D cannot have smaller dimension than H × B.
-/

open CategoryTheory AlgebraicGeometry SAV TopologicalSpace

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G B : AbVar k} [IsAlgClosed k]

open MonoidalCategory CartesianMonoidalCategory

def horizontal (G B : AbVar k) : G.sch ⟶ G.sch ⊗ B.sch :=
  lift (𝟙 _) (base G ≫ Additive.toMul (0 : B.Point k))

omit [IsAlgClosed k] in
theorem horizontal_image (x : G.Point k) (B : AbVar k) :
    (horizontal G B).left (image x) = image (prodPoint x (0 : B.Point k)) := by
  have h := comp_lift (Additive.toMul x) (𝟙 G.sch) (base G ≫ Additive.toMul (0 : B.Point k))
  rw [Category.comp_id, ← Category.assoc, comp_base, Category.id_comp] at h
  exact congrArg (fun f : spec k k ⟶ G.sch ⊗ B.sch => f.left (default : PrimeSpectrum k)) h

namespace Subvariety

variable (D : Subvariety (G.prod B))

omit [IsAlgClosed k] in
theorem horizontal_closure {P : G.Point k} (h : prodPoint P (0 : B.Point k) ∈ D.points) :
    ∀ x : G.Point k, x ∈ (cyclicSubvariety P).points → prodPoint x (0 : B.Point k) ∈ D.points := by
  have he : cyclicClosure P ⊆ (horizontal G B).left ⁻¹' D.carrier := by
    apply closure_minimal _ (D.closed.preimage (horizontal G B).left.continuous)
    rintro _ ⟨n, rfl⟩
    have hm : prodPoint (n • P) (n • (0 : B.Point k)) = n • prodPoint P 0 :=
      map_zsmul (prodEquiv G B k).symm n (P, 0)
    rw [smul_zero] at hm
    change (horizontal G B).left (image (n • P)) ∈ D.carrier
    rw [horizontal_image, hm]
    exact D.points.zsmul_mem h _
  intro x hx
  have ht : (horizontal G B).left (image x) ∈ D.carrier :=
    he (connectedComponentIn_subset _ _ hx)
  rw [horizontal_image] at ht
  exact ht

theorem contains_product {P : G.Point k} (h : prodPoint P (0 : B.Point k) ∈ D.points)
    (hv : ∀ y : B.Point k, prodPoint (0 : G.Point k) y ∈ D.points) :
    ((cyclicSubvariety P).prodWhole B).carrier ⊆ D.carrier := by
  refine closed_subset_of_points (G := G.prod B) (Subvariety.closed _) D.closed ?_
  intro z hz
  obtain ⟨⟨x, y⟩, rfl⟩ := (prodEquiv G B k).symm.surjective z
  rw [prodEquiv_symm, mem_prodWhole] at hz
  have hx := D.horizontal_closure h x hz
  have hxy := D.points.add_mem hx (hv y)
  rw [← prodPoint_add, add_zero, zero_add] at hxy
  exact hxy

end Subvariety

/-- Genericity of the slice in the ambient subgroup of Proposition 7.4.
The difference condition is `PartI.DifferencesGenerate`, expanded here. -/
theorem noProperTorsionCosetIn_slice {H : Subvariety G} {P : G.Point k}
    (hd : H.dim ≤ cyclicDim P) {U : Set B.sch.left} (hU : IsClosed U) (hirr : IsIrreducible U)
    (hgen : ∀ (C : Subvariety B) (u : B.Point k),
      (∀ x : B.Point k, image x ∈ U → x - u ∈ C.points) → B.dim ≤ C.dim) :
    NoProperTorsionCosetIn (H.prodWhole B) (sliceSet P U) := by
  intro D _ _ hlt
  by_contra! h
  obtain ⟨u, hu⟩ := exists_point_of_nonempty (G := B) hirr.nonempty hU.isLocallyClosed
  have hp (x : B.Point k) (hx : image x ∈ U) : prodPoint P x - D.τ ∈ D.B.points :=
    h _ ((mem_sliceSet_self P x U).mpr hx)
  have hv := D.B.vertical_all hU hirr hgen hu (fun x hx => by
    have h' := D.B.points.sub_mem (hp x hx) (hp u hu)
    rwa [sub_sub_sub_cancel_right, ← prodPoint_sub, sub_self] at h')
  obtain ⟨n, hn, ht⟩ := D.torsion
  have h₀ := D.B.points.sub_mem (hp u hu) (hv u)
  rw [sub_right_comm, ← prodPoint_sub, sub_zero, sub_self] at h₀
  have hm := D.B.points.nsmul_mem h₀ n
  rw [smul_sub, ht, sub_zero, ← prodPoint_smul, smul_zero] at hm
  have hle : ((cyclicSubvariety (n • P)).prodWhole B).dim ≤ D.B.dim :=
    topologicalKrullDim_mono (D.B.contains_product hm hv)
  rw [Subvariety.prodWhole_dim, cyclicSubvariety_dim, cyclicDim_nsmul P hn] at hle
  rw [Subvariety.prodWhole_dim] at hlt
  exact hlt.not_ge ((add_le_add_left hd _).trans hle)

end
end SectionConjecture.AV
