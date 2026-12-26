import SectionConjecture.LogBound.PlaneAnchor.AffineCut

/-!
# Cut out a closed box in the complete family

Use a larger open chart to test both inequalities. After intersecting
with a compact base, the smaller closed boxes are compact in the whole
curve. Fibrewise disjointness suffices for their disjointness.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Set Topology

variable {S G X : Type} [NormedAddCommGroup S] [NormedAddCommGroup G]
    [TopologicalSpace X] {F : Pencil S G} {U K : Set (S × G × ℂ)}
    {r : ℝ} {u v : ℂ} {A : Chart S G} {j : C(F.locus U, X)} {p : X → S × G × ℂ}
    (hj : Function.Injective j) (base : ∀ z, p (j z) = z.val.1)
    (hu : u ≠ 0) (hv : v ≠ 0) (bu : ‖u‖ < r) (bv : ‖v‖ < r)

/-- Smaller closed cuts lie in the open chart, including both circles. -/
theorem patch_in_region (A : Chart S G) (j : C(F.locus U, X))
    (bu : ‖u‖ < r) (bv : ‖v‖ < r) {z : F.locus U} (hz : z.val.2 ∈ A.patch F z.val.1 u v) :
    j z ∈ A.region j r := by
  obtain ⟨h, e, a, b⟩ := hz
  have er : ‖(r : ℂ)‖ = r := by simp [abs_of_pos ((norm_nonneg u).trans_lt bu)]
  have h₁ := (a.trans_lt bu).trans_eq er.symm
  have h₂ := (b.trans_lt bv).trans_eq er.symm
  exact ⟨z, ⟨⟨h, e, h₁.le, h₂.le⟩, h₁, h₂⟩, rfl⟩

include hj base hu hv bu bv in
/-- Closed boxes described solely by the normalized coordinates. -/
theorem region_image (K : Set (S × G × ℂ)) (A : Chart S G) :
    {x | p x ∈ K ∧ x ∈ A.region j r ∧ ‖A.coordinates j u v x‖ ≤ 1} =
      j '' {z : F.locus U | z.val.1 ∈ K ∧ z.val.2 ∈ A.patch F z.val.1 u v} := by
  ext x
  constructor
  · rintro ⟨h, ⟨z, hz, rfl⟩, b⟩
    rw [coordinates_apply hj, scaled_le hu hv] at b
    rw [base] at h
    exact ⟨z, ⟨h, z.property.2, hz.1.2.1, b⟩, rfl⟩
  · rintro ⟨z, ⟨h, hz⟩, rfl⟩
    refine ⟨(base z).symm ▸ h, patch_in_region A j bu bv hz, ?_⟩
    rw [coordinates_apply hj, scaled_le hu hv]
    exact hz.2.2

include hj hu hv bu bv in
/-- The identical open-coordinate test recovers the strict deletion. -/
theorem region_strict (A : Chart S G) :
    {x | x ∈ A.region j r ∧ ‖A.coordinates j u v x‖ < 1} =
      j '' A.strictLocus F U u v := by
  ext x
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, b⟩
    rw [coordinates_apply hj, scaled_lt hu hv] at b
    exact ⟨z, ⟨⟨z.property.2, hz.1.2.1, b.1.le, b.2.le⟩, b⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨patch_in_region A j bu bv hz.1, ?_⟩
    rw [coordinates_apply hj, scaled_lt hu hv]
    exact hz.2

include hj base hu hv bu bv in
/-- Pairwise separation of the closed plane patches persists in the total space. -/
theorem region_disjoint {B : Chart S G} {w z : ℂ}
    (hw : w ≠ 0) (hz : z ≠ 0) (bw : ‖w‖ < r) (bz : ‖z‖ < r)
    (h : ∀ y ∈ K, Disjoint (A.patch F y u v) (B.patch F y w z)) :
    Disjoint {x | p x ∈ K ∧ x ∈ A.region j r ∧ ‖A.coordinates j u v x‖ ≤ 1}
      {x | p x ∈ K ∧ x ∈ B.region j r ∧ ‖B.coordinates j w z x‖ ≤ 1} := by
  rw [region_image hj base hu hv bu bv, region_image hj base hw hz bw bz]
  apply Set.disjoint_left.mpr
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  obtain rfl := hj he
  exact Set.disjoint_left.mp (h _ ha.1) ha.2 hb.2

variable [NormedSpace ℂ S] [NormedSpace ℂ G]

include hj base hu hv bu bv in
/-- Compactness in the target holds even when the affine part itself is open. -/
theorem region_compact (hK : IsCompact K) (hk : K ⊆ U)
    (h : ContinuousOn A.h K) (W : ∀ y ∈ K, A.Window F y r) :
    IsCompact {x | p x ∈ K ∧ x ∈ A.region j r ∧ ‖A.coordinates j u v x‖ ≤ 1} := by
  rw [region_image hj base hu hv bu bv]
  apply IsCompact.image _ j.continuous
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have eq : Subtype.val '' {z : F.locus U | z.val.1 ∈ K ∧ z.val.2 ∈ A.patch F z.val.1 u v} =
      {q : (S × G × ℂ) × ℂ × ℂ | q.1 ∈ K ∧ q.2 ∈ A.patch F q.1 u v} := by
    ext q
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
      fun hq => ⟨⟨q, hk hq.1, hq.2.1⟩, hq, rfl⟩⟩
  rw [eq]
  exact compact_total_patch hK h W bu.le bv.le

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
