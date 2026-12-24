import SectionConjecture.PartI.OreMatrix
import SectionConjecture.Foundations.UniformGroups
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic

/-!
# Specialization ranks for completed group rings

The two rank limits in draft §5, Lemma 5.2 (`lem:approx`), compare the ranks
of rational specializations at `P/P^(p^j)` with the rank over the Ore division
ring of the completed group ring.
-/


namespace SectionConjecture.PartI

open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [TopologicalSpace P]

local notation "R" => TauCeti.completedGroupAlgebra ℤ_[p] P

/-- The rational specialization at an open normal quotient, as in draft Lemma 5.2. -/
noncomputable def uniformRankSpecialization (U : OpenNormalSubgroup P) :
    R →+* MonoidAlgebra ℚ_[p] (P ⧸ U.toSubgroup) :=
  (MonoidAlgebra.mapRingHom (P ⧸ U.toSubgroup) (algebraMap ℤ_[p] ℚ_[p])).comp
    (TauCeti.completedGroupAlgebra.proj ℤ_[p] P U).toRingHom

/-- The `ℚ_p`-rank of the action of a matrix at an open normal quotient.
The specialized matrix multiplies column vectors on the left. -/
noncomputable def uniformQuotientMatrixRank {I J : Type*} [Fintype J]
    (U : OpenNormalSubgroup P) (A : Matrix I J R) : ℕ :=
  let S := MonoidAlgebra ℚ_[p] (P ⧸ U.toSubgroup)
  Module.finrank ℚ_[p] (LinearMap.range (Matrix.mulVecBilin S ℚ_[p]
    (A.map (uniformRankSpecialization (p := p) U))))

/-- The rank of a matrix after embedding its coefficients into a division ring.
Columns form a right vector space, represented in Lean by a left module over `Dᵐᵒᵖ`. -/
noncomputable def divisionMatrixRank {A D I J : Type*} [Ring A] [DivisionRing D] [Fintype J]
    (e : A →+* D) (B : Matrix I J A) : ℕ :=
  Module.finrank Dᵐᵒᵖ (LinearMap.range (Matrix.mulVecBilin D Dᵐᵒᵖ (B.map e)))

/-- The `ℚ_p`-rank of left multiplication by the specialization of a single element. -/
noncomputable def uniformQuotientScalarRank (U : OpenNormalSubgroup P) (b : R) : ℕ :=
  Module.finrank ℚ_[p] (LinearMap.range (Algebra.lmul ℚ_[p] _
    (uniformRankSpecialization (p := p) U b)))

end SectionConjecture.PartI

namespace SectionConjecture.PartI

open Filter Module
open scoped Topology

/-- Squeeze normalized ranks between the two scalar estimates for the image
and the kernel, using rank-nullity over the division ring. -/
theorem tendsto_rank_of_bounds (a b c n : ℕ → ℕ) {r s t : ℕ} (ht : r + s = t)
    (hn : ∀ j, 0 < n j) (ha : Tendsto (fun j ↦ (a j : ℝ) / n j) atTop (𝓝 1))
    (hb : Tendsto (fun j ↦ (b j : ℝ) / n j) atTop (𝓝 1))
    (hl : ∀ j, r * a j ≤ c j) (hu : ∀ j, c j + s * b j ≤ t * n j) :
    Tendsto (fun j ↦ (c j : ℝ) / n j) atTop (𝓝 (r : ℝ)) := by
  have H : Tendsto (fun j ↦ (t : ℝ) - s * ((b j : ℝ) / n j)) atTop (𝓝 (r : ℝ)) := by
    simpa [← ht] using
      (tendsto_const_nhds (x := (t : ℝ))).sub (hb.const_mul (s : ℝ))
  have L : Tendsto (fun j ↦ (r : ℝ) * ((a j : ℝ) / n j)) atTop (𝓝 (r : ℝ)) := by
    simpa using ha.const_mul (r : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le L H (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl j) (by positivity)
  · rw [le_sub_iff_add_le, ← mul_div_assoc, ← add_div, div_le_iff₀ (Nat.cast_pos.mpr (hn j))]
    simpa only [Nat.cast_add, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (hu j)

/-- Right dimension of the source of a matrix over a division ring. -/
theorem divisionMatrixRank_add_nullity {R D I J : Type*} [Ring R] [DivisionRing D]
    [Fintype J] (e : R →+* D) (A : Matrix I J R) :
    divisionMatrixRank e A +
      finrank Dᵐᵒᵖ (LinearMap.ker (Matrix.mulVecBilin D Dᵐᵒᵖ (A.map e))) =
      Fintype.card J := by
  let eop : D ≃ₗ[Dᵐᵒᵖ] Dᵐᵒᵖ :=
    { MulOpposite.opAddEquiv with map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite Dᵐᵒᵖ D := Module.Finite.of_surjective eop.symm.toLinearMap eop.symm.surjective
  rw [divisionMatrixRank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_pi_fintype]
  simp [eop.finrank_eq]

variable {K S I J : Type*} [Field K] [Ring S] [Algebra K S] [FiniteDimensional K S]
  [Fintype J]

/-- Columns of a matrix annihilated by `A` give an upper bound on the rank of `A`. -/
theorem rank_add_rank_le_of_mul_zero {d : ℕ} (A : Matrix I J S) (C : Matrix J (Fin d) S)
    (h : A * C = 0) :
    finrank K (LinearMap.range (Matrix.mulVecBilin S K A)) +
    finrank K (LinearMap.range (Matrix.mulVecBilin S K C)) ≤ Fintype.card J * finrank K S := by
  let f := Matrix.mulVecBilin S K A
  let g := Matrix.mulVecBilin S K C
  have hle : LinearMap.range g ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    change A.mulVec (C.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have hle' := Nat.add_le_add_left (Submodule.finrank_mono hle) (finrank K (LinearMap.range f))
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype] at hle'
  simpa using hle'

private theorem monoidAlgebra_dim {G : Type*} [Group G] [Finite G] :
    finrank K (MonoidAlgebra K G) = Nat.card G := by
  let : Fintype G := Fintype.ofFinite G
  rw [finrank_eq_card_basis (MonoidAlgebra.basis G K), Nat.card_eq_fintype_card]

end SectionConjecture.PartI

namespace SectionConjecture.PartI

open Module

variable {R S K I J : Type*} [Ring R] [Ring S] [Field K] [Algebra K S] [FiniteDimensional K S]
  [Fintype I] [Fintype J] (f : R →+* S) (A : Matrix I J R)

private theorem projected_mul_lower {d : ℕ} (u : Fin d → I) (C : Matrix J (Fin d) R) (a : R)
    (h : ∀ i j, (A * C) (u i) j = if i = j then a else 0) :
    d * finrank K (LinearMap.range (Algebra.lmul K S (f a))) ≤
      finrank K (LinearMap.range (Matrix.mulVecBilin S K (A.map f))) := by
  apply rank_le_of_projected_mul (A.map f) u (C.map f) (f a)
  intro i j
  rw [← Matrix.map_mul, Matrix.map_apply, h, apply_ite f, map_zero]

omit [Fintype I] in
private theorem projected_ker_upper {d : ℕ} (u : Fin d → J) (C : Matrix J (Fin d) R) (b : R)
    (hC : A * C = 0) (h : ∀ i j, C (u i) j = if i = j then b else 0) :
    finrank K (LinearMap.range (Matrix.mulVecBilin S K (A.map f))) +
    d * finrank K (LinearMap.range (Algebra.lmul K S (f b))) ≤ Fintype.card J * finrank K S := by
  have hzero : (A.map f) * C.map f = 0 := by
    rw [← Matrix.map_mul, hC, Matrix.map_zero f (map_zero f)]
  refine le_trans (Nat.add_le_add_left ?_ _) (rank_add_rank_le_of_mul_zero (A.map f) (C.map f) hzero)
  exact projected_mul_lower f C u 1 b (by simpa only [Matrix.mul_one] using h)

end SectionConjecture.PartI

namespace SectionConjecture.PartI

open Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [TopologicalSpace P]

local notation "R" => TauCeti.completedGroupAlgebra ℤ_[p] P

section Limits

variable [IsTopologicalGroup P]

/-- The scalar rank limit in draft §5, Lemma 5.2 (`lem:approx`, lines 257–270).
For nonzero `b`, reduce its primitive part modulo `p` and estimate the rank on the
truncated polynomial associated graded rings of a uniform group. The graded rank bound is proved in
`PartI/ApproxRank.lean`. This step needs further decomposition. -/
theorem tendsto_uniformQuotientScalarRank (hP : IsUniform p P)
    (U : ℕ → OpenNormalSubgroup P)
    (hU : ∀ j, (U j).toSubgroup = powerSubgroup P (p ^ j)) (b : R) (hb : b ≠ 0) :
    Tendsto (fun j ↦ (uniformQuotientScalarRank (U j) b : ℝ) /
      Nat.card (P ⧸ (U j).toSubgroup)) atTop (𝓝 1) := by
  sorry

/-- For an arbitrary sequence of finite quotients, the scalar limit implies
the matrix limit. Use independent coordinate projections on the image and
the kernel, then clear common right denominators. -/
theorem tendsto_uniformQuotientMatrixRank_of_scalar [CompactSpace P]
    (U : ℕ → OpenNormalSubgroup P)
    (hs : ∀ b : R, b ≠ 0 → Tendsto (fun j ↦
      (uniformQuotientScalarRank (U j) b : ℝ) / Nat.card (P ⧸ (U j).toSubgroup)) atTop (𝓝 1))
    {D I J : Type*} [DivisionRing D] [Fintype I] [Fintype J] (e : R →+* D)
    (he : Function.Injective e) (hfrac : ∀ x : D, ∃ a b : R, b ≠ 0 ∧ x = e a * (e b)⁻¹)
    (A : Matrix I J R) :
    Tendsto (fun j ↦ (uniformQuotientMatrixRank (U j) A : ℝ) /
      Nat.card (P ⧸ (U j).toSubgroup)) atTop (𝓝 (divisionMatrixRank e A : ℝ)) := by
  let L := Matrix.mulVecBilin D Dᵐᵒᵖ (A.map e)
  obtain ⟨u, hu⟩ := exists_surjective_coordinate_projection L.range
  obtain ⟨a, C, ha, hC⟩ := exists_projected_right_mul e he hfrac A u hu
  obtain ⟨v, hv⟩ := exists_surjective_coordinate_projection L.ker
  obtain ⟨b, B, hb, hB, hB'⟩ := exists_projected_kernel e he hfrac A v hv
  refine tendsto_rank_of_bounds _ _ _ _ (divisionMatrixRank_add_nullity e A)
    ?_ (hs a ha)
    (hs b hb) ?_ ?_
  · intro j
    have := Subgroup.quotient_finite_of_isOpen _ (U j).isOpen
    exact Nat.card_pos
  · intro j
    have : Finite (P ⧸ (U j).toSubgroup) := Subgroup.quotient_finite_of_isOpen _ (U j).isOpen
    have : FiniteDimensional ℚ_[p] (MonoidAlgebra ℚ_[p] (P ⧸ (U j).toSubgroup)) :=
      Module.Finite.of_basis (MonoidAlgebra.basis _ _)
    exact projected_mul_lower (K := ℚ_[p]) (uniformRankSpecialization (U j)) A u C a hC
  · intro j
    have : Finite (P ⧸ (U j).toSubgroup) := Subgroup.quotient_finite_of_isOpen _ (U j).isOpen
    have : FiniteDimensional ℚ_[p] (MonoidAlgebra ℚ_[p] (P ⧸ (U j).toSubgroup)) :=
      Module.Finite.of_basis (MonoidAlgebra.basis _ _)
    rw [← monoidAlgebra_dim (K := ℚ_[p])]
    exact projected_ker_upper (K := ℚ_[p]) (uniformRankSpecialization (U j)) A v B b hB hB'

/-- The matrix rank limit in draft §5, Lemma 5.2 (`lem:approx`, lines 270–275).
An embedding into a division ring of right fractions identifies the limit with the
rank over that division ring. Coordinate projections of the image and
kernel give the two bounds, after clearing common right denominators. -/
theorem tendsto_uniformQuotientMatrixRank (hP : IsUniform p P)
    (U : ℕ → OpenNormalSubgroup P) (hU : ∀ j, (U j).toSubgroup = powerSubgroup P (p ^ j))
    {D I J : Type*} [DivisionRing D] [Fintype I] [Fintype J] (e : R →+* D)
    (he : Function.Injective e) (hfrac : ∀ x : D, ∃ a b : R, b ≠ 0 ∧ x = e a * (e b)⁻¹)
    (A : Matrix I J R) :
    Tendsto (fun j ↦ (uniformQuotientMatrixRank (U j) A : ℝ) /
      Nat.card (P ⧸ (U j).toSubgroup)) atTop (𝓝 (divisionMatrixRank e A : ℝ)) := by
  have : CompactSpace P := hP.1.1.1
  exact tendsto_uniformQuotientMatrixRank_of_scalar U
    (tendsto_uniformQuotientScalarRank hP U hU) e he hfrac A

end Limits

end SectionConjecture.PartI
