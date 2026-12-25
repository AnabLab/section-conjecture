import Mathlib

/-!
# Coordinate projections and denominators over a division ring of fractions

For draft §5, Lemma 5.2, projections of the image and the kernel produce
scalar diagonal matrices after clearing right denominators. Their ranks
control the rank at every finite quotient.
-/

namespace SectionConjecture.PartI

open Module

/-- A right subspace of a finite coordinate space surjects onto a set of coordinates
of size equal to its dimension. Choose coordinate axes giving a basis of the quotient,
then project onto the complementary coordinates. -/
theorem exists_surjective_coordinate_projection {D I : Type*} [DivisionRing D] [Fintype I]
    (V : Submodule Dᵐᵒᵖ (I → D)) :
    ∃ ι : Fin (finrank Dᵐᵒᵖ V) → I, ∀ z : Fin (finrank Dᵐᵒᵖ V) → D,
      ∃ y ∈ V, ∀ i, y (ι i) = z i := by
  classical
  let eop : Dᵐᵒᵖ ≃ₗ[Dᵐᵒᵖ] D :=
    { MulOpposite.opAddEquiv.symm with map_smul' := fun _ _ ↦ rfl }
  let b := (Pi.basisFun Dᵐᵒᵖ I).map (LinearEquiv.piCongrRight fun _ : I ↦ eop)
  let f : I → (I → D) ⧸ V := V.mkQ ∘ b
  have hspan : Submodule.span Dᵐᵒᵖ (Set.range f) = ⊤ := by
    change Submodule.span Dᵐᵒᵖ (Set.range (V.mkQ ∘ ⇑b)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr V.mkQ_surjective
  obtain ⟨S, -, -, hS, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty Dᵐᵒᵖ f)
      (Set.empty_subset (Set.univ : Set I))
  have hspanS : ⊤ ≤ Submodule.span Dᵐᵒᵖ (Set.range fun i : S ↦ f i) := by
    rw [show (Set.range fun i : S ↦ f i) = f '' S by ext; simp]
    rw [← hspan]
    apply Submodule.span_le.mpr
    simpa only [Set.image_univ] using hS
  let bQ := Module.Basis.mk hli.linearIndependent_restrict hspanS
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (Sᶜ : Set I) := Fintype.ofFinite (Sᶜ : Set I)
  have : Module.Finite Dᵐᵒᵖ (I → D) := Module.Finite.of_basis b
  have hdim := V.finrank_quotient_add_finrank
  rw [Module.finrank_eq_card_basis bQ, Module.finrank_eq_card_basis b] at hdim
  have hcard := Fintype.card_congr (Equiv.Set.sumCompl S)
  rw [Fintype.card_sum] at hcard
  have he : Fintype.card (Sᶜ : Set I) = finrank Dᵐᵒᵖ V := by omega
  let e := (Fintype.equivFinOfCardEq he).symm
  refine ⟨fun i ↦ (e i : I), ?_⟩
  intro z
  let x (i : I) := if hi : i ∉ S then z (e.symm ⟨i, hi⟩) else 0
  let w := ∑ i : S, bQ.repr (V.mkQ x) i • b i
  have hbQ (i : S) : bQ i = V.mkQ (b i) := Module.Basis.mk_apply _ _ i
  have hw : V.mkQ w = V.mkQ x := by
    simpa only [w, map_sum, map_smul, hbQ] using bQ.sum_repr (V.mkQ x)
  refine ⟨x - w, ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hw, sub_self]
  · intro j
    have hj : (e j : I) ∉ S := (e j).2
    have hx : x (e j) = z j := by simp [x, hj]
    have hw' : w (e j) = 0 := by
      simp only [w, Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_eq_zero
      intro i _
      have hne : (e j : I) ≠ i := fun h ↦ hj (h.symm ▸ i.2)
      simp [b, Pi.basisFun_apply, Pi.single_eq_of_ne hne, eop]
    rw [Pi.sub_apply, hx, hw', sub_zero]

end SectionConjecture.PartI

namespace SectionConjecture.PartI

variable {R D : Type*} [Ring R] [DivisionRing D]
variable (e : R →+* D) (he : Function.Injective e)
variable (hfrac : ∀ x : D, ∃ a b : R, b ≠ 0 ∧ x = e a * (e b)⁻¹)
include he hfrac

private theorem exists_right_denominator_on {ι : Type*} (x : ι → D) (s : Finset ι) :
    ∃ b : R, b ≠ 0 ∧ ∀ i ∈ s, ∃ a : R, e a = x i * e b := by
  classical
  have hnz {r : R} (hr : r ≠ 0) : e r ≠ 0 := fun h ↦ hr (he (h.trans (map_zero e).symm))
  induction s using Finset.induction_on with
  | empty =>
      have hone : (1 : R) ≠ 0 := by
        intro h
        exact one_ne_zero ((map_one e).symm.trans ((congrArg e h).trans (map_zero e)))
      exact ⟨1, hone, by simp⟩
  | @insert i s _ ih =>
      obtain ⟨b, hb, h⟩ := ih
      obtain ⟨a, d, hd, had⟩ := hfrac (x i * e b)
      have hd' : e d ≠ 0 := hnz hd
      have hbd : b * d ≠ 0 := by
        intro hz
        exact (mul_ne_zero (hnz hb) hd') (by rw [← map_mul, hz, map_zero])
      refine ⟨b * d, hbd, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · refine ⟨a, ?_⟩
        rw [map_mul, ← mul_assoc, had, mul_assoc, inv_mul_cancel₀ hd', mul_one]
      · obtain ⟨c, hc⟩ := h j hj
        exact ⟨c * d, by rw [map_mul, hc, mul_assoc, ← map_mul]⟩

/-- A matrix over a division ring of right fractions has a single nonzero right
denominator for all its entries. -/
theorem exists_matrix_right_denominator {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I J D) : ∃ (b : R) (C : Matrix I J R), b ≠ 0 ∧
      ∀ i j, e (C i j) = X i j * e b := by
  obtain ⟨b, hb, h⟩ := exists_right_denominator_on e he hfrac
    (fun ij : I × J ↦ X ij.1 ij.2) Finset.univ
  have h' (ij : I × J) := h ij (Finset.mem_univ _)
  choose c hc using h'
  exact ⟨b, Matrix.of fun i j ↦ c (i, j), hb, fun i j ↦ hc (i, j)⟩

variable {I J K : Type*} [Fintype J]

omit he hfrac in
private theorem map_mul_apply_of_right_denominator (A : Matrix I J R) {X : Matrix J K D}
    {b : R} {C : Matrix J K R} (hC : ∀ i j, e (C i j) = X i j * e b) (i : I) (j : K) :
    e ((A * C) i j) = ((A.map e) * X) i j * e b := by
  simp only [Matrix.mul_apply, map_sum, map_mul, hC, Matrix.map_apply, Finset.sum_mul, mul_assoc]

/-- A surjective coordinate projection of the division-ring image has lifts with
one nonzero denominator in the original ring. -/
theorem exists_projected_right_mul (A : Matrix I J R) {d : ℕ} (u : Fin d → I)
    (h : ∀ z : Fin d → D, ∃ y ∈ (Matrix.mulVecBilin D Dᵐᵒᵖ (A.map e)).range,
      ∀ i, y (u i) = z i) :
    ∃ (b : R) (C : Matrix J (Fin d) R), b ≠ 0 ∧
      ∀ i j, (A * C) (u i) j = if i = j then b else 0 := by
  let f := Matrix.mulVecBilin D Dᵐᵒᵖ (A.map e)
  have hv (j : Fin d) : ∃ v : J → D, ∀ i, f v (u i) = if i = j then 1 else 0 := by
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := h (fun i ↦ if i = j then 1 else 0)
    exact ⟨v, hv⟩
  choose v hv using hv
  let X : Matrix J (Fin d) D := Matrix.of fun i j ↦ v j i
  obtain ⟨b, C, hb, hC⟩ := exists_matrix_right_denominator e he hfrac X
  refine ⟨b, C, hb, fun i j ↦ he ?_⟩
  rw [map_mul_apply_of_right_denominator e A hC]
  change f (v j) (u i) * e b = _
  rw [hv j i]
  by_cases hij : i = j <;> simp [hij]

/-- A surjective coordinate projection of the division-ring kernel has lifts with
one nonzero denominator in the original ring. -/
theorem exists_projected_kernel (A : Matrix I J R) {d : ℕ} (u : Fin d → J)
    (h : ∀ z : Fin d → D, ∃ y ∈ (Matrix.mulVecBilin D Dᵐᵒᵖ (A.map e)).ker,
      ∀ i, y (u i) = z i) :
    ∃ (b : R) (C : Matrix J (Fin d) R), b ≠ 0 ∧ A * C = 0 ∧
      ∀ i j, C (u i) j = if i = j then b else 0 := by
  let f := Matrix.mulVecBilin D Dᵐᵒᵖ (A.map e)
  have hv (j : Fin d) : ∃ v : J → D, f v = 0 ∧ ∀ i, v (u i) = if i = j then 1 else 0 := by
    obtain ⟨v, hv, hproj⟩ := h (fun i ↦ if i = j then 1 else 0)
    exact ⟨v, hv, hproj⟩
  choose v hv using hv
  let X : Matrix J (Fin d) D := Matrix.of fun i j ↦ v j i
  obtain ⟨b, C, hb, hC⟩ := exists_matrix_right_denominator e he hfrac X
  refine ⟨b, C, hb, ?_, ?_⟩
  · ext i j
    apply he
    rw [map_mul_apply_of_right_denominator e A hC, Matrix.zero_apply, map_zero]
    change f (v j) i * e b = 0
    rw [(hv j).1, Pi.zero_apply, zero_mul]
  · intro i j
    apply he
    rw [hC]
    change v j (u i) * e b = _
    rw [(hv j).2 i]
    by_cases hij : i = j <;> simp [hij]

end SectionConjecture.PartI

/-! # A rank bound from a projected scalar matrix product -/

namespace SectionConjecture.PartI

/-- A projected product equal to a scalar diagonal bounds the rank of the left factor below
by the number of selected rows times the rank of left multiplication by the scalar.
This is the finite-level linear algebra for the rank approximation in draft Lemma 5.2. -/
theorem rank_le_of_projected_mul {K S I J : Type*} [Field K] [Ring S] [Algebra K S]
    [FiniteDimensional K S] [Fintype I] [Fintype J] (A : Matrix I J S) {d : ℕ}
    (u : Fin d → I) (C : Matrix J (Fin d) S) (a : S)
    (h : ∀ i j, (A * C) (u i) j = if i = j then a else 0) :
    d * Module.finrank K (LinearMap.range (Algebra.lmul K S a)) ≤
      Module.finrank K (LinearMap.range (Matrix.mulVecBilin S K A)) := by
  let L := Matrix.mulVecBilin S K A
  let B := Matrix.mulVecBilin S K C
  let P := LinearMap.funLeft K S u
  let f := Algebra.lmul K S a
  let D := f.compLeft (Fin d)
  have heq : D = P.comp (L.comp B) := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change a * v i = (A.mulVec (C.mulVec v)) (u i)
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, h]
  have hD : Module.finrank K (LinearMap.range D) =
      d * Module.finrank K (LinearMap.range f) := by
    dsimp only [D]
    rw [LinearMap.range_compLeft]
    let e : (Submodule.pi (Set.univ : Set (Fin d)) (fun _ ↦ LinearMap.range f)) ≃ₗ[K]
        (Fin d → LinearMap.range f) :=
      { toFun := fun v i ↦ ⟨v.val i, v.prop i (Set.mem_univ i)⟩
        invFun := fun v ↦ ⟨fun i ↦ (v i).val, fun i _ ↦ (v i).prop⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype]
    simp
  rw [← hD, heq, LinearMap.range_comp (L.comp B) P]
  exact (Submodule.finrank_map_le P (LinearMap.range (L.comp B))).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range B L))

end SectionConjecture.PartI
