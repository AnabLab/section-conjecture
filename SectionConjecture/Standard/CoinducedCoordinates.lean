import SectionConjecture.Standard.OrbitShapiro

/-!
# Coset projections for coinduced coefficients

In draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex lines 209–216), the coefficients
over each orbit are induced from the fibre at one point. We split the coefficients
using the given right coset representatives. Inversion labels the resulting projections
by the left cosets, on which the group acts by left translation.
-/

noncomputable section

open CategoryTheory
open scoped Classical

namespace SectionConjecture.Standard.Coinduced

section

variable {R : Type} [CommRing R] [TopologicalSpace R] {G : Type} [Group G]
  {U : Subgroup G} {κ ι : Type} (t : ι → G)
  {Y : TopRep.{0} R G} {W : κ → TopRep.{0} R U}
  (e : Y.V ≃L[R] ((k : κ) → ι → (W k).V))

/-- Keep the part over `c` in each orbit of draft Lemma 5.2 (`lem:approx`). -/
private def projection (c : G ⧸ U) : Y.V →L[R] Y.V :=
  e.symm.toContinuousLinearMap.comp (.pi fun k ↦ .pi fun j ↦
    if (((t j)⁻¹ : G) : G ⧸ U) = c then
      (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj k).comp e.toContinuousLinearMap)
    else 0)

/-- The right coset `U tⱼ` contributes to the fibre at `tⱼ⁻¹ U` in draft Lemma 5.2. -/
private theorem projection_apply (c : G ⧸ U) (y : Y.V) (k : κ) (j : ι) :
    e (projection t e c y) k j =
      if (((t j)⁻¹ : G) : G ⧸ U) = c then e y k j else 0 := by
  simp only [projection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

variable [TopologicalSpace G]
  (π : ∀ k, TopRep.res (permRep.subtypeHom U : U →* G) Y ⟶ W k)
  (ht : ∀ g : G, ∃! j, g * (t j)⁻¹ ∈ U)
  (he : ∀ y k j, e y k j = (π k).hom (Y.ρ (t j) y))

include ht he in
/-- For the fibre decomposition in draft Lemma 5.2, testing at `g` sees only the
projection at `g⁻¹ U`. -/
private theorem test_projection (g : G) (k : κ) (c : G ⧸ U) (y : Y.V) :
    (π k).hom (Y.ρ g (projection t e c y)) =
      if ((g⁻¹ : G) : G ⧸ U) = c then (π k).hom (Y.ρ g y) else 0 := by
  obtain ⟨j, hj, _⟩ := ht g
  let u : U := ⟨_, hj⟩
  have hg : ((g⁻¹ : G) : G ⧸ U) = (((t j)⁻¹ : G) : G ⧸ U) := by
    rw [QuotientGroup.eq, inv_inv]
    exact hj
  have h (v : Y.V) : (π k).hom (Y.ρ g v) = (W k).ρ u (e v k j) := by
    rw [he, show g = (u : G) * t j by simp [u], map_mul]
    exact (π k).hom.isIntertwining u (Y.ρ (t j) v)
  rw [h, h y, projection_apply, hg]
  split_ifs <;> simp

include ht he in
/-- Insert all the fibres over the base point at once (draft Lemma 5.2, lines 209–216). -/
private theorem exists_inclusion :
    ∃ J : ((k : κ) → (W k).V) →L[R] Y.V,
      (∀ k w, (π k).hom (J w) = w k) ∧
      ∀ y, projection t e ((1 : G) : G ⧸ U) y = J (fun k ↦ (π k).hom y) := by
  let J : ((k : κ) → (W k).V) →L[R] Y.V :=
    e.symm.toContinuousLinearMap.comp (.pi fun k ↦ .pi fun j ↦
      if h : t j ∈ U then ((W k).ρ ⟨_, h⟩).comp (.proj k) else 0)
  have hJ (w : (k : κ) → (W k).V) (k : κ) (j : ι) :
      e (J w) k j = if h : t j ∈ U then (W k).ρ ⟨_, h⟩ (w k) else 0 := by
    simp only [J, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  refine ⟨J, ?_, ?_⟩
  · intro k w
    obtain ⟨j, hj, _⟩ := ht 1
    have hmem : t j ∈ U := by simpa using hj
    let u : U := ⟨_, hmem⟩
    apply ((W k).ρ.toRepresentation.apply_bijective u).injective
    change (W k).ρ u ((π k).hom (J w)) = (W k).ρ u (w k)
    rw [← (π k).hom.isIntertwining u]
    change (π k).hom (Y.ρ (t j) (J w)) = _
    rw [← he, hJ, dite_eq_left hmem]
  · intro y
    apply e.injective
    funext k j
    rw [projection_apply, hJ]
    simp only [QuotientGroup.eq, inv_inv, mul_one]
    by_cases h : t j ∈ U
    · rw [ite_eq_left h, dite_eq_left h, he]
      exact (π k).hom.isIntertwining ⟨_, h⟩ y
    · rw [ite_eq_right h, dite_eq_right h]

end

/-- The coefficient splitting for draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex
lines 209–216). The coset projections transform by translation. At the identity coset
the individual fibres split off by mutually orthogonal sections of the given maps. -/
theorem exists_projections {R : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (U : Subgroup G) (_hU : IsOpen (U : Set G)) {κ ι : Type} [Fintype κ] [Finite ι]
    [Fintype (G ⧸ U)]
    (t : ι → G) (ht : ∀ g : G, ∃! j, g * (t j)⁻¹ ∈ U)
    (Y : TopRep.{0} R G) (W : κ → TopRep.{0} R U)
    (π : ∀ k, TopRep.res (permRep.subtypeHom U : U →* G) Y ⟶ W k)
    (e : Y.V ≃L[R] ((k : κ) → ι → (W k).V))
    (he : ∀ y k j, e y k j = (π k).hom (Y.ρ (t j) y)) :
    ∃ (P : (G ⧸ U) → Y.V →L[R] Y.V)
      (s : ∀ k, W k ⟶ TopRep.res (permRep.subtypeHom U : U →* G) Y),
      (∀ (g : G) c y, P (g • c) (Y.ρ g y) = Y.ρ g (P c y)) ∧
      (∀ k, s k ≫ π k = 𝟙 _) ∧ (∀ k l, k ≠ l → s k ≫ π l = 0) ∧
      (∀ y, P ((1 : G) : G ⧸ U) y = (∑ k, π k ≫ s k).hom y) ∧
      (∀ k c y, (π k).hom (P c y) =
        if c = ((1 : G) : G ⧸ U) then (π k).hom y else 0) ∧
      (∀ y, ∑ c, P c (P c y) = y) := by
  let P := projection t e
  let o : G ⧸ U := (1 : G)
  have htest := test_projection t e π ht he
  have hsep (x y : Y.V) (h : ∀ g k, (π k).hom (Y.ρ g x) = (π k).hom (Y.ρ g y)) :
      x = y := by
    apply e.injective
    funext k j
    rw [he, he, h]
  have hcomm (g : G) (c : G ⧸ U) (y : Y.V) : P (g • c) (Y.ρ g y) = Y.ρ g (P c y) := by
    apply hsep
    intro a k
    have hmul (z : Y.V) : Y.ρ a (Y.ρ g z) = Y.ρ (a * g) z := by rw [map_mul]; rfl
    have hc : (((a * g)⁻¹ : G) : G ⧸ U) = g⁻¹ • ((a⁻¹ : G) : G ⧸ U) := by
      rw [mul_inv_rev]
      rfl
    rw [htest, hmul, hmul, htest, hc]
    exact if_congr inv_smul_eq_iff.symm rfl rfl
  obtain ⟨J, hπJ, ho⟩ := exists_inclusion t e π ht he
  have hfix (w : (k : κ) → (W k).V) : P o (J w) = J w := by
    rw [ho]
    simp only [hπJ]
  have hJ (u : U) (w : (k : κ) → (W k).V) :
      J (fun k ↦ (W k).ρ u (w k)) = Y.ρ (u : G) (J w) := by
    calc
      _ = P o (Y.ρ (u : G) (J w)) := by
        rw [ho]
        apply congrArg J
        funext k
        exact (congrArg ((W k).ρ u) (hπJ k w).symm).trans
          ((π k).hom.isIntertwining u (J w)).symm
      _ = _ := by
        have hu := hcomm (u : G) o (J w)
        rw [Shapiro.smul_base, hfix] at hu
        exact hu
  let s (k : κ) : W k ⟶ TopRep.res (permRep.subtypeHom U : U →* G) Y :=
    TopRep.ofHom
      { toContinuousLinearMap := J.comp (.single R (fun l ↦ (W l).V) k)
        isIntertwining' := fun u ↦ ContinuousLinearMap.ext fun w ↦ by
          change J (Pi.single k ((W k).ρ u w)) = Y.ρ (u : G) (J (Pi.single k w))
          rw [← hJ]
          exact congrArg J (Pi.single_op (fun l ↦ (W l).ρ u) (fun _ ↦ map_zero _) k w) }
  refine ⟨P, s, hcomm, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun w ↦ ?_))
    change (π k).hom (J (Pi.single k w)) = w
    rw [hπJ, Pi.single_eq_same]
  · intro k l h
    refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun w ↦ ?_))
    change (π l).hom (J (Pi.single k w)) = 0
    rw [hπJ, Pi.single_eq_of_ne h.symm]
  · intro y
    rw [ho, TopRep.sum_hom_apply]
    exact (J.sum_comp_single R (fun k ↦ (W k).V) (fun k ↦ (π k).hom y)).symm
  · intro k c y
    have h := htest 1 k c y
    rw [inv_one, map_one] at h
    exact h.trans (if_congr eq_comm rfl rfl)
  · intro y
    apply hsep
    intro g k
    rw [map_sum, map_sum]
    simp [P, htest]

end SectionConjecture.Standard.Coinduced
