import SectionConjecture.Standard.GeometricPi1.FiniteFourier
import SectionConjecture.Standard.SurfaceGroup

/-!
# Counting homomorphisms from a surface group

Mednykh's formula: if the irreducible representations of a finite group `G` have dimensions `d i`,
then `|G| · #Hom(Γ_h, G) = ∑ i, d_i ^ 2 (|G| / d_i) ^ (2 h)` (`card_hom_surfaceGroup`).
-/

noncomputable section

open scoped commutatorElement

namespace SectionConjecture.Standard.GeometricPi1

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] [DecidableEq G] in
private theorem sum_comm₅ {T : Type} [Fintype T] (F : G → G → T → T → T → ℂ) :
    ∑ x, ∑ y, ∑ w, ∑ u, ∑ t, F x y w u t = ∑ w, ∑ u, ∑ t, ∑ x, ∑ y, F x y w u t := by
  have h1 : ∑ x, ∑ y, ∑ w, ∑ u, ∑ t, F x y w u t =
      ∑ p : G × G, ∑ q : T × T × T, F p.1 p.2 q.1 q.2.1 q.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [h1, Finset.sum_comm]
  simp only [Fintype.sum_prod_type]

omit [Fintype G] [DecidableEq G] in
/-- Sum of the values of a representation on the products of tuples. -/
theorem sum_prod_ofFn {T A : Type} [Fintype T] [DecidableEq T] [Fintype A]
    (R : G →* Matrix T T ℂ) (c : A → G) (h : ℕ) :
    ∑ f : Fin h → A, R (List.ofFn fun i ↦ c (f i)).prod = (∑ a, R (c a)) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', ← ih, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← (Fin.consEquiv fun _ ↦ A).sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Fin.consEquiv, List.ofFn_succ]

omit [DecidableEq G] in
/-- The sum of a block representation over all commutators is a scalar on each block. -/
theorem sum_commutator {n : ℕ} {d : Fin n → ℕ}
    (R : G →* Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ)
    (hR : ∀ s t t' s', ∑ g, R g s t * R g⁻¹ t' s' =
        if s = s' ∧ t = t' ∧ s.1 = t.1 then (Fintype.card G : ℂ) / d s.1 else 0) :
    ∑ x : G × G, R ⁅x.1, x.2⁆ =
      Matrix.diagonal fun s ↦ ((Fintype.card G : ℂ) / d s.1) ^ 2 := by
  ext s v
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.diagonal_apply]
  have h1 (x y : G) : R ⁅x, y⁆ s v =
      ∑ w, ∑ u, ∑ t : (Σ i, Fin (d i)), (R x s t * R x⁻¹ u w) * (R y t u * R y⁻¹ w v) := by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have h2 : ∑ x : G, ∑ y : G, R ⁅x, y⁆ s v =
      ∑ w : (Σ i, Fin (d i)), ∑ u : (Σ i, Fin (d i)), ∑ t : (Σ i, Fin (d i)),
      (∑ x : G, R x s t * R x⁻¹ u w) * ∑ y : G, R y t u * R y⁻¹ w v := by
    simp only [h1, Finset.sum_mul_sum]
    exact sum_comm₅ _
  rw [h2]
  simp only [hR]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single s, Finset.sum_eq_single s]
  · by_cases h : s = v
    · subst h; simp [sq]
    · simp [h]
  · intro t _ ht; simp [ht]
  · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [ht]
  · simp
  · intro t _ ht
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    simp [ht.symm]
  · simp

/-- Homomorphisms from the surface group as solutions of the surface relation. -/
def homSurfaceGroupEquiv (h : ℕ) :
    (SurfaceGroup h →* G) ≃
      {f : Fin h → G × G // (List.ofFn fun i ↦ ⁅(f i).1, (f i).2⁆).prod = 1} where
  toFun φ := ⟨fun i ↦ (φ (PresentedGroup.of (Sum.inl i)), φ (PresentedGroup.of (Sum.inr i))), by
    have h1 : PresentedGroup.mk {surfaceRelator h} (List.ofFn fun i : Fin h ↦
        ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (Fin h ⊕ Fin h)), FreeGroup.of (Sum.inr i)⁆).prod =
          1 := PresentedGroup.one_of_mem (rels := {surfaceRelator h}) rfl
    have h2 := congrArg φ h1
    rw [map_one, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn] at h2
    simpa [Function.comp_def, map_commutatorElement, PresentedGroup.of] using h2⟩
  invFun f := PresentedGroup.toGroup (f := Sum.elim (fun i ↦ (f.1 i).1) fun i ↦ (f.1 i).2) (by
    rintro _ rfl
    rw [surfaceRelator, map_list_prod, List.map_ofFn]
    simpa [Function.comp_def, map_commutatorElement] using f.2)
  left_inv φ := by
    refine PresentedGroup.ext fun x ↦ ?_
    cases x <;> simp
  right_inv f := by
    refine Subtype.ext (funext fun i ↦ ?_)
    simp

/-- **Mednykh's formula** for the number of homomorphisms from a surface group to a finite
group. -/
theorem card_hom_surfaceGroup {n : ℕ} {d : Fin n → ℕ}
    (R : G →* Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ)
    (hχ : ∀ g, ∑ s, (d s.1 : ℂ) * R g s s = if g = 1 then (Fintype.card G : ℂ) else 0)
    (hR : ∀ s t t' s', ∑ g, R g s t * R g⁻¹ t' s' =
        if s = s' ∧ t = t' ∧ s.1 = t.1 then (Fintype.card G : ℂ) / d s.1 else 0) (h : ℕ) :
    (Fintype.card G : ℂ) * Nat.card (SurfaceGroup h →* G) =
      ∑ i, (d i : ℂ) ^ 2 * ((Fintype.card G : ℂ) / d i) ^ (2 * h) := by
  rw [Nat.card_congr (homSurfaceGroupEquiv h), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  have h1 (f : Fin h → G × G) : (Fintype.card G : ℂ) *
      ((if (List.ofFn fun i ↦ ⁅(f i).1, (f i).2⁆).prod = 1 then 1 else 0 : ℕ) : ℂ) =
      ∑ s, (d s.1 : ℂ) * R (List.ofFn fun i ↦ ⁅(f i).1, (f i).2⁆).prod s s := by
    rw [hχ]; split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 := sum_prod_ofFn R (fun x : G × G ↦ ⁅x.1, x.2⁆) h
  rw [sum_commutator R hR, Matrix.diagonal_pow] at h2
  have h3 (s : Σ i, Fin (d i)) : ∑ f : Fin h → G × G,
      (d s.1 : ℂ) * R (List.ofFn fun i ↦ ⁅(f i).1, (f i).2⁆).prod s s =
      d s.1 * ((Fintype.card G : ℂ) / d s.1) ^ (2 * h) := by
    rw [← Finset.mul_sum, ← Matrix.sum_apply, h2, Matrix.diagonal_apply_eq, Pi.pow_apply, pow_mul]
  simp only [h3, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end SectionConjecture.Standard.GeometricPi1
