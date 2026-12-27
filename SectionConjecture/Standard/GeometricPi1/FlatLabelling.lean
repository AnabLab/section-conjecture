import SectionConjecture.Standard.GeometricPi1.FiniteFourier

/-!
# Counting flat labellings of a triangulated surface

A closed oriented triangulated surface is given by a finite set `ι` of triangles and a fixed point
free involution `α` of the set `ι × Fin 3` of oriented edges. The edge `(i, a)` goes from the
corner `a` to the corner `a + 1` of the triangle `i`, and it is glued to `α (i, a)` with the
orientation reversed. A flat labelling with values in a finite group `G` assigns to every oriented
edge an element of `G`, inverse on glued edges, with product `1` around every triangle.

If the surface is connected and has `V` vertices, `E` edges and `F` triangles, then
`|G| ^ F · #flat = ∑ i, d_i ^ (V + F) (|G| / d_i) ^ E`, where the `d_i` are the dimensions of the
irreducible representations of `G` (`card_isFlat`). So the number depends only on `V`, `E`, `F`.
-/

noncomputable section

namespace SectionConjecture.Standard.GeometricPi1

variable {ι G V : Type} [Group G]

/-- The next oriented edge around a triangle. -/
def nextEdge (d : ι × Fin 3) : ι × Fin 3 := (d.1, d.2 + 1)

/-- Labels of the oriented edges that are inverse on glued edges. -/
def IsAntisymm (α : ι × Fin 3 → ι × Fin 3) (l : ι × Fin 3 → G) : Prop := ∀ d, l (α d) = (l d)⁻¹

/-- Flat labellings: inverse on glued edges, with product `1` around every triangle. -/
def IsFlat (α : ι × Fin 3 → ι × Fin 3) (l : ι × Fin 3 → G) : Prop :=
  IsAntisymm α l ∧ ∀ i, l (i, 0) * l (i, 1) * l (i, 2) = 1

section Orientation

variable {D : Type} [Fintype D] [Fintype G] [DecidableEq D] [DecidableEq G]

/-- Antisymmetric functions are the functions on a set `P` of representatives. -/
def antisymmEquiv {α : D → D} (hα : Function.Involutive α) (P : D → Prop) [DecidablePred P]
    (hP : ∀ d, P (α d) ↔ ¬ P d) :
    {l : D → G // ∀ d, l (α d) = (l d)⁻¹} ≃ ({d // P d} → G) where
  toFun l d := l.1 d
  invFun f := ⟨fun d ↦ if h : P d then f ⟨d, h⟩ else (f ⟨α d, (hP d).mpr h⟩)⁻¹, fun d ↦ by
    by_cases h : P d
    · have h' : ¬ P (α d) := fun h' ↦ (hP d).mp h' h
      simp [h, h', hα d]
    · have h' : P (α d) := (hP d).mpr h
      simp [h, h']⟩
  left_inv l := by
    refine Subtype.ext (funext fun d ↦ ?_)
    by_cases h : P d
    · simp [h]
    · simp [h, l.2 d]
  right_inv f := by
    funext d
    simp [d.2]

/-- Fubini for sums over antisymmetric functions. -/
theorem sum_antisymm {α : D → D} (hα : Function.Involutive α) (P : D → Prop) [DecidablePred P]
    (hP : ∀ d, P (α d) ↔ ¬ P d) (M : D → G → ℂ) :
    ∑ l : {l : D → G // ∀ d, l (α d) = (l d)⁻¹}, ∏ d, M d (l.1 d) =
      ∏ e : {d // P d}, ∑ g, M e g * M (α e) g⁻¹ := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← (antisymmEquiv hα P hP).sum_comp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← Fintype.prod_subtype_mul_prod_subtype P]
  congr 1
  let e : {d // P d} ≃ {d // ¬ P d} :=
    { toFun d := ⟨α d, fun h ↦ (hP d).mp h d.2⟩
      invFun d := ⟨α d, (hP d).mpr d.2⟩
      left_inv d := Subtype.ext (hα d)
      right_inv d := Subtype.ext (hα d) }
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  change M (α d) (l.1 (α d)) = _
  rw [l.2]
  rfl

omit [DecidableEq D] in
/-- A fixed point free involution of a finite set has a set of representatives. -/
theorem exists_orientation {α : D → D} (hα : Function.Involutive α) (hf : ∀ d, α d ≠ d) :
    ∃ P : D → Prop, ∀ d, P (α d) ↔ ¬ P d := by
  let e := Fintype.equivFin D
  refine ⟨fun d ↦ e d < e (α d), fun d ↦ ?_⟩
  change e (α d) < e (α (α d)) ↔ ¬ e d < e (α d)
  rw [hα d, not_lt]
  exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h fun h' ↦ hf d (e.injective h')⟩

omit [DecidableEq D] in
theorem card_orientation {α : D → D} (hα : Function.Involutive α) (P : D → Prop)
    [DecidablePred P] (hP : ∀ d, P (α d) ↔ ¬ P d) :
    2 * Fintype.card {d // P d} = Fintype.card D := by
  have h : Fintype.card {d // P d} = Fintype.card {d // ¬ P d} := Fintype.card_congr
    { toFun d := ⟨α d, fun h ↦ (hP d).mp h d.2⟩
      invFun d := ⟨α d, (hP d).mpr d.2⟩
      left_inv d := Subtype.ext (hα d)
      right_inv d := Subtype.ext (hα d) }
  rw [← Fintype.card_congr (Equiv.sumCompl P), Fintype.card_sum, ← h, two_mul]

end Orientation

variable [Fintype ι] [Fintype G] [Fintype V] [DecidableEq G] {n : ℕ} {d : Fin n → ℕ}

/-- **The number of flat labellings** of a closed connected oriented triangulated surface, in terms
of the numbers of its vertices, edges and triangles. -/
theorem card_isFlat [Nonempty ι]
    (R : G →* Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℂ)
    (hχ : ∀ g, ∑ s, (d s.1 : ℂ) * R g s s = if g = 1 then (Fintype.card G : ℂ) else 0)
    (hR : ∀ s t t' s', ∑ g, R g s t * R g⁻¹ t' s' =
        if s = s' ∧ t = t' ∧ s.1 = t.1 then (Fintype.card G : ℂ) / d s.1 else 0)
    {α : ι × Fin 3 → ι × Fin 3} (hα : Function.Involutive α) (hf : ∀ e, α e ≠ e)
    (v : ι × Fin 3 → V) (hv : Function.Surjective v)
    (hv₁ : ∀ e, v (nextEdge (α e)) = v e)
    (hv₂ : ∀ (X : Type) (a : ι × Fin 3 → X), (∀ e, a (nextEdge (α e)) = a e) →
      ∃ b : V → X, a = b ∘ v)
    (hconn : ∀ (X : Type) (b : ι → X), (∀ e, b (α e).1 = b e.1) → ∀ i j, b i = b j) (E : ℕ)
    (hE : 2 * E = 3 * Fintype.card ι) :
    (Fintype.card G : ℂ) ^ Fintype.card ι * Nat.card {l : ι × Fin 3 → G // IsFlat α l} =
      ∑ i, (d i : ℂ) ^ (Fintype.card V + Fintype.card ι) * ((Fintype.card G : ℂ) / d i) ^ E := by
  classical
  let T := Σ i, Fin (d i)
  obtain ⟨P, hP⟩ := exists_orientation hα hf
  have hPE : Fintype.card {e // P e} = E := by
    have := card_orientation hα P hP
    rw [Fintype.card_prod, Fintype.card_fin] at this
    omega
  -- Expand the relation at every triangle into matrix coefficients.
  have h1 (l : ι × Fin 3 → G) :
      (∏ i, if l (i, 0) * l (i, 1) * l (i, 2) = 1 then (Fintype.card G : ℂ) else 0) =
        ∑ a : ι → Fin 3 → T, (∏ i, (d (a i 0).1 : ℂ)) *
          ∏ e : ι × Fin 3, R (l e) (a e.1 e.2) (a e.1 (e.2 + 1)) := by
    have h2 (i : ι) : (if l (i, 0) * l (i, 1) * l (i, 2) = 1 then (Fintype.card G : ℂ) else 0) =
        ∑ s : Fin 3 → T, (d (s 0).1 : ℂ) * ∏ j, R (l (i, j)) (s j) (s (j + 1)) := by
      rw [← hχ, ← (Fin.consEquiv fun _ : Fin 3 ↦ T).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← (Fin.consEquiv fun _ : Fin 2 ↦ T).sum_comp, Fintype.sum_prod_type, map_mul, map_mul,
        Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← (Fin.consEquiv fun _ : Fin 1 ↦ T).sum_comp, Fintype.sum_prod_type, Matrix.mul_apply,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [Fin.prod_univ_three, Fin.consEquiv, mul_assoc]
      exact .inl (.inl rfl)
    simp only [h2]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_mul_distrib, Fintype.prod_prod_type]
  let A := {l : ι × Fin 3 → G // ∀ e, l (α e) = (l e)⁻¹}
  have h3 : (Fintype.card G : ℂ) ^ Fintype.card ι * Nat.card {l : ι × Fin 3 → G // IsFlat α l} =
      ∑ l : A, ∏ i, if l.1 (i, 0) * l.1 (i, 1) * l.1 (i, 2) = 1 then (Fintype.card G : ℂ)
        else 0 := by
    have e : {l : ι × Fin 3 → G // IsFlat α l} ≃
        {l : A // ∀ i, l.1 (i, 0) * l.1 (i, 1) * l.1 (i, 2) = 1} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases h : ∀ i, l.1 (i, 0) * l.1 (i, 1) * l.1 (i, 2) = 1
    · simp [h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp [h]
  -- Sum over the labels: only the index functions that are constant at the vertices remain.
  let good (a : ι → Fin 3 → T) : Prop := ∀ e : ι × Fin 3,
    a e.1 e.2 = a (nextEdge (α e)).1 (nextEdge (α e)).2 ∧ (a e.1 e.2).1 = (a e.1 (e.2 + 1)).1
  have h4 (a : ι → Fin 3 → T) :
      ∑ l : A, ∏ e : ι × Fin 3, R (l.1 e) (a e.1 e.2) (a e.1 (e.2 + 1)) =
        if good a then ∏ e : {e // P e}, (Fintype.card G : ℂ) / d (a e.1.1 e.1.2).1 else 0 := by
    rw [sum_antisymm hα P hP fun e g ↦ R g (a e.1 e.2) (a e.1 (e.2 + 1))]
    simp only [hR]
    split_ifs with h
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [ite_eq_left]
      refine ⟨(h e).1, ?_, (h e).2⟩
      have := (h (α e)).1
      rw [hα] at this
      exact this.symm
    · by_contra hne
      have h5 (e : ι × Fin 3) (he : P e) := by
        by_contra hc
        exact hne (Finset.prod_eq_zero (Finset.mem_univ (⟨e, he⟩ : {e // P e})) (ite_eq_right hc))
      refine h fun e ↦ ?_
      by_cases he : P e
      · exact ⟨(h5 e he).1, (h5 e he).2.2⟩
      · obtain ⟨h6, h7, h8⟩ := h5 (α e) ((hP e).mpr he)
        rw [hα] at h6 h7
        refine ⟨h7.symm, ?_⟩
        rw [← h7, ← h8, h6]
  rw [h3]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h4]
  -- These index functions are given by a block and an index of this block at every vertex.
  let j (x : Σ i, V → Fin (d i)) : ι → Fin 3 → T := fun i a ↦ ⟨x.1, x.2 (v (i, a))⟩
  have hj : Function.Injective j := by
    rintro ⟨i, x⟩ ⟨i', x'⟩ h
    have h5 (e : ι × Fin 3) : (⟨i, x (v e)⟩ : T) = ⟨i', x' (v e)⟩ := congrFun (congrFun h e.1) e.2
    obtain rfl : i = i' := congrArg Sigma.fst (h5 (Classical.arbitrary _))
    congr 1
    funext w
    obtain ⟨e, rfl⟩ := hv w
    simpa using h5 e
  have hgood (x) : good (j x) := fun e ↦ ⟨by simp only [j]; rw [← hv₁ e], rfl⟩
  have hrange (a) (ha : good a) : a ∈ Set.range j := by
    obtain ⟨b, hb⟩ := hv₂ T (fun e ↦ a e.1 e.2) fun e ↦ (ha e).1.symm
    have hb' (i c) : a i c = b (v (i, c)) := congrFun hb (i, c)
    have h5 (i : ι) (c : Fin 3) : (a i c).1 = (a i 0).1 := by
      have h6 := (ha (i, 0)).2
      have h7 := (ha (i, 1)).2
      fin_cases c
      · rfl
      · exact h6.symm
      · exact (h6.trans h7).symm
    have h6 (e : ι × Fin 3) : (a (α e).1 0).1 = (a e.1 0).1 := by
      have h7 := congrArg Sigma.fst (ha e).1
      rw [← h5 (α e).1 (nextEdge (α e)).2, ← h5 e.1 e.2]
      exact h7.symm
    let i₀ := (a (Classical.arbitrary ι) 0).1
    have h7 (w : V) : (b w).1 = i₀ := by
      obtain ⟨e, rfl⟩ := hv w
      rw [← hb' e.1 e.2, h5]
      exact hconn _ (fun i ↦ (a i 0).1) h6 _ _
    have h8 (w : V) : ∃ y : Fin (d i₀), (⟨i₀, y⟩ : T) = b w := by
      rw [← h7 w]
      exact ⟨(b w).2, rfl⟩
    choose y hy using h8
    exact ⟨⟨i₀, y⟩, funext fun i ↦ funext fun c ↦ (hy _).trans (hb' i c).symm⟩
  rw [← Fintype.sum_of_injective j hj
    (fun x ↦ (d x.1 : ℂ) ^ Fintype.card ι * ((Fintype.card G : ℂ) / d x.1) ^ E) _
    (fun a ha ↦ by rw [ite_eq_right fun h ↦ ha (hrange a h), mul_zero]) fun x ↦ ?_]
  · simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [ite_eq_left (hgood x)]
    simp [j, hPE, div_pow]

end SectionConjecture.Standard.GeometricPi1
