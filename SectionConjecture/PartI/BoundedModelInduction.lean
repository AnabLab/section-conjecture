import SectionConjecture.PartI.NatOperator

/-!
# The finite free model by descending induction

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.236–251). Let `X₀ → X₁ → ⋯` be the spaces
underlying a complex of natural operators `Dₙ : C(Xₙ, M) → C(Xₙ₊₁, M)`. Assume that with
coefficients in the residue module `k` its cohomology is finite in each degree and zero in high
degrees. Then there are finite free modules `Rᵖ → R^q → Rʳ` with a map to the complex whose cone is
exact around a given degree for all good coefficients at the same time.

The draft removes a contractible completed subcomplex. Here the quotient is built from
the top degree downwards, one finite free module at a time (`exists_lift_classes`). The
resulting complex is not cut off in low degrees, since Lemma 5.2 uses it only around one degree.
-/

noncomputable section

namespace SectionConjecture.PartI.BoundedModel

variable {R : Type} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

section Cone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

/-- The differential `(c, v) ↦ (D c + e v, B v)` of the cone of a map `e` from finite free modules,
where the differential `B` of the finite free modules has the columns `Bⱼ`. -/
def cone (D : NatOp R X Y) (e : Fin p → C(Y, R)) (B : Fin p → C(Fin q, R)) :
    NatOp R (X ⊕ Fin p) (Y ⊕ Fin q) :=
  (D.outSum (NatOp.ofLin e)).intoSum (NatOp.zero.outSum (NatOp.ofLin B))

omit [IsTopologicalRing R] in
theorem cone_app (D : NatOp R X Y) (e : Fin p → C(Y, R)) (B : Fin p → C(Fin q, R)) {M : Type}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
    [ContinuousSMul R M] (c : C(X, M)) (v : C(Fin p, M)) :
    (cone D e B).app M (glue c v) = glue (D.app M c + lin e v) (lin B v) := by
  simp [cone]

end Cone

variable {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] (D : ∀ n, NatOp R (X n) (X (n + 1)))

/-- A finite free model `Rᵖ → R^q → Rʳ` near the position `n + 1` of the complex `D`: the maps `e`
and `e'` to the complex have a cone which is exact at the position `n + 1`, and every cocycle at
the position `n + 2` is cohomologous to the image of a cycle of the model. Both hold for all good
coefficient modules. The image of a cycle of the model is a cocycle. -/
def HasModel (ℓ n : ℕ) : Prop :=
  ∃ (p q r : ℕ) (B : Fin p → C(Fin q, R)) (C : Fin q → C(Fin r, R)) (e : Fin p → C(X (n + 1), R))
    (e' : Fin q → C(X (n + 2), R)),
    IsComplex (cone (D n) e B) (cone (D (n + 1)) e' C) ∧
    (∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
      [ContinuousSMul R M], IsGood R ℓ M →
      ExactOn (cone (D n) e B) (cone (D (n + 1)) e' C) M ∧
      ∀ c : C(X (n + 2), M), (D (n + 2)).app M c = 0 →
        ∃ y, (cone (D (n + 1)) e' C).app M y = glue c 0) ∧
    ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module R M]
      [ContinuousSMul R M] (w : C(Fin q, M)), lin C w = 0 → (D (n + 2)).app M (lin e' w) = 0

variable {D} {ℓ : ℕ} {k : Type} [AddCommGroup k] [TopologicalSpace k] [DiscreteTopology k]
  [Module R k] [ContinuousSMul R k] [Nontrivial k] [Finite k]

omit [IsTopologicalRing R] in
private theorem lin_elim0 {Y M : Type} [TopologicalSpace Y] [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [Module R M] [ContinuousSMul R M] (e : Fin 0 → C(Y, R))
    (v : Fin 0 → M) : lin e v = 0 := by
  ext; simp [lin_apply]

omit [IsTopologicalRing R] [Finite k] in
/-- Above the cohomological dimension the zero complex is a model. -/
theorem HasModel.of_vanishing (hD : ∀ n, IsComplex (D n) (D (n + 1))) (hs : HasSimple R ℓ k)
    (n : ℕ) (h1 : ExactOn (D n) (D (n + 1)) k) (h2 : ExactOn (D (n + 1)) (D (n + 2)) k) :
    HasModel D ℓ n := by
  refine ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, fun M _ _ _ _ _ w _ ↦ by
    rw [lin_elim0, map_zero]⟩
  · intro M _ _ _ _ _ c
    rw [← glue_parts c, cone_app, cone_app, glue_eq_zero_iff]
    refine ⟨?_, ContinuousMap.ext fun i ↦ i.elim0⟩
    rw [map_add, hD n, zero_add, lin_elim0, lin_elim0, map_zero, zero_add]
  · intro M _ _ _ _ _ hM
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · rw [← glue_parts c, cone_app, glue_eq_zero_iff, lin_elim0, add_zero] at hc
      obtain ⟨y, hy⟩ := ExactOn.of_isGood (hD n) hs h1 M hM _ hc.1
      refine ⟨glue y 0, ?_⟩
      rw [cone_app, lin_elim0, add_zero, hy]
      exact ContinuousMap.ext (by rintro (s | s); exacts [rfl, s.elim0])
    · obtain ⟨y, hy⟩ := ExactOn.of_isGood (hD (n + 1)) hs h2 M hM _ hc
      refine ⟨glue y 0, ?_⟩
      rw [cone_app, lin_elim0, add_zero, hy]
      congr 1

omit [IsTopologicalRing R] [Nontrivial k] in
/-- Adding a finite free module keeps the number of classes modulo `𝔪` finite: for each of the
finitely many vectors `v` in `kᵖ` the cocycles with second component `v` differ by cocycles of
the original complex. -/
theorem finiteClasses_cone {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] {T₀ : NatOp R X₀ X₁} {T₁ : NatOp R X₁ X₂} (hfin : FiniteClasses T₀ T₁ k)
    {p q : ℕ} (e : Fin p → C(X₂, R)) (B : Fin p → C(Fin q, R)) :
    FiniteClasses (T₀.intoSum (NatOp.zero : NatOp R X₀ (Fin p))) (cone T₁ e B) k := by
  classical
  obtain ⟨a, c, hc⟩ := hfin
  let V := Fin p → k
  let good (v : V) : Prop := ∃ x : C(X₁, k), T₁.app k x + lin e v = 0
  let x₀ (v : V) : C(X₁, k) := if h : good v then h.choose else 0
  have hx₀ (v : V) (h : good v) : T₁.app k (x₀ v) + lin e v = 0 := by
    simp only [x₀, dite_eq_left h]
    exact h.choose_spec
  let ε := Finite.equivFin (V × Fin a)
  refine ⟨Nat.card (V × Fin a), fun i ↦ glue (x₀ (ε.symm i).1 + c (ε.symm i).2)
    ⟨(ε.symm i).1, continuous_of_discreteTopology⟩, fun x hx ↦ ?_⟩
  rw [← glue_parts x, cone_app, glue_eq_zero_iff] at hx
  have h1 := hx₀ (sndPart x) ⟨_, hx.1⟩
  obtain ⟨j, y, hy⟩ := hc (fstPart x - x₀ (sndPart x)) (by
    rw [map_sub, sub_eq_zero]; exact add_right_cancel (hx.1.trans h1.symm))
  refine ⟨ε (sndPart x, j), y, ?_⟩
  beta_reduce
  rw [Equiv.symm_apply_apply, NatOp.intoSum_app, NatOp.zero_app]
  nth_rw 1 [← glue_parts x]
  rw [sub_eq_iff_eq_add] at hy
  ext (s | s)
  · have := DFunLike.congr_fun hy s
    simp only [ContinuousMap.add_apply] at this
    simp only [glue_inl, ContinuousMap.add_apply, this]
    abel
  · simp

/-- **The descending step**: a model near the position `n + 2` gives one near `n + 1`. -/
theorem HasModel.pred (hD : ∀ n, IsComplex (D n) (D (n + 1))) (hs : HasSimple R ℓ k)
    (hR : IsGood R ℓ R) (π : R →L[R] k) (hπ : Function.Surjective π) (n : ℕ)
    (hfin : FiniteClasses (D n) (D (n + 1)) k) (h : HasModel D ℓ (n + 1)) : HasModel D ℓ n := by
  obtain ⟨p, q, r, B, C, e, e', hcx, hex, -⟩ := h
  have h01 : IsComplex ((D n).intoSum (NatOp.zero : NatOp R (X n) (Fin p)))
      (cone (D (n + 1)) e B) := by
    intro M _ _ _ _ _ c
    rw [NatOp.intoSum_app, NatOp.zero_app, cone_app, hD n, zero_add, glue_eq_zero_iff]
    exact ⟨lin_zero e, lin_zero B⟩
  obtain ⟨a, f, hf, hfe⟩ := exists_lift_classes h01 hcx hs hR π hπ
    (fun M _ _ _ _ _ hM ↦ (hex M hM).1) (finiteClasses_cone hfin e B)
  have key {M : Type} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
      [Module R M] [ContinuousSMul R M] (y : C(X n ⊕ Fin a, M)) :
      (((D n).intoSum (NatOp.zero : NatOp R (X n) (Fin p))).outSum (NatOp.ofLin f)).app M y =
        (cone (D n) (fun j ↦ fstPart (f j)) fun j ↦ sndPart (f j)).app M y := by
    rw [← glue_parts y, cone_app, NatOp.outSum_app, NatOp.intoSum_app, NatOp.ofLin_app]
    ext (s | s) <;> simp [lin_apply]
  refine ⟨a, p, q, fun j ↦ sndPart (f j), B, fun j ↦ fstPart (f j), e, ?_, ?_, ?_⟩
  · intro M _ _ _ _ _ c
    rw [← key, NatOp.outSum_app, map_add, h01, zero_add, NatOp.ofLin_app, NatOp.app_lin]
    simp only [hf]
    exact zero_lin _
  · intro M _ _ _ _ _ hM
    refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hfe M hM x hx
      exact ⟨y, (key y).symm.trans hy⟩
    · refine (hex M hM).1 (glue c 0) ?_
      rw [cone_app, hc, zero_add, glue_eq_zero_iff]
      exact ⟨lin_zero e', lin_zero C⟩
  · intro M _ _ _ _ _ w hw
    have h := hcx M (glue 0 w)
    rw [cone_app, map_zero, zero_add, hw, cone_app, ContinuousMap.coe_zero, lin_zero, add_zero,
      lin_zero, glue_eq_zero_iff] at h
    exact h.1

/-- **The finite free model** (draft §5, Lemma 5.2, splitglobal.tex l.236–251). A complex of
natural operators whose cohomology with coefficients in the residue module is finite and vanishes
in high degrees has a finite free model near each position, for all good coefficients. -/
theorem exists_hasModel (hD : ∀ n, IsComplex (D n) (D (n + 1))) (hs : HasSimple R ℓ k)
    (hR : IsGood R ℓ R) (π : R →L[R] k) (hπ : Function.Surjective π)
    (hfin : ∀ n, FiniteClasses (D n) (D (n + 1)) k)
    (hvan : ∃ N, ∀ n, N ≤ n → ExactOn (D n) (D (n + 1)) k) (n : ℕ) : HasModel D ℓ n := by
  obtain ⟨N, hN⟩ := hvan
  have h (m : ℕ) : ∀ n, N ≤ n + m → HasModel D ℓ n := by
    induction m with
    | zero => exact fun n hn ↦ HasModel.of_vanishing hD hs n (hN n hn) (hN _ (by omega))
    | succ m ih =>
      exact fun n hn ↦ HasModel.pred hD hs hR π hπ n (hfin n) (ih (n + 1) (by omega))
  exact h N n (by omega)

end SectionConjecture.PartI.BoundedModel
