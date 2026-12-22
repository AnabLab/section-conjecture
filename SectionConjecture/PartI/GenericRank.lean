import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import SectionConjecture.AbelianVarieties.Transcendence

/-!
# Generic rank of a linear space of matrices

Proposition 7.4 (`prop:omit`) uses the maximum rank `r_*` of the column
span of a tuple in `E = Lie H`. It needs two facts about it.

* At any prime the rank is at most `r_*`, "by the minors"
  (`rank_sum_smul_le`).
* A tuple that is generic over `ℚ̄` in `E` has rank exactly `r_*`. The
  rank of any specialization is at most the rank at the generic point,
  which gives (7.rankcut).

We prove both for matrices `∑ t, c t • e t`. Here `e` is a family of
matrices over `k`, and the coefficients `c` lie in an arbitrary extension
field. The proof uses the minor characterization of rank
(`le_rank_iff_exists_det_ne_zero`), which we prove first.
-/

open Matrix Module

namespace SectionConjecture.PartI

noncomputable section

section Minors

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] [Fintype n] in
/-- A nonzero `r × r` minor makes its `r` columns linearly independent. -/
theorem linearIndependent_col_of_det_ne_zero {r : ℕ} (A : Matrix m n K) (i : Fin r → m)
    (j : Fin r → n) (h : (A.submatrix i j).det ≠ 0) :
    LinearIndependent K (A.col ∘ j) := by
  have hu : IsUnit (A.submatrix i j) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have hli := linearIndependent_cols_iff_isUnit.2 hu
  refine LinearIndependent.of_comp (LinearMap.funLeft K K i) ?_
  convert hli using 1
  ext t s
  rfl

omit [Fintype n] in
/-- `r` linearly independent columns have a nonzero `r × r` minor. -/
theorem exists_det_ne_zero_of_linearIndependent {r : ℕ} (A : Matrix m n K) (j : Fin r → n)
    (hj : LinearIndependent K (A.col ∘ j)) :
    ∃ i : Fin r → m, (A.submatrix i j).det ≠ 0 := by
  classical
  set B : Matrix m (Fin r) K := A.submatrix id j with hBdef
  have hB : LinearIndependent K B.col := hj
  have hrank : Bᵀ.rank = r := by
    rw [rank_transpose, rank_eq_finrank_span_cols, finrank_span_eq_card hB, Fintype.card_fin]
  have hspan : Submodule.span K (Set.range B.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [rank_eq_finrank_span_cols, col_transpose] at hrank
    rw [hrank, finrank_fin_fun]
  obtain ⟨κ, a, ha, haspan, hali⟩ := exists_linearIndependent' K B.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Basis κ K (Fin r → K) :=
    Basis.mk hali (by rw [haspan, hspan])
  have hκ : Fintype.card κ = r := by
    rw [← finrank_eq_card_basis b, finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  refine ⟨a ∘ e, ?_⟩
  have hrow : LinearIndependent K (A.submatrix (a ∘ e) j).row :=
    hali.comp e e.injective
  exact (isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1
    (linearIndependent_rows_iff_isUnit.1 hrow)))

/-- The rank of a matrix over a field is at least `r` if and only if some
`r × r` minor is nonzero. -/
theorem le_rank_iff_exists_det_ne_zero {r : ℕ} (A : Matrix m n K) :
    r ≤ A.rank ↔ ∃ (i : Fin r → m) (j : Fin r → n), (A.submatrix i j).det ≠ 0 := by
  classical
  constructor
  · intro hr
    obtain ⟨κ, a, ha, haspan, hali⟩ := exists_linearIndependent' K A.col
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hκ : Fintype.card κ = A.rank := by
      rw [rank_eq_finrank_span_cols, ← haspan, finrank_span_eq_card hali]
    obtain ⟨f⟩ : Nonempty (Fin r ↪ κ) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hκ]; exact hr)
    obtain ⟨i, hi⟩ := exists_det_ne_zero_of_linearIndependent A (a ∘ f)
      (hali.comp f f.injective)
    exact ⟨i, a ∘ f, hi⟩
  · rintro ⟨i, j, h⟩
    have hli := linearIndependent_col_of_det_ne_zero A i j h
    have hle := linearIndependent_iff_card_le_finrank_span.1 hli
    rw [Fintype.card_fin] at hle
    rw [rank_eq_finrank_span_cols]
    exact hle.trans (Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _)))

end Minors

section Specialization

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Rank can only drop under specialization: the image of a matrix under a
ring map to a field has rank at most its image under an injective ring map
to another field. -/
theorem rank_map_le_rank_map {R L₁ L₂ : Type*} [CommRing R] [Field L₁] [Field L₂]
    (M : Matrix m n R) (φ : R →+* L₁) (hφ : Function.Injective φ) (ψ : R →+* L₂) :
    (M.map ψ).rank ≤ (M.map φ).rank := by
  classical
  obtain ⟨i, j, h⟩ := (le_rank_iff_exists_det_ne_zero (M.map ψ)).1 le_rfl
  refine (le_rank_iff_exists_det_ne_zero (M.map φ)).2 ⟨i, j, ?_⟩
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h ⊢
  have h0 : (M.submatrix i j).det ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  exact (map_ne_zero_iff φ hφ).2 h0

variable {k L₁ L₂ : Type*} [Field k] [Field L₁] [Field L₂] [Algebra k L₁] [Algebra k L₂]

/-- The generic matrix of the family `e` over the polynomial ring in the
coefficients. -/
def genericMatrix {d : ℕ} (e : Fin d → Matrix m n k) : Matrix m n (MvPolynomial (Fin d) k) :=
  ∑ t, (MvPolynomial.X t : MvPolynomial (Fin d) k) • (e t).map (algebraMap k (MvPolynomial (Fin d) k))

omit [Fintype m] [Fintype n] in
theorem genericMatrix_map {L : Type*} [Field L] [Algebra k L] {d : ℕ}
    (e : Fin d → Matrix m n k) (c : Fin d → L) :
    (genericMatrix e).map (MvPolynomial.aeval c) = ∑ t, c t • (e t).map (algebraMap k L) := by
  ext a b
  simp [genericMatrix, Matrix.sum_apply, map_sum]

/-- Proposition 7.4, "at any prime the rank is at most `r_*`, by the minors":
specializing algebraically independent coefficients cannot raise the rank. -/
theorem rank_sum_smul_le {d : ℕ} (e : Fin d → Matrix m n k) {c : Fin d → L₁}
    (hc : AlgebraicIndependent k c) (c' : Fin d → L₂) :
    (∑ t, c' t • (e t).map (algebraMap k L₂)).rank ≤
      (∑ t, c t • (e t).map (algebraMap k L₁)).rank := by
  rw [← genericMatrix_map, ← genericMatrix_map]
  exact rank_map_le_rank_map (genericMatrix e) (MvPolynomial.aeval c).toRingHom hc
    (MvPolynomial.aeval c').toRingHom

end Specialization

section Generic

open IntermediateField Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- `d` coefficients generating a field of transcendence degree at least `d`
are algebraically independent. -/
theorem algebraicIndependent_of_le_trdeg {d : ℕ} (c : Fin d → L)
    (h : (d : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range c))) :
    AlgebraicIndependent k c := by
  let A := Algebra.adjoin k (Set.range c)
  let x : Fin d → A := fun t => ⟨c t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range x) = ⊤ := by
    have hx : Set.range x = ((↑) : A → L) ⁻¹' Set.range c := by
      ext ⟨a, ha⟩
      simp [x, Subtype.ext_iff]
    rw [hx]
    exact Algebra.adjoin_adjoin_coe_preimage
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ Algebra.adjoin k (Set.range x) := by rw [htop]; trivial
    exact (isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range x)))
  have htr : Algebra.trdeg k (adjoin k (Set.range c)) = Algebra.trdeg k A := by
    rw [← trdeg_add_eq k (Algebra.adjoin k (Set.range c)),
      trdeg_eq_zero (R := Algebra.adjoin k (Set.range c)), add_zero]
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x
    (by rw [mk_fintype, Fintype.card_fin, ← htr, lift_natCast]; simpa using h)
  exact hb.1.map' (f := A.val) Subtype.val_injective

end Generic


section Count

open IntermediateField Cardinal

-- `AV.trdeg_le_add` is stated for fields in `Type`.
variable {k L L₁ : Type} [Field k] [Field L] [Algebra k L] [Field L₁] [Algebra k L₁]
variable {m n : Type*} [Fintype m] [Fintype n]

/-- The entries of a matrix. -/
def entries (x : Matrix m n L) : Set L := Set.range fun ab : m × n => x ab.1 ab.2

omit [Fintype m] [Fintype n] in
theorem entries_subset_adjoin {d : ℕ} (e : Fin d → Matrix m n k) (c : Fin d → L) :
    entries (∑ t, c t • (e t).map (algebraMap k L)) ⊆ adjoin k (Set.range c) := by
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact sum_mem fun t _ => mul_mem (subset_adjoin _ _ ⟨t, rfl⟩) (IntermediateField.algebraMap_mem _ _)

omit [Fintype m] [Fintype n] in
/-- A tuple in the span of `e` that is generic, in the sense that its entries
have transcendence degree at least `d`, has algebraically independent
coefficients. -/
theorem algebraicIndependent_of_le_trdeg_entries {d : ℕ} (e : Fin d → Matrix m n k)
    (c : Fin d → L)
    (h : (d : Cardinal) ≤ Algebra.trdeg k (adjoin k (entries (∑ t, c t • (e t).map
      (algebraMap k L))))) :
    AlgebraicIndependent k c := by
  refine algebraicIndependent_of_le_trdeg c (h.trans ?_)
  have hle := adjoin_le_iff.2 (entries_subset_adjoin e c)
  exact trdeg_le_of_injective (inclusion hle) (inclusion hle).injective

omit [Fintype m] in
/-- General form of `trdeg_le_of_mem_span`: any intermediate field inside the
field generated by `S`, the `d` elements `c`, the entries of `x` and `v` has
transcendence degree at most that of `S` plus `d` plus the rank of `x`. -/
theorem trdeg_le_of_mem_span_of_le {d : ℕ} (S : Set L) (x : Matrix m n L) (c : Fin d → L)
    (hx : entries x ⊆ adjoin k (Set.range c)) (v : m → L)
    (hv : v ∈ Submodule.span L (Set.range x.col)) (F : IntermediateField k L)
    (hF : F ≤ adjoin k (S ∪ Set.range c ∪ entries x ∪ Set.range v)) :
    Algebra.trdeg k F ≤ Algebra.trdeg k (adjoin k S) + d + x.rank := by
  classical
  obtain ⟨κ, a, ha, haspan, hali⟩ := exists_linearIndependent' L x.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = x.rank := by
    rw [rank_eq_finrank_span_cols, ← haspan, finrank_span_eq_card hali]
  rw [← haspan] at hv
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hv
  let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let y : Fin (d + Fintype.card κ) → L := Fin.append c (w ∘ eκ)
  have hc : ∀ t, c t ∈ Set.range y := fun t => ⟨Fin.castAdd _ t, by simp [y]⟩
  have hw' : ∀ i, w i ∈ Set.range y := fun i =>
    ⟨Fin.natAdd d (eκ.symm i), by simp [y]⟩
  let E := adjoin k S
  let T : IntermediateField E L := adjoin E (Set.range y)
  have hE : ∀ u ∈ E, u ∈ T := fun u hu => by
    simpa using T.algebraMap_mem (⟨u, hu⟩ : E)
  have hcT : adjoin k (Set.range c) ≤ T.restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨t, rfl⟩
    exact (IntermediateField.mem_restrictScalars k).2 (subset_adjoin E (Set.range y) (hc t))
  have hxT : ∀ i j, x i j ∈ T := fun i j =>
    (IntermediateField.mem_restrictScalars k).1 (hcT (hx ⟨(i, j), rfl⟩))
  have hle : F ≤ T.restrictScalars k := by
    refine hF.trans ?_
    rw [adjoin_le_iff]
    rintro u (((hu | ⟨t, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨i, rfl⟩)
    · exact (IntermediateField.mem_restrictScalars k).2 (hE u (subset_adjoin k S hu))
    · exact hcT (subset_adjoin k _ ⟨t, rfl⟩)
    · exact (IntermediateField.mem_restrictScalars k).2 (hxT i j)
    · refine (IntermediateField.mem_restrictScalars k).2 ?_
      rw [← hw]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_mem fun b _ => mul_mem (subset_adjoin E (Set.range y) (hw' b)) (hxT i (a b))
  have halg : ∀ u ∈ F, IsAlgebraic (adjoin (adjoin k S) (Set.range y)) u := by
    intro u hu
    have h := isAlgebraic_algebraMap (R := T) (A := L) ⟨u, hle hu⟩
    exact h
  have key := AV.trdeg_le_add (adjoin k S) F y halg
  rw [hκ] at key
  rw [add_assoc]
  exact_mod_cast key

omit [Fintype m] in
/-- The upper bound in the proof of Proposition 7.4 (`prop:omit`). Adjoin to
a field generated by `S` the entries of a matrix `x` whose entries lie in the
field generated by `d` elements, and a vector `v` in the span of the columns of
`x`. This raises the transcendence degree by at most `d` plus the rank of `x`. -/
theorem trdeg_le_of_mem_span {d : ℕ} (S : Set L) (x : Matrix m n L) (c : Fin d → L)
    (hx : entries x ⊆ adjoin k (Set.range c)) (v : m → L)
    (hv : v ∈ Submodule.span L (Set.range x.col)) :
    Algebra.trdeg k (adjoin k (S ∪ entries x ∪ Set.range v)) ≤
      Algebra.trdeg k (adjoin k S) + d + x.rank :=
  trdeg_le_of_mem_span_of_le S x c hx v hv _ (adjoin.mono _ _ _ (by
    rintro u ((hu | hu) | hu)
    · exact Or.inl (Or.inl (Or.inl hu))
    · exact Or.inl (Or.inr hu)
    · exact Or.inr hu))

/-- The linear-algebra core of Proposition 7.4 (`prop:omit`).

At `p` the tuple `∑ c t • e t` is generic in the span of `e`. At another
prime the tuple is `∑ c' t • e t`, and `v` lies in the span of its columns.
Then adjoining the entries and `v` to a field generated by `S` raises the
transcendence degree by at most `d` plus the rank at `p`. In the draft,
`S` holds the coordinates of `Q`, `v = log Q`, `d = dim H`, and the rank at
`p` is `r_* = dim B − δ_p` by (7.rankcut). -/
theorem trdeg_le_of_generic {d : ℕ} (e : Fin d → Matrix m n k) (c : Fin d → L₁)
    (hc : (d : Cardinal) ≤ Algebra.trdeg k (adjoin k (entries (∑ t, c t • (e t).map
      (algebraMap k L₁)))))
    (S : Set L) (c' : Fin d → L) (v : m → L)
    (hv : v ∈ Submodule.span L (Set.range (∑ t, c' t • (e t).map (algebraMap k L)).col)) :
    Algebra.trdeg k (adjoin k (S ∪ entries (∑ t, c' t • (e t).map (algebraMap k L)) ∪
        Set.range v)) ≤
      Algebra.trdeg k (adjoin k S) + d + (∑ t, c t • (e t).map (algebraMap k L₁)).rank := by
  refine (trdeg_le_of_mem_span S _ c' (entries_subset_adjoin e c') v hv).trans ?_
  gcongr
  exact rank_sum_smul_le e (algebraicIndependent_of_le_trdeg_entries e c hc) c'

end Count

end

end SectionConjecture.PartI
