import Mathlib.RingTheory.MvPowerSeries.Rename
import SectionConjecture.Phase2.FiniteProjection.Factor

/-!
# Formal parameters of a product of cones

Let `φ l` be formal parameters of the cones `V l`, for finitely many factors `l`, and put the
variables of the factors in separate blocks. A form in the coordinates of all factors, homogeneous
in each block, vanishes on the product of the cones if and only if it vanishes after substitution
of the parameters (`aeval_blockSeries_eq_zero`, `aeval_eq_zero_of_blockSeries`). This is used for
the sections on the product in §8 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`08-cut.tex`, lines 47–104).
-/

open MvPolynomial

namespace SectionConjecture.Phase2.FiniteProjection

variable {k σ : Type} [Field k]

/-- A polynomial which is homogeneous of degree `D l` in the variables of each block `l`. -/
def IsMultiform {R : Type*} [CommSemiring R] [Fintype σ] {t : ℕ} (D : Fin t → ℕ)
    (P : MvPolynomial (Fin t × σ) R) : Prop :=
  ∀ a ∈ P.support, ∀ l, ∑ j, a (l, j) = D l

/-- The value of a multihomogeneous polynomial when each block is multiplied by a scalar. -/
theorem IsMultiform.aeval_mul [Fintype σ] {t : ℕ} {D : Fin t → ℕ}
    {P : MvPolynomial (Fin t × σ) k} (hP : IsMultiform D P) {A : Type*} [CommRing A] [Algebra k A]
    (c : Fin t → A) (x : Fin t × σ → A) :
    aeval (fun q => c q.1 * x q) P = (∏ l, c l ^ D l) * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have : ∏ q : Fin t × σ, c q.1 ^ a q = ∏ l, c l ^ D l := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← hP a ha l]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun j => a (l, j)) (c l)
  simp only [mul_pow, Finset.prod_mul_distrib, this]
  ring

/-- Relations with coefficients in an algebra `B` that hold at the points of `V` hold at each
zero of the ideal of `V` with values in `B`. -/
theorem aeval_eq_zero_of_forall_mem {B : Type*} [CommRing B] [Algebra k B] {V : Set (σ → k)}
    {R : MvPolynomial σ B} (hR : ∀ w ∈ V, aeval (fun j => algebraMap k B (w j)) R = 0)
    {u : σ → B} (hu : ∀ P ∈ vanishingIdeal k V, aeval u P = 0) : aeval u R = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k B
  let Rc (i) : MvPolynomial σ k := ∑ α ∈ R.support, monomial α (b.repr (R.coeff α) i)
  have h1 (i) (w : σ → k) :
      aeval w (Rc i) = b.repr (aeval (fun j => algebraMap k B (w j)) R) i := by
    rw [aeval_def (R := B), eval₂_eq, map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    have : (algebraMap B B) (R.coeff α) * ∏ j ∈ α.support, algebraMap k B (w j) ^ α j =
        (∏ j ∈ α.support, w j ^ α j) • R.coeff α := by
      rw [Algebra.smul_def, map_prod, mul_comm]
      simp
    rw [this, map_smul, Finsupp.smul_apply, aeval_monomial, smul_eq_mul, mul_comm]
    rfl
  have h2 (i) : aeval u (Rc i) = 0 := hu _ <| mem_vanishingIdeal_iff.mpr fun w hw => by
    rw [h1, hR w hw, map_zero, Finsupp.zero_apply]
  let T := R.support.biUnion fun α => (b.repr (R.coeff α)).support
  have h3 (α) (hα : α ∈ R.support) :
      R.coeff α = ∑ i ∈ T, algebraMap k B (b.repr (R.coeff α) i) * b i := by
    conv_lhs => rw [← b.linearCombination_repr (R.coeff α), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset (s := T) _
      (Finset.subset_biUnion_of_mem (fun α => (b.repr (R.coeff α)).support) hα)
      (fun i a => a • b i) fun _ _ => zero_smul _ _]
    simp only [Algebra.smul_def]
  have h4 : aeval u R = ∑ i ∈ T, b i * aeval u (Rc i) := by
    simp only [Rc, map_sum, Finset.mul_sum, aeval_monomial]
    rw [Finset.sum_comm, aeval_def, eval₂_eq]
    refine Finset.sum_congr rfl fun α hα => ?_
    conv_lhs => rw [h3 α hα, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.prod]
    ring
  rw [h4]
  exact Finset.sum_eq_zero fun i _ => by rw [h2, mul_zero]

section Separated

variable {ρ τ : Type} (e : ρ ↪ τ)

/-- The power series without the variables in the image of `e`. -/
def seriesOff : Subalgebra k (MvPowerSeries τ k) where
  carrier := {a | ∀ γ, MvPowerSeries.coeff γ a ≠ 0 → ∀ i, γ (e i) = 0}
  mul_mem' := by
    classical
    intro a b ha hb γ hγ i
    rw [MvPowerSeries.coeff_mul] at hγ
    obtain ⟨⟨p, q⟩, hpq, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hpq, Finsupp.add_apply,
      ha p (left_ne_zero_of_mul h) i, hb q (right_ne_zero_of_mul h) i]
  add_mem' := by
    intro a b ha hb γ hγ i
    by_cases h : MvPowerSeries.coeff γ a = 0
    · rw [map_add, h, zero_add] at hγ
      exact hb γ hγ i
    · exact ha γ h i
  algebraMap_mem' := by
    classical
    intro c γ hγ i
    rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C] at hγ
    split_ifs at hγ with h
    · simp [h]
    · exact (hγ rfl).elim

variable {e}

/-- The coefficients of a product of series in separated variables are products. -/
theorem coeff_mul_rename {a : MvPowerSeries τ k} (ha : a ∈ seriesOff e) (f : MvPowerSeries ρ k)
    {β : τ →₀ ℕ} (hβ : ∀ i, β (e i) = 0) (δ : ρ →₀ ℕ) :
    MvPowerSeries.coeff (β + δ.embDomain e) (a * MvPowerSeries.rename e f) =
      MvPowerSeries.coeff β a * MvPowerSeries.coeff δ f := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (β, δ.embDomain e)]
  · rw [MvPowerSeries.coeff_embDomain_rename]
  · rintro ⟨p, q⟩ hpq hne
    by_contra h
    refine hne ?_
    have hp := ha p (left_ne_zero_of_mul h)
    have hpq' : p + q = β + δ.embDomain e := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    obtain ⟨δ', rfl⟩ : ∃ δ' : ρ →₀ ℕ, δ'.embDomain e = q := by
      by_contra h'
      refine right_ne_zero_of_mul h (MvPowerSeries.coeff_rename_eq_zero _ _ ?_)
      rintro ⟨δ', hδ⟩
      exact h' ⟨δ', by rw [Finsupp.embDomain_eq_mapDomain]; exact hδ⟩
    have : δ' = δ := by
      ext i
      have := DFunLike.congr_fun hpq' (e i)
      simpa [hp i, hβ i, Finsupp.embDomain_apply_self] using this
    subst this
    rw [add_right_cancel hpq']
  · exact fun h => (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- Substitution of parameters in separated variables detects forms with coefficients in the
other variables. -/
theorem aeval_C_eq_zero_of_aeval_rename {R : MvPolynomial σ (MvPowerSeries τ k)} {n : ℕ}
    (hRn : R.IsHomogeneous n) (hR : ∀ α, R.coeff α ∈ seriesOff e) {φ : σ → MvPowerSeries ρ k}
    (h0 : aeval (fun j => MvPowerSeries.rename e (φ j)) R = 0) {w : σ → k}
    (hφ : ∀ P : MvPolynomial σ k, P.IsHomogeneous n → aeval φ P = 0 → aeval w P = 0) :
    aeval (fun j => (MvPowerSeries.C (w j) : MvPowerSeries τ k)) R = 0 := by
  classical
  let Rc (β : τ →₀ ℕ) : MvPolynomial σ k :=
    ∑ α ∈ R.support, monomial α (MvPowerSeries.coeff β (R.coeff α))
  have hRc (β) : (Rc β).IsHomogeneous n := IsHomogeneous.sum _ _ _ fun α hα =>
    isHomogeneous_monomial _ (by
      rw [Finsupp.degree_eq_weight_one]
      exact hRn (mem_support_iff.mp hα))
  have h1 (β : τ →₀ ℕ) (hβ : ∀ i, β (e i) = 0) : aeval φ (Rc β) = 0 := by
    ext δ
    have h2 := congrArg (MvPowerSeries.coeff (β + δ.embDomain e)) h0
    rw [aeval_def, eval₂_eq, map_sum, map_zero] at h2
    rw [map_zero, ← h2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h3 : ∏ j ∈ α.support, MvPowerSeries.rename e (φ j) ^ α j =
        MvPowerSeries.rename e (∏ j ∈ α.support, φ j ^ α j) := by simp
    rw [h3, Algebra.algebraMap_self, RingHom.id_apply, coeff_mul_rename (hR α) _ hβ,
      aeval_monomial, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C_mul]
    rfl
  ext γ
  rw [aeval_def, eval₂_eq, map_sum, map_zero]
  have h4 (α : σ →₀ ℕ) : MvPowerSeries.coeff γ (algebraMap (MvPowerSeries τ k) _ (R.coeff α) *
      ∏ j ∈ α.support, (MvPowerSeries.C (w j) : MvPowerSeries τ k) ^ α j) =
        MvPowerSeries.coeff γ (R.coeff α) * ∏ j ∈ α.support, w j ^ α j := by
    simp only [← map_pow, ← map_prod]
    rw [mul_comm _ (MvPowerSeries.C _), MvPowerSeries.coeff_C_mul, mul_comm]
    rfl
  simp only [h4]
  by_cases hγ : ∀ i, γ (e i) = 0
  · have := hφ _ (hRc γ) (h1 γ hγ)
    rw [map_sum] at this
    simpa only [aeval_monomial, Finsupp.prod, Algebra.algebraMap_self, RingHom.id_apply] using this
  · refine Finset.sum_eq_zero fun α _ => ?_
    by_cases h : MvPowerSeries.coeff γ (R.coeff α) = 0
    · rw [h, zero_mul]
    · exact (hγ (hR α γ h)).elim

end Separated

section Blocks

variable {t : ℕ} {d : Fin t → ℕ}

/-- The variables of block `l`. -/
def blockEmb (d : Fin t → ℕ) (l : Fin t) : Fin (d l) ↪ (l : Fin t) × Fin (d l) :=
  ⟨fun j => ⟨l, j⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

/-- The parameters of all factors, in separated blocks of variables. -/
noncomputable def blockSeries (φ : (l : Fin t) → σ → MvPowerSeries (Fin (d l)) k)
    (q : Fin t × σ) : MvPowerSeries ((l : Fin t) × Fin (d l)) k :=
  MvPowerSeries.rename (blockEmb d q.1) (φ q.1 q.2)

/-- The parameters of the other factors do not involve block `m`. -/
theorem blockSeries_mem {φ : (l : Fin t) → σ → MvPowerSeries (Fin (d l)) k} {q : Fin t × σ}
    {m : Fin t} (h : q.1 ≠ m) : blockSeries φ q ∈ seriesOff (k := k) (blockEmb d m) := by
  intro γ hγ i
  by_contra hi
  refine hγ (MvPowerSeries.coeff_rename_eq_zero _ _ ?_)
  rintro ⟨δ, rfl⟩
  refine hi (Finsupp.mapDomain_of_notMem_range _ _ ?_)
  rintro ⟨j, hj⟩
  exact h (congrArg (fun a : (l : Fin t) × Fin (d l) => a.1) hj)

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The polynomial in the variables of block `m` obtained by substituting `z` elsewhere. -/
noncomputable def freeBlock (m : Fin t) (z : Fin t × σ → B) (P : MvPolynomial (Fin t × σ) k) :
    MvPolynomial σ B :=
  aeval (fun q => if q.1 = m then X q.2 else C (z q)) P

/-- Substitution in the remaining block. -/
theorem aeval_freeBlock (m : Fin t) (z : Fin t × σ → B) (P : MvPolynomial (Fin t × σ) k)
    (x : σ → B) :
    aeval x (freeBlock m z P) = aeval (fun q => if q.1 = m then x q.2 else z q) P := by
  rw [freeBlock, ← AlgHom.restrictScalars_apply k, ← AlgHom.comp_apply]
  congr 1
  ext1 q
  simp only [AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
  split_ifs <;> simp

/-- The coefficients lie in any subalgebra which contains the substituted values. -/
theorem coeff_freeBlock_mem {S : Subalgebra k B} {m : Fin t} {z : Fin t × σ → B}
    (hz : ∀ q, q.1 ≠ m → z q ∈ S) (P : MvPolynomial (Fin t × σ) k) (α : σ →₀ ℕ) :
    (freeBlock m z P).coeff α ∈ S := by
  classical
  let z' (q : Fin t × σ) : S := if h : q.1 = m then 0 else ⟨z q, hz q h⟩
  have : freeBlock m z P = mapAlgHom S.val (freeBlock m z' P) := by
    rw [freeBlock, freeBlock, ← AlgHom.comp_apply]
    congr 1
    ext1 q
    simp only [AlgHom.comp_apply, aeval_X, z']
    split_ifs <;> simp
  rw [this, mapAlgHom_apply, coeff_map]
  exact ((freeBlock m z' P).coeff α).2

variable [Fintype σ]

/-- The remaining polynomial is homogeneous. -/
theorem IsMultiform.isHomogeneous_freeBlock {D : Fin t → ℕ} {P : MvPolynomial (Fin t × σ) k}
    (hP : IsMultiform D P) (m : Fin t) (z : Fin t × σ → B) :
    (freeBlock m z P).IsHomogeneous (D m) := by
  classical
  rw [freeBlock, aeval_def, eval₂_eq']
  refine IsHomogeneous.sum _ _ _ fun a ha => ?_
  rw [← zero_add (D m)]
  refine IsHomogeneous.mul (isHomogeneous_C _ _) ?_
  have : D m = ∑ q : Fin t × σ, if q.1 = m then a q else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m (fun l _ hl => by simp [hl]) (by simp),
      ← hP a ha m]
    simp
  rw [this]
  refine IsHomogeneous.prod _ _ _ fun q _ => ?_
  split_ifs
  · simpa using (isHomogeneous_X B q.2).pow (a q)
  · rw [← map_pow]
    exact isHomogeneous_C _ _

variable {V : Fin t → Set (σ → k)} {φ : (l : Fin t) → σ → MvPowerSeries (Fin (d l)) k}
  {P : MvPolynomial (Fin t × σ) k}

omit [Fintype σ] in
/-- A polynomial which vanishes on the product vanishes after substitution of the parameters. -/
theorem aeval_blockSeries_eq_zero (hV : ∀ l, (V l).Nonempty)
    (hφ : ∀ l, ∀ P ∈ vanishingIdeal k (V l), aeval (φ l) P = 0)
    (hP : ∀ w : Fin t → σ → k, (∀ l, w l ∈ V l) → aeval (fun q => w q.1 q.2) P = 0) :
    aeval (blockSeries φ) P = 0 := by
  classical
  have key (s : Finset (Fin t)) (w : Fin t → σ → k) (hw : ∀ l, w l ∈ V l) :
      aeval (fun q => if q.1 ∈ s then blockSeries φ q else MvPowerSeries.C (w q.1 q.2)) P = 0 := by
    induction s using Finset.induction_on generalizing w with
    | empty =>
      have := congrArg (algebraMap k (MvPowerSeries ((l : Fin t) × Fin (d l)) k)) (hP w hw)
      rw [map_zero, ← aeval_algebraMap_apply] at this
      simpa [← MvPowerSeries.c_eq_algebraMap, Function.comp_def] using this
    | insert m s hm ih =>
      let z (q : Fin t × σ) : MvPowerSeries ((l : Fin t) × Fin (d l)) k :=
        if q.1 ∈ s then blockSeries φ q else MvPowerSeries.C (w q.1 q.2)
      have := aeval_eq_zero_of_forall_mem (V := V m) (R := freeBlock m z P)
        (u := fun j => blockSeries φ (m, j)) (fun w' hw' => ?_) fun P hP => ?_
      · rw [aeval_freeBlock] at this
        rw [← this]
        congr 2
        funext ⟨l, j⟩
        by_cases hl : l = m
        · subst hl
          simp
        · simp [hl, z]
      · rw [aeval_freeBlock, ← ih (Function.update w m w') fun l => ?_]
        · congr 2
          funext ⟨l, j⟩
          by_cases hl : l = m
          · subst hl
            simp [hm, ← MvPowerSeries.c_eq_algebraMap]
          · simp [hl, z]
        · by_cases hl : l = m
          · subst hl
            simpa using hw'
          · simpa [hl] using hw l
      · have h := congrArg (MvPowerSeries.rename (blockEmb d m)) (hφ m P hP)
        rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at h
        exact h
  choose w hw using hV
  simpa using key Finset.univ w hw

/-- A form which vanishes after substitution of the parameters vanishes on the product. -/
theorem aeval_eq_zero_of_blockSeries {D : Fin t → ℕ} (hPD : IsMultiform D P)
    (hφ : ∀ l, ∀ (P : MvPolynomial σ k) (n : ℕ), P.IsHomogeneous n → aeval (φ l) P = 0 →
      P ∈ vanishingIdeal k (V l))
    (hP : aeval (blockSeries φ) P = 0) {w : Fin t → σ → k} (hw : ∀ l, w l ∈ V l) :
    aeval (fun q => w q.1 q.2) P = 0 := by
  classical
  have key (s : Finset (Fin t)) :
      aeval (fun q => if q.1 ∈ s then MvPowerSeries.C (w q.1 q.2) else blockSeries φ q) P = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using hP
    | insert m s hm ih =>
      let z (q : Fin t × σ) : MvPowerSeries ((l : Fin t) × Fin (d l)) k :=
        if q.1 ∈ s then MvPowerSeries.C (w q.1 q.2) else blockSeries φ q
      have := aeval_C_eq_zero_of_aeval_rename (e := blockEmb d m) (φ := φ m) (w := w m)
        (hPD.isHomogeneous_freeBlock m z) (coeff_freeBlock_mem (fun q hq => ?_) P) ?_
        fun P hP h => (mem_vanishingIdeal_iff.mp (hφ m P _ hP h)) _ (hw m)
      · rw [aeval_freeBlock] at this
        rw [← this]
        congr 2
        funext ⟨l, j⟩
        by_cases hl : l = m
        · subst hl
          simp
        · simp [hl, z]
      · simp only [z]
        split_ifs
        · exact Subalgebra.algebraMap_mem _ (w q.1 q.2)
        · exact blockSeries_mem hq
      · rw [aeval_freeBlock, ← ih]
        congr 2
        funext ⟨l, j⟩
        by_cases hl : l = m
        · subst hl
          simp [hm, blockSeries]
        · simp [hl, z]
  have h := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at h
  have h2 : aeval (fun q : Fin t × σ => (MvPowerSeries.C (w q.1 q.2) :
      MvPowerSeries ((l : Fin t) × Fin (d l)) k)) P = MvPowerSeries.C (aeval
        (fun q => w q.1 q.2) P) := (aeval_algebraMap_apply _ _ _)
  rw [h2] at h
  exact MvPowerSeries.C_injective (h.trans (map_zero _).symm)

end Blocks

end SectionConjecture.Phase2.FiniteProjection
