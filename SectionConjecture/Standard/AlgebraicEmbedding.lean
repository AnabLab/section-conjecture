import SectionConjecture.Standard.PartialEmbedding
import SectionConjecture.Standard.StableExtension
import SectionConjecture.Standard.ValuationConjugate

/-!
# Extending partial embeddings to algebraic elements

We continue `SectionConjecture.Standard.PartialEmbedding`. Let `F` be a subfield of `L` such that
each residue of `V` is the residue of an element of `F`, and each value of `F` is an `n`-th power of
such a value for all `n`. If `V` and `U` have stable extensions to the algebraic closures, a good
homomorphism `F → M` extends to the relative algebraic closure of `F` in `L`
(`Good.exists_algebraic`).

This is the uniqueness of the Henselization, for a field `F` which has no proper algebraic immediate
extension in its Henselization. We argue with averages. Let `E` be the algebraic closure of `F`,
embedded in those of `L` and `M` such that both induce the same valuation on `E`
(`Good.exists_common`), with decomposition group `D`. If the average `t` over the `D`-orbit of
`z ∈ E ∩ L` were not `z`, then `z - t ∈ L` would be close to an element `c ∈ F`, but all elements in
the orbit of `z - t` have the same distance from `c`, so their average `0` is just as close to `c`.
-/

namespace SectionConjecture.Standard

open Polynomial

section Average

variable {L A : Type*} [Field L] [Field A] [Algebra L A]

omit [Algebra L A] in
/-- The valuations of `W` and of `W ∩ K` compare elements of `K` in the same way. -/
theorem valuation_map_le_iff (e : L →+* A) (W : ValuationSubring A) (x y : L) :
    W.valuation (e x) ≤ W.valuation (e y) ↔
      (W.comap e).valuation x ≤ (W.comap e).valuation y := by
  let _ : Algebra L A := e.toAlgebra
  exact valuation_algebraMap_le_iff (W := W) rfl x y

omit [Algebra L A] in
theorem valuation_map_lt_iff (e : L →+* A) (W : ValuationSubring A) (x y : L) :
    W.valuation (e x) < W.valuation (e y) ↔
      (W.comap e).valuation x < (W.comap e).valuation y := by
  rw [← not_le, ← not_le, valuation_map_le_iff]

omit [Algebra L A] in
theorem valuation_map_eq_iff (e : L →+* A) (W : ValuationSubring A) (x y : L) :
    W.valuation (e x) = W.valuation (e y) ↔
      (W.comap e).valuation x = (W.comap e).valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_map_le_iff, valuation_map_le_iff]

/-- An automorphism `σ` over `L` preserving `S` preserves the value of every algebraic element
`x`. -/
theorem valuation_apply_eq [Algebra.IsAlgebraic L A] {S : ValuationSubring A} (σ : A ≃ₐ[L] A)
    (h : ∀ x ∈ S, σ x ∈ S) (h' : ∀ x ∈ S, σ.symm x ∈ S) (x : A) :
    S.valuation (σ x) = S.valuation x := by
  -- it is enough to exclude that the values of `σ ^ k x` decrease
  have key : ∀ (σ : A ≃ₐ[L] A), (∀ x ∈ S, σ.symm x ∈ S) → ∀ x : A,
      ¬ S.valuation (σ x) < S.valuation x := by
    intro σ h' x hlt
    have hmono : ∀ a b : A, S.valuation a < S.valuation b →
        S.valuation (σ a) < S.valuation (σ b) := by
      intro a b hab
      have hb : b ≠ 0 := by rintro rfl; simp at hab
      have h1 : S.valuation (a / b) < 1 := by
        rwa [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr hb)]
      have h2 := valuation_ringEquiv_apply_lt_one (σ : A ≃+* A) h' h1
      change S.valuation (σ (a / b)) < 1 at h2
      rwa [map_div₀, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr
        ((map_ne_zero σ).mpr hb))] at h2
    have hanti : StrictAnti fun k : ℕ ↦ S.valuation (σ^[k] x) := by
      refine strictAnti_nat_of_succ_lt fun k ↦ ?_
      induction k with
      | zero => exact hlt
      | succ k ih =>
        rw [Function.iterate_succ_apply' σ (k + 1), Function.iterate_succ_apply' σ k]
        rw [Function.iterate_succ_apply' σ k] at ih
        exact hmono _ _ ih
    have hinj : Function.Injective fun k : ℕ ↦ σ^[k] x := fun a b hab ↦
      hanti.injective (congrArg S.valuation hab)
    refine Set.infinite_of_injective_forall_mem hinj (s := (minpoly L x).rootSet A) (fun k ↦ ?_)
      (Set.toFinite _)
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, ?_⟩
    induction k with
    | zero => exact minpoly.aeval L x
    | succ k ih =>
      have h2 := aeval_algHom_apply (σ : A →ₐ[L] A) (σ^[k] x) (minpoly L x)
      rw [ih, map_zero] at h2
      rwa [Function.iterate_succ_apply']
  refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp (key σ h' x))
  refine key σ.symm (by simpa using h) (σ x) ?_
  simpa using hlt

/-- The average `t` of the conjugates of `z` under a group `D` of automorphisms preserving `S` is
fixed by `D`, and at least as close as `z` to every element that is fixed by `D`. -/
theorem exists_orbit_average [Algebra.IsAlgebraic L A] {S : ValuationSubring A}
    (hS : ∀ n : ℕ, n ≠ 0 → S.valuation (n : A) = 1) (D : Subgroup (A ≃ₐ[L] A))
    (hD : ∀ σ ∈ D, ∀ x ∈ S, σ x ∈ S) (z : A) :
    ∃ t : A, (∀ σ ∈ D, σ t = t) ∧
      (∀ c, (∀ σ ∈ D, σ c = c) → S.valuation (t - c) ≤ S.valuation (z - c)) ∧
      ∀ T : Subfield A, (∀ σ ∈ D, σ z ∈ T) → t ∈ T := by
  classical
  let O : Finset A := (Set.toFinite ((minpoly L z).rootSet A)).toFinset.filter
    fun w ↦ ∃ σ ∈ D, σ z = w
  have hO : ∀ w, w ∈ O ↔ ∃ σ ∈ D, σ z = w := fun w ↦ by
    refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
    rintro ⟨σ, -, rfl⟩
    rw [Set.Finite.mem_toFinset, mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic z).isIntegral, ?_⟩
    have h2 := aeval_algHom_apply (σ : A →ₐ[L] A) z (minpoly L z)
    rwa [minpoly.aeval, map_zero] at h2
  have hN : O.card ≠ 0 := (Finset.card_pos.mpr ⟨z, (hO z).mpr ⟨1, one_mem D, rfl⟩⟩).ne'
  have hN1 := hS _ hN
  have hN0 : (O.card : A) ≠ 0 := fun h ↦ by rw [h, map_zero] at hN1; exact zero_ne_one hN1
  refine ⟨(∑ w ∈ O, w) / O.card, fun σ hσ ↦ ?_, fun c hc ↦ ?_, fun T hT ↦ ?_⟩
  · rw [map_div₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_nbij σ (fun w hw ↦ ?_) σ.injective.injOn (fun w hw ↦ ?_) fun _ _ ↦ rfl
    · obtain ⟨τ, hτ, rfl⟩ := (hO w).mp hw
      exact (hO _).mpr ⟨σ * τ, mul_mem hσ hτ, rfl⟩
    · obtain ⟨τ, hτ, rfl⟩ := (hO w).mp hw
      refine ⟨(σ⁻¹ * τ) z, (hO _).mpr ⟨_, mul_mem (inv_mem hσ) hτ, rfl⟩, ?_⟩
      exact σ.apply_symm_apply (τ z)
  · have h1 : (∑ w ∈ O, w) / O.card - c = (∑ w ∈ O, (w - c)) / O.card := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hN0]
    rw [h1, map_div₀, hN1, div_one]
    refine Valuation.map_sum_le _ fun w hw ↦ ?_
    obtain ⟨σ, hσ, rfl⟩ := (hO w).mp hw
    refine le_of_eq ?_
    rw [← valuation_apply_eq σ (hD σ hσ) (hD σ⁻¹ (inv_mem hσ)) (z - c), map_sub σ, hc σ hσ]
  · refine div_mem (sum_mem fun w hw ↦ ?_) (natCast_mem T _)
    obtain ⟨σ, hσ, rfl⟩ := (hO w).mp hw
    exact hT σ hσ

end Average

section Closure

variable {F E A : Type*} [Field F] [Field E] [Field A] [Algebra F E] [IsAlgClosure F E]

/-- An embedding of the algebraic closure of `F` reaches every algebraic element. -/
theorem exists_eq_of_algebraic (e : E →+* A) {f : F[X]} (hf : f ≠ 0) {y : A}
    (hy : f.eval₂ (e.comp (algebraMap F E)) y = 0) : ∃ z : E, e z = y := by
  have := IsAlgClosure.isAlgClosed F (K := E)
  refine (IsAlgClosed.splits (f.map (algebraMap F E))).mem_range_of_isRoot
    (map_ne_zero hf) (i := e) ?_
  rw [IsRoot.def, map_map, eval_map, hy]

/-- A homomorphism to an algebraically closed field extends to the algebraic closure. -/
theorem exists_algebraicClosure_lift [IsAlgClosed A] (g : F →+* A) :
    ∃ e : AlgebraicClosure F →+* A, ∀ a : F, e (algebraMap F _ a) = g a := by
  let _ : Algebra F A := g.toAlgebra
  let e : AlgebraicClosure F →ₐ[F] A := IsAlgClosed.lift
  exact ⟨e, e.commutes⟩

/-- Automorphisms can be restricted to the algebraic closure of `F`. -/
theorem exists_algEquiv_restrict [CharZero F] (e : E →+* A) (τ : A ≃+* A)
    (hτ : ∀ a : F, τ (e (algebraMap F E a)) = e (algebraMap F E a)) :
    ∃ σ : E ≃ₐ[F] E, ∀ z, e (σ z) = τ (e z) := by
  have : Algebra.IsAlgebraic F E := IsAlgClosure.isAlgebraic
  have := IsAlgClosure.isAlgClosed F (K := E)
  let _ : Algebra E A := e.toAlgebra
  let _ : Algebra F A := (e.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E A := .of_algebraMap_eq fun _ ↦ rfl
  let τ' : A ≃ₐ[F] A := AlgEquiv.ofRingEquiv (f := τ) hτ
  exact ⟨τ'.restrictNormal E, fun z ↦ τ'.restrictNormal_commutes E z⟩

end Closure

/-- The subgroup of automorphisms preserving `S`. -/
def valuationStabilizer {F E : Type*} [Field F] [Field E] [Algebra F E] (S : ValuationSubring E) :
    Subgroup (E ≃ₐ[F] E) where
  carrier := {σ | ∀ x, σ x ∈ S ↔ x ∈ S}
  mul_mem' {σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  one_mem' _ := Iff.rfl
  inv_mem' {σ} hσ x := by
    rw [← hσ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

namespace PartialEmbedding.Good

variable {L M : Type*} [Field L] [Field M] [CharZero L] [CharZero M] {V : ValuationSubring L}
  {U : ValuationSubring M} {ψ : V →+* IsLocalRing.ResidueField U} {F : Subfield L} {φ : F →+* M}
  (hψ : ∀ b : V, V.valuation (b : L) < 1 → ψ b = 0) (hφ : Good V U ψ φ)

omit [CharZero L] in
/-- If `x` is algebraic over `F`, its value is a value of `F`. -/
theorem _root_.SectionConjecture.Standard.exists_valuation_eq_of_algebraic
    (hdiv : ∀ a : F, a ≠ 0 → ∀ n : ℕ, n ≠ 0 →
      ∃ b : F, V.valuation (a : L) = V.valuation (b : L) ^ n)
    {f : F[X]} (hf : f ≠ 0) {x : L} (hx : f.eval₂ F.subtype x = 0) (hx0 : x ≠ 0) :
    ∃ c : F, V.valuation x = V.valuation (c : L) := by
  -- two terms of `f(x) = 0` have the same value
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j, i < j ∧ f.coeff i ≠ 0 ∧ f.coeff j ≠ 0 ∧
      V.valuation (f.coeff i * x ^ i : L) = V.valuation (f.coeff j * x ^ j : L) := by
    by_contra! hno
    have hcoe : ∀ i, (f.coeff i * x ^ i : L) ≠ 0 ↔ f.coeff i ≠ 0 := fun i ↦ by simp [hx0]
    have h1 := valuation_le_valuation_sum (W := V) f.support (fun i ↦ (f.coeff i * x ^ i : L))
      (fun i hi j hj hi0 h ↦ by
        rcases lt_trichotomy i j with h2 | h2 | h2
        · exact absurd h (hno i j h2 (mem_support_iff.mp hi) (mem_support_iff.mp hj))
        · exact h2
        · exact absurd h.symm (hno j i h2 (mem_support_iff.mp hj) (mem_support_iff.mp hi)))
      (natDegree_mem_support_of_nonzero hf)
    have h2 : ∑ i ∈ f.support, (f.coeff i * x ^ i : L) = 0 := by
      rw [← hx, eval₂_eq_sum, sum_def]; rfl
    rw [h2, map_zero, le_zero_iff, map_eq_zero] at h1
    exact (hcoe _).mpr (leadingCoeff_ne_zero.mpr hf) h1
  obtain ⟨hj0, hv⟩ := hj
  obtain ⟨b, hb⟩ := hdiv (f.coeff i / f.coeff j) (div_ne_zero hi hj0) (j - i) (by omega)
  have hj0' : (f.coeff j : L) ≠ 0 := fun h ↦ hj0 (Subtype.ext h)
  refine ⟨b, (pow_left_inj₀ zero_le zero_le (show j - i ≠ 0 by omega)).mp ?_⟩
  rw [← hb]
  push_cast
  rw [← map_pow]
  have h3 : x ^ (j - i) = (f.coeff j * x ^ j) / (f.coeff j * x ^ i) := by
    rw [mul_div_mul_left _ _ hj0', eq_div_iff (pow_ne_zero _ hx0), ← pow_add,
      Nat.sub_add_cancel hij.le]
  rw [h3, map_div₀, ← hv, ← map_div₀, mul_div_mul_right _ _ (pow_ne_zero _ hx0)]

include hψ hφ

omit [CharZero M] in
/-- The algebraic closure of `F` has embeddings over `F` into those of `L` and `M` that induce the
same valuation. -/
theorem exists_common (SV : ValuationSubring (AlgebraicClosure L))
    (hSV : SV.comap (algebraMap L (AlgebraicClosure L)) = V)
    (SU : ValuationSubring (AlgebraicClosure M))
    (hSU : SU.comap (algebraMap M (AlgebraicClosure M)) = U) :
    ∃ (e₁ : AlgebraicClosure F →+* AlgebraicClosure L)
      (e₂ : AlgebraicClosure F →+* AlgebraicClosure M),
      (∀ a : F, e₁ (algebraMap F _ a) = algebraMap L _ (a : L)) ∧
      (∀ a : F, e₂ (algebraMap F _ a) = algebraMap M _ (φ a)) ∧ SV.comap e₁ = SU.comap e₂ := by
  let E := AlgebraicClosure F
  obtain ⟨e₁, he₁⟩ :=
    exists_algebraicClosure_lift ((algebraMap L (AlgebraicClosure L)).comp F.subtype)
  obtain ⟨e₂, he₂⟩ := exists_algebraicClosure_lift ((algebraMap M (AlgebraicClosure M)).comp φ)
  simp only [RingHom.comp_apply, Subfield.subtype_apply] at he₁ he₂
  have h : (SV.comap e₁).comap (algebraMap F E) = (SU.comap e₂).comap (algebraMap F E) := by
    ext a
    simp only [ValuationSubring.mem_comap]
    rw [he₁, he₂, ← ValuationSubring.mem_comap (f := algebraMap L _), hSV,
      ← ValuationSubring.mem_comap (f := algebraMap M _), hSU]
    have := hφ.le_iff hψ a 1
    simp only [map_one, OneMemClass.coe_one, ValuationSubring.valuation_le_one_iff] at this
    exact this.symm
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_comap_eq h
  refine ⟨e₁.comp (σ⁻¹ : E ≃ₐ[F] E), e₂, fun a ↦ ?_, he₂, ?_⟩
  · rw [← he₁]
    exact congrArg e₁ (AlgEquiv.commutes _ a)
  · rw [← hσ]
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl

/-- A good homomorphism extends to the relative algebraic closure of `F` in `L`, if the residues of
`F` are those of `L`, and the value group of `F` is divisible. -/
theorem exists_algebraic (hV : HasStableExtension V) (hU : HasStableExtension U)
    (hchar : ∀ n : ℕ, n ≠ 0 → V.valuation (n : L) = 1)
    (hres : ∀ b ∈ V, ∃ c : F, V.valuation (b - c) < 1)
    (hdiv : ∀ a : F, a ≠ 0 → ∀ n : ℕ, n ≠ 0 →
      ∃ b : F, V.valuation (a : L) = V.valuation (b : L) ^ n) :
    ∃ (F' : Subfield L) (hF : F ≤ F') (φ' : F' →+* M), Good V U ψ φ' ∧
      (∀ a : F, φ' ⟨a, hF a.2⟩ = φ a) ∧ ∀ x : L, x ∈ F' ↔ IsAlgebraic F x := by
  obtain ⟨SV, hSV, hsV⟩ := hV
  obtain ⟨SU, hSU, hsU⟩ := hU
  obtain ⟨e₁, e₂, he₁, he₂, he⟩ := hφ.exists_common hψ SV hSV SU hSU
  set W := SV.comap e₁ with hW
  let E := AlgebraicClosure F
  let iL := algebraMap L (AlgebraicClosure L)
  let iM := algebraMap M (AlgebraicClosure M)
  have hle₁ : ∀ (z z' : E) (y y' : L), e₁ z = iL y → e₁ z' = iL y' →
      (W.valuation z ≤ W.valuation z' ↔ V.valuation y ≤ V.valuation y') := by
    intro z z' y y' h h'
    rw [← valuation_map_le_iff, h, h', valuation_map_le_iff, hSV]
  have hlt₁ : ∀ (z z' : E) (y y' : L), e₁ z = iL y → e₁ z' = iL y' →
      (W.valuation z < W.valuation z' ↔ V.valuation y < V.valuation y') := by
    intro z z' y y' h h'
    rw [← not_le, ← not_le, hle₁ _ _ _ _ h' h]
  have hle₂ : ∀ (z z' : E) (y y' : M), e₂ z = iM y → e₂ z' = iM y' →
      (W.valuation z ≤ W.valuation z' ↔ U.valuation y ≤ U.valuation y') := by
    intro z z' y y' h h'
    rw [he, ← valuation_map_le_iff, h, h', valuation_map_le_iff, hSU]
  have hlt₂ : ∀ (z z' : E) (y y' : M), e₂ z = iM y → e₂ z' = iM y' →
      (W.valuation z < W.valuation z' ↔ U.valuation y < U.valuation y') := by
    intro z z' y y' h h'
    rw [← not_le, ← not_le, hle₂ _ _ _ _ h' h]
  let D : Subgroup (E ≃ₐ[F] E) := valuationStabilizer W
  have hcharW : ∀ n : ℕ, n ≠ 0 → W.valuation (n : E) = 1 := by
    intro n hn
    have h1 := hchar n hn
    rw [← map_one W.valuation]
    rw [← map_one V.valuation] at h1
    exact le_antisymm ((hle₁ n 1 n 1 (by simp) (by simp)).mpr h1.le)
      ((hle₁ 1 n 1 n (by simp) (by simp)).mpr h1.ge)
  -- the elements of `E ∩ L` are fixed by the decomposition group
  have hfix : ∀ (z : E) (y : L), e₁ z = iL y → ∀ σ ∈ D, σ z = z := by
    intro z y hz
    obtain ⟨t, ht, htc, -⟩ := exists_orbit_average hcharW D (fun σ hσ x hx ↦ (hσ x).mpr hx) z
    suffices h : z = t by rw [h]; exact ht
    by_contra hne
    obtain ⟨y', hy'⟩ : ∃ y' : L, iL y' = e₁ t := by
      refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (e₁ t)).mpr fun τ ↦ ?_
      obtain ⟨σ, hσ⟩ := exists_algEquiv_restrict e₁ (τ : _ ≃+* _) fun a ↦ by
        rw [he₁]; exact τ.commutes _
      have hσD : σ ∈ D := by
        intro x
        rw [hW, ValuationSubring.mem_comap, ValuationSubring.mem_comap, hσ]
        refine ⟨fun h ↦ ?_, hsV τ _⟩
        have := hsV τ.symm _ h
        rwa [show τ.symm ((τ : _ ≃+* _) (e₁ x)) = e₁ x from τ.symm_apply_apply _] at this
      have := hσ t
      rw [ht σ hσD] at this
      exact this.symm
    have hu : y - y' ≠ 0 := fun h ↦ hne (e₁.injective (by rw [hz, ← hy', sub_eq_zero.mp h]))
    -- an element of `F` close to `y - y'`
    obtain ⟨c, hc⟩ : ∃ c : F, V.valuation (y - y' - c) < V.valuation (y - y') := by
      have halg : IsAlgebraic F (z - t) := (Algebra.IsAlgebraic.isAlgebraic (R := F) (z - t))
      obtain ⟨f, hf, hfz⟩ := halg
      have hfy : f.eval₂ F.subtype (y - y') = 0 := by
        refine iL.injective ?_
        rw [map_zero, hom_eval₂, map_sub, ← hz, hy', ← map_sub, ← map_zero e₁, ← hfz, aeval_def,
          hom_eval₂]
        congr 1
        ext a
        exact (he₁ a).symm
      obtain ⟨c, hc⟩ := exists_valuation_eq_of_algebraic hdiv hf hfy hu
      have hc0 : (c : L) ≠ 0 := by
        rintro h
        rw [h, map_zero, map_eq_zero] at hc
        exact hu hc
      have hcv := (Valuation.pos_iff V.valuation).mpr hc0
      obtain ⟨d, hd⟩ := hres ((y - y') / c) (V.mem_of_valuation_le_one _ (by
        rw [map_div₀, hc, div_self hcv.ne']))
      refine ⟨c * d, ?_⟩
      have h1 : y - y' - ((c * d : F) : L) = c * ((y - y') / c - d) := by
        push_cast; field_simp
      rw [h1, map_mul, hc]
      exact mul_lt_of_lt_one_right hcv hd
    have hcE : ∀ σ ∈ D, σ (t + algebraMap F E c) = t + algebraMap F E c := fun σ hσ ↦ by
      rw [map_add, ht σ hσ, AlgEquiv.commutes]
    have h1 := htc _ hcE
    have h2 := (hle₁ (t - (t + algebraMap F E c)) (z - (t + algebraMap F E c)) (-c) (y - y' - c)
      (by rw [sub_add_cancel_left, map_neg, he₁, map_neg])
      (by rw [map_sub, map_add, hz, ← hy', he₁, map_sub, map_sub]; ring)).mp h1
    rw [Valuation.map_neg] at h2
    have h3 : V.valuation (c : L) = V.valuation (y - y') := by
      have := Valuation.map_sub_eq_of_lt_right V.valuation hc
      rwa [sub_sub_cancel_left, Valuation.map_neg] at this
    exact (h2.trans_lt hc).ne h3
  -- the elements of `E ∩ L` map to `M`
  have hM : ∀ (z : E) (y : L), e₁ z = iL y → ∃ m : M, iM m = e₂ z := by
    intro z y hz
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed (e₂ z)).mpr fun τ ↦ ?_
    obtain ⟨σ, hσ⟩ := exists_algEquiv_restrict e₂ (τ : _ ≃+* _) fun a ↦ by
      rw [he₂]; exact τ.commutes _
    have hσD : σ ∈ D := by
      intro x
      rw [he, ValuationSubring.mem_comap, ValuationSubring.mem_comap, hσ]
      refine ⟨fun h ↦ ?_, hsU τ _⟩
      have := hsU τ.symm _ h
      rwa [show τ.symm ((τ : _ ≃+* _) (e₂ x)) = e₂ x from τ.symm_apply_apply _] at this
    have := hσ z
    rw [hfix z y hz σ hσD] at this
    exact this.symm
  let F' : Subfield L := (algebraicClosure F L).toSubfield
  have hF' : ∀ x, x ∈ F' ↔ IsAlgebraic F x := fun x ↦ mem_algebraicClosure_iff
  let R : L → M → Prop := fun y m ↦ ∃ z : E, e₁ z = iL y ∧ e₂ z = iM m
  obtain ⟨φ', hφ', huniq⟩ := exists_ringHom_of_rel F' R
    (by
      rintro m ⟨z, h1, h2⟩
      rw [map_zero, map_eq_zero] at h1
      rw [h1, map_zero] at h2
      exact (map_eq_zero iM).mp h2.symm)
    ⟨1, by simp, by simp⟩
    (by
      rintro _ _ _ _ ⟨z, h1, h2⟩ ⟨z', h1', h2'⟩
      exact ⟨z + z', by rw [map_add, map_add, h1, h1'], by rw [map_add, map_add, h2, h2']⟩)
    (by
      rintro _ _ _ _ ⟨z, h1, h2⟩ ⟨z', h1', h2'⟩
      exact ⟨z * z', by rw [map_mul, map_mul, h1, h1'], by rw [map_mul, map_mul, h2, h2']⟩)
    (by
      rintro _ _ ⟨z, h1, h2⟩
      exact ⟨-z, by rw [map_neg, map_neg, h1], by rw [map_neg, map_neg, h2]⟩)
    (fun y hy ↦ by
      obtain ⟨f, hf, hfy⟩ := (hF' y).mp hy
      obtain ⟨z, hz⟩ := exists_eq_of_algebraic e₁ hf (y := iL y) (by
        rw [← map_zero iL, ← hfy, aeval_def, hom_eval₂]
        congr 1
        ext a
        exact he₁ a)
      obtain ⟨m, hm⟩ := hM z y hz
      exact ⟨m, z, hz, hm.symm⟩)
  have hF : F ≤ F' := fun a ha ↦ (hF' a).mpr (isAlgebraic_algebraMap (⟨a, ha⟩ : F))
  have hext : ∀ a : F, φ' ⟨a, hF a.2⟩ = φ a := fun a ↦
    huniq ⟨a, hF a.2⟩ _ ⟨algebraMap F E a, he₁ a, he₂ a⟩
  refine ⟨F', hF, φ', fun b hb ↦ ?_, hext, hF'⟩
  obtain ⟨z, h1, h2⟩ := hφ' b
  obtain ⟨c, hc⟩ := hres b hb
  have hcV : (c : L) ∈ V := by
    have := sub_mem hb (V.mem_of_valuation_le_one _ hc.le)
    rwa [sub_sub_cancel] at this
  refine (hφ c hcV).of_sub_lt hψ hc ?_
  rw [← map_one V.valuation] at hc
  rw [← map_one U.valuation]
  refine (hlt₂ (z - algebraMap F E c) 1 _ _ ?_ (by simp)).mp
    ((hlt₁ (z - algebraMap F E c) 1 _ _ ?_ (by simp)).mpr hc)
  · rw [map_sub, he₂, h2, map_sub]
  · rw [map_sub, he₁, h1, map_sub]

end PartialEmbedding.Good

end SectionConjecture.Standard
