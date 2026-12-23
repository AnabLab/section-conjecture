import OAI.AlgebraicGeometry.Foundations.Scheme.DifferentialTranscendenceDegree
import SectionConjecture.Curves.Places

/-!
# Horizontal derivations on a cover after extending constants

For the geometric comparison in Corollary 9.4 (`cor:full`). Let `N` be a finite extension
of the function field obtained from `E/K` by extending the constants to `C`. The coordinate
derivations along a transcendence basis of `C/K` preserve `C` and kill `E`. Their common
kernel is algebraic over `E`.
-/

namespace SectionConjecture.FreeCoverRigidity

open OAI.AlgebraicGeometry.Foundations.Scheme.TranscendenceEtale
open OAI.AlgebraicGeometry.Foundations.Scheme.DifferentialTranscendenceDegree

private theorem exists_kaehlerBasis_of_transcendenceBasis {K N ι : Type}
    [Field K] [CharZero K] [Field N] [Algebra K N] {v : ι → N}
    (hv : IsTranscendenceBasis K v) :
    ∃ b : Module.Basis ι N Ω[N⁄K], ∀ i, b i = KaehlerDifferential.D K N (v i) := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range v)) N :=
    hv.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin K (Set.range v)) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  let : Algebra (MvPolynomial ι K) N := polynomialEvaluationAlgebra K v
  let : IsScalarTower K (MvPolynomial ι K) N := polynomialEvaluation_isScalarTower K v
  let : Algebra.FormallyEtale (MvPolynomial ι K) N := formallyEtale_polynomialEvaluation hv.1
  refine ⟨kaehlerPolynomialEtaleBasis K N ι, fun i ↦ ?_⟩
  rw [kaehlerPolynomialEtaleBasis_apply]
  change KaehlerDifferential.D K N (MvPolynomial.aeval v (MvPolynomial.X i)) = _
  rw [MvPolynomial.aeval_X]

/-- The coordinate derivations of a transcendence basis in characteristic zero.
Used for the constants in Corollary 9.4 (`cor:full`). -/
theorem exists_dual_derivation {K N ι : Type} [Field K] [CharZero K] [Field N] [Algebra K N]
    {v : ι → N} (hv : IsTranscendenceBasis K v) (j : ι) :
    ∃ D : Derivation K N N, D (v j) = 1 ∧ ∀ i, i ≠ j → D (v i) = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_kaehlerBasis_of_transcendenceBasis hv
  let D := (b.coord j).compDer (KaehlerDifferential.D K N)
  have h (i : ι) : D (v i) = if i = j then 1 else 0 := by
    change b.coord j (KaehlerDifferential.D K N (v i)) = _
    rw [← hb i, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact ⟨D, (h j).trans (ite_eq_left rfl), fun i hi ↦ (h i).trans (ite_eq_right hi)⟩

/-- In characteristic zero a derivation vanishing on a transcendence basis is zero.
Used to compare derivations in Corollary 9.4 (`cor:full`). -/
theorem derivation_eq_zero {K L ι : Type} {M : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M]
    {v : ι → L} (hv : IsTranscendenceBasis K v) (D : Derivation K L M)
    (h : ∀ i, D (v i) = 0) (x : L) : D x = 0 := by
  obtain ⟨b, hb⟩ := exists_kaehlerBasis_of_transcendenceBasis hv
  have hD : D.liftKaehlerDifferential = 0 := b.ext fun i ↦ by
    rw [hb, Derivation.liftKaehlerDifferential_comp_D, h i, LinearMap.zero_apply]
  rw [← Derivation.liftKaehlerDifferential_comp_D D x, hD, LinearMap.zero_apply]

/-- Extend an independent family to a transcendence basis using only members of a given
basis. This is the exchange step for Corollary 9.4 (`cor:full`). -/
theorem exists_basis_between {K N ι κ : Type*} [Field K] [Field N] [Algebra K N]
    {v : ι → N} {p : κ → N} (hv : IsTranscendenceBasis K v) (hp : AlgebraicIndependent K p) :
    ∃ u : Set N, Set.range p ⊆ u ∧ u ⊆ Set.range p ∪ Set.range v ∧
      IsTranscendenceBasis K ((↑) : u → N) := by
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range p ∪ Set.range v)) N :=
    ⟨fun y ↦ (hv.isAlgebraic.isAlgebraic y).tower_top_of_subalgebra_le
      (Algebra.adjoin_mono Set.subset_union_right)⟩
  exact exists_isTranscendenceBasis_between _ _ Set.subset_union_left hp.coe_range

/-- **Horizontal derivations, field-theoretic form** (Corollary 9.4, `cor:full`).
Suppose `e` is a transcendence basis of `E/K` and its image is one of `N/C`. The coordinate
derivations along a transcendence basis of `C/K` preserve `C` and kill `E`, and their
common kernel is algebraic over `E`. -/
theorem exists_horizontal_derivations_of_bases {K E C N : Type} [Field K] [CharZero K]
    [Field E] [Field C] [Field N] [Algebra K E] [Algebra K C] [Algebra K N] [Algebra E N]
    [Algebra C N] [IsScalarTower K E N] [IsScalarTower K C N] {e : E}
    (he : IsTranscendenceBasis K (fun _ : Unit ↦ e))
    (ht : IsTranscendenceBasis C (fun _ : Unit ↦ algebraMap E N e)) :
    ∃ (ι : Type) (D : ι → Derivation K N N),
      (∀ j c, ∃ c', D j (algebraMap C N c) = algebraMap C N c') ∧
      (∀ j a, D j (algebraMap E N a) = 0) ∧
      ∀ x : N, (∀ j, D j x = 0) → IsAlgebraic E x := by
  have : FaithfulSMul K C :=
    (faithfulSMul_iff_algebraMap_injective K C).mpr (algebraMap K C).injective
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' K C
  have hv : IsTranscendenceBasis K
      (Sum.elim (fun _ : Unit ↦ algebraMap E N e) (algebraMap C N ∘ b)) := hb.sumElim_comp ht
  choose D hD₁ hD₀ using fun j : ι ↦ exists_dual_derivation hv (Sum.inr j)
  have hDt (j : ι) : D j (algebraMap E N e) = 0 := hD₀ j (Sum.inl ()) Sum.inl_ne_inr
  have hDb (j : ι) : D j (algebraMap C N (b j)) = 1 := hD₁ j
  have hDb' (j i : ι) (hij : i ≠ j) : D j (algebraMap C N (b i)) = 0 :=
    hD₀ j (Sum.inr i) fun h ↦ hij (Sum.inr.inj h)
  refine ⟨ι, D, fun j c ↦ ?_, fun j a ↦ ?_, fun x hx ↦ ?_⟩
  · -- `D j` restricts to the coordinate derivation of `C`
    obtain ⟨d, hd₁, hd₀⟩ := exists_dual_derivation hb j
    let Δ : Derivation K C N :=
      (D j).compAlgebraMap C - (Algebra.linearMap C N).compDer d
    have hΔ (i : ι) : Δ (b i) = 0 := by
      change D j (algebraMap C N (b i)) - algebraMap C N (d (b i)) = 0
      by_cases hij : i = j
      · subst hij
        rw [hDb, hd₁, map_one, sub_self]
      · rw [hDb' j i hij, hd₀ i hij, map_zero, sub_self]
    have hc : D j (algebraMap C N c) - algebraMap C N (d c) = 0 :=
      derivation_eq_zero hb Δ hΔ c
    exact ⟨d c, sub_eq_zero.mp hc⟩
  · exact derivation_eq_zero he ((D j).compAlgebraMap E) (fun _ ↦ hDt j) a
  · by_contra hxa
    have hp : AlgebraicIndependent K
        (Sum.elim (fun _ : Unit ↦ x) (algebraMap E N ∘ fun _ : Unit ↦ e)) :=
      he.1.sumElim_comp (algebraicIndependent_unique_type_iff.mpr hxa)
    obtain ⟨u, hpu, huv, hu⟩ := exists_basis_between hv hp
    have hxu : x ∈ u := hpu ⟨Sum.inl (), rfl⟩
    have htu : algebraMap E N e ∈ u := hpu ⟨Sum.inr (), rfl⟩
    -- the new basis omits some `b j`
    obtain ⟨j, hj⟩ : ∃ j, algebraMap C N (b j) ∉ u := by
      by_contra! h
      have hvu : Set.range
          (Sum.elim (fun _ : Unit ↦ algebraMap E N e) (algebraMap C N ∘ b)) ⊆ u := by
        rintro _ ⟨i | i, rfl⟩
        · exact htu
        · exact h i
      have hxv : x ∈ Set.range
          (Sum.elim (fun _ : Unit ↦ algebraMap E N e) (algebraMap C N ∘ b)) := by
        rw [hv.2 u hu.1 hvu]
        exact hxu
      obtain ⟨i | i, hi⟩ := hxv
      · have hi' : algebraMap E N e = x := hi
        exact hxa (by rw [← hi']; exact isAlgebraic_algebraMap e)
      · have hi' : algebraMap C N (b i) = x := hi
        have h₁ := hDb i
        rw [hi', hx i] at h₁
        exact zero_ne_one h₁
    -- `D j` kills the new basis, hence `b j`
    have hzero : ∀ y : u, D j (y : N) = 0 := by
      rintro ⟨y, hy⟩
      change D j y = 0
      rcases huv hy with ⟨i | i, rfl⟩ | ⟨i | i, rfl⟩
      · exact hx j
      · exact hDt j
      · exact hDt j
      · exact hDb' j i fun hij ↦ hj (by subst hij; exact hy)
    have h₁ := derivation_eq_zero hu (D j) hzero (algebraMap C N (b j))
    rw [hDb j] at h₁
    exact one_ne_zero h₁

/-- **Horizontal derivations for a chosen parameter** (Corollary 9.4, `cor:full`).
The parameter `t` comes from the original function field `E`. -/
theorem exists_horizontal_derivations_of_parameter {K E C T : Type} [Field K] [CharZero K]
    [Field E] [Algebra K E] [Field C] [Field T] [Algebra C T] [Algebra E T]
    (hE : IsCurveFunctionField K E) (i : K →+* C)
    (hi : (algebraMap C T).comp i = (algebraMap E T).comp (algebraMap K E))
    (B : IntermediateField C T)
    (hb : B = IntermediateField.adjoin C (Set.range (algebraMap E T)))
    (hB : IsCurveFunctionField C B) (N : IntermediateField B T) [FiniteDimensional B N]
    (t : B) (ht : Transcendental C t) (htE : (t : T) ∈ Set.range (algebraMap E T)) :
    ∃ (ι : Type) (D : ι → Derivation ℤ N N),
      (∀ j c, ∃ c', D j (algebraMap C N c) = algebraMap C N c') ∧
      (∀ j (x : N), (x : T) ∈ Set.range (algebraMap E T) → D j x = 0) ∧
      (∀ x : N, (∀ j, D j x = 0) → (x : T) ∈ algebraicClosure E T) ∧
      Transcendental C (algebraMap B N t) ∧ ∀ j, D j (algebraMap B N t) = 0 := by
  obtain ⟨e, he⟩ := htE
  have hEB (a : E) : algebraMap E T a ∈ B := by
    rw [hb]
    exact IntermediateField.subset_adjoin C _ ⟨a, rfl⟩
  let ε : E →+* N :=
    { toFun := fun a ↦ ⟨algebraMap E T a, N.algebraMap_mem ⟨algebraMap E T a, hEB a⟩⟩
      map_one' := Subtype.ext (map_one (algebraMap E T))
      map_mul' := fun a a' ↦ Subtype.ext (map_mul (algebraMap E T) a a')
      map_zero' := Subtype.ext (map_zero (algebraMap E T))
      map_add' := fun a a' ↦ Subtype.ext (map_add (algebraMap E T) a a') }
  let : Algebra K C := i.toAlgebra
  let : Algebra E N := ε.toAlgebra
  let : Algebra K N := (ε.comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K C N := IsScalarTower.of_algebraMap_eq fun k ↦
    Subtype.ext (RingHom.congr_fun hi k).symm
  have : IsScalarTower E N T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower C B N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic B N := Algebra.IsAlgebraic.of_finite B N
  have : FaithfulSMul B N :=
    (faithfulSMul_iff_algebraMap_injective B N).mpr (algebraMap B N).injective
  have het : algebraMap E N e = algebraMap B N t := Subtype.ext he
  have hBt : IsTranscendenceBasis C (fun _ : Unit ↦ t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_lift_trdeg_le_of_finite
      (by rw [hB.trdeg_eq_one]; simp)
  have hNt : IsTranscendenceBasis C (fun _ : Unit ↦ algebraMap E N e) := by
    have h := hBt.algebraMap_comp (A := N)
    have hfun : (algebraMap B N ∘ fun _ : Unit ↦ t) = fun _ : Unit ↦ algebraMap E N e :=
      funext fun _ ↦ het.symm
    rwa [hfun] at h
  have heK : AlgebraicIndependent K (fun _ : Unit ↦ e) :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K E N)
      (hNt.1.restrictScalars (algebraMap K C).injective)
  have heb : IsTranscendenceBasis K (fun _ : Unit ↦ e) :=
    heK.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by rw [hE.trdeg_eq_one]; simp)
  obtain ⟨ι, D, hDC, hDE, hker⟩ := exists_horizontal_derivations_of_bases heb hNt
  refine ⟨ι, fun j ↦ (D j).restrictScalars ℤ, fun j c ↦ hDC j c, ?_, ?_, ?_, ?_⟩
  · rintro j x ⟨a, ha⟩
    have hx : algebraMap E N a = x := Subtype.ext ha
    rw [← hx]
    exact hDE j a
  · intro x hx
    have h := (isAlgebraic_algebraMap_iff (algebraMap N T).injective).mpr
      (hker x fun j ↦ hx j)
    exact mem_algebraicClosure_iff.mpr h
  · rw [← het]
    exact hNt.1.transcendental ()
  · intro j
    rw [← het]
    exact hDE j e

end SectionConjecture.FreeCoverRigidity
