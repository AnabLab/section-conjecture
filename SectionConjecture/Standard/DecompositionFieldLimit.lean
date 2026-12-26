import OAI.NumberTheory.Transcendence.Arith.Galois
import SectionConjecture.Standard.SectionBrauerIndex

/-!
# Ultralimits of valuation rings and their decomposition fields

Let `Ω/F` be an algebraic Galois extension and `M` an intermediate field. The space of valuation
rings of `Ω` is compact: a family `W i` of valuation rings has a limit along every ultrafilter `U`,
the elements that lie in `W i` for `U`-almost all `i` (`ultralimit`). If the `E i` exhaust `M` along
`U`, a finite extension of `F` in the decomposition field of the limit over `M` lies in the
decomposition field of `W i` over `E i` for `U`-almost all `i`
(`eventually_le_decompositionField`), by compactness of `Gal(Ω/F)`.

So the property that `D ⊗ E^h_W` is a domain for some valuation ring `W` passes from the finite
extensions `E` of `F` in `M` to `M` (`exists_valuation_of_forall_finite`). This is the use of
Corollary 19 in the first step of the proof of Theorem 25 of F. Pop and J. Stix,
arXiv:1111.1354v1, §4.
-/

open scoped TensorProduct Pointwise
open Filter

namespace SectionConjecture.Standard.DecompositionFieldLimit

open _root_.ValuationSubring IntermediateField
open OAI.NumberTheory.Transcendence (eventually_krull_apply_eq)

/-- The limit of a family of valuation rings along an ultrafilter. -/
def ultralimit {I L : Type*} [Field L] (U : Ultrafilter I) (W : I → ValuationSubring L) :
    ValuationSubring L where
  carrier := {x | ∀ᶠ i in U, x ∈ W i}
  mul_mem' hx hy := by filter_upwards [hx, hy] with i h h' using mul_mem h h'
  one_mem' := Eventually.of_forall fun i => (W i).one_mem
  add_mem' hx hy := by filter_upwards [hx, hy] with i h h' using add_mem h h'
  zero_mem' := Eventually.of_forall fun i => (W i).zero_mem
  neg_mem' hx := by filter_upwards [hx] with i h using neg_mem h
  mem_or_inv_mem' x := Ultrafilter.eventually_or.mp
    (Eventually.of_forall fun i => (W i).mem_or_inv_mem x)

theorem mem_ultralimit {I L : Type*} [Field L] {U : Ultrafilter I} {W : I → ValuationSubring L}
    {x : L} : x ∈ ultralimit U W ↔ ∀ᶠ i in U, x ∈ W i := Iff.rfl

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

theorem mem_decompositionSubgroup_iff {W : ValuationSubring Ω} {σ : Gal(Ω/F)} :
    σ ∈ decompositionSubgroup F W ↔ ∀ x, σ x ∈ W ↔ x ∈ W := by
  constructor
  · intro h x
    have h' : σ • W = W := h
    conv_lhs => rw [← h']
    exact smul_mem_pointwise_smul_iff
  · intro h
    change σ • W = W
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← h]
    change σ (σ⁻¹ x) ∈ W ↔ _
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

/-- A finite extension of `F` in the decomposition field of a limit of valuation rings `W i` over
`M` lies in the decomposition field of `W i` over `E i` for almost all `i`, if every element of `M`
lies in almost all `E i`. -/
theorem eventually_le_decompositionField [IsGalois F Ω] {I : Type*} (U : Ultrafilter I)
    (W : I → ValuationSubring Ω) (E : I → IntermediateField F Ω) (M : IntermediateField F Ω)
    (hE : ∀ m ∈ M, ∀ᶠ i in U, m ∈ E i) (N : IntermediateField F Ω) [FiniteDimensional F N]
    (hN : N ≤ fixedField (decompositionSubgroup F (ultralimit U W) ⊓ M.fixingSubgroup)) :
    ∀ᶠ i in U, N ≤ fixedField (decompositionSubgroup F (W i) ⊓ (E i).fixingSubgroup) := by
  classical
  by_contra hne
  rw [← Ultrafilter.eventually_not] at hne
  -- choose automorphisms that violate the conclusion, and take their limit
  have hτ (i : I) : ∃ τ : Gal(Ω/F),
      ¬ N ≤ fixedField (decompositionSubgroup F (W i) ⊓ (E i).fixingSubgroup) →
      τ ∈ decompositionSubgroup F (W i) ⊓ (E i).fixingSubgroup ∧ τ ∉ N.fixingSubgroup := by
    by_cases h : N ≤ fixedField (decompositionSubgroup F (W i) ⊓ (E i).fixingSubgroup)
    · exact ⟨1, fun h' => absurd h h'⟩
    · rw [IntermediateField.le_iff_le, SetLike.not_le_iff_exists] at h
      obtain ⟨τ, h1, h2⟩ := h
      exact ⟨τ, fun _ => ⟨h1, h2⟩⟩
  choose τ hτ using hτ
  obtain ⟨σ, -, hσ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map τ) (by simp)
  have hlim (x : Ω) : ∀ᶠ i in U, τ i x = σ x :=
    hσ (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) σ)
  have hσW : σ ∈ decompositionSubgroup F (ultralimit U W) := by
    rw [mem_decompositionSubgroup_iff]
    intro x
    rw [mem_ultralimit, mem_ultralimit]
    refine eventually_congr ?_
    filter_upwards [hne, hlim x] with i hi hx
    rw [← hx]
    exact mem_decompositionSubgroup_iff.mp (hτ i hi).1.1 x
  have hσM : σ ∈ M.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro m hm
    obtain ⟨i, hi, hmi, hx⟩ := (hne.and ((hE m hm).and (hlim m))).exists
    rw [← hx]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hτ i hi).1.2 m hmi
  have hσN : σ ∈ N.fixingSubgroup := (IntermediateField.le_iff_le _ _).mp hN ⟨hσW, hσM⟩
  have hopen : ∀ᶠ i in U, τ i ∈ N.fixingSubgroup := hσ (N.fixingSubgroup_isOpen.mem_nhds hσN)
  obtain ⟨i, hi, hi'⟩ := (hne.and hopen).exists
  exact (hτ i hi).2 hi'

/-- **Passage to an algebraic extension by compactness.** Suppose that every finite extension `E`
of `F` in `M` has a valuation ring `W` of `Ω`, containing `S` and not `y`, such that `D` stays a
domain over the decomposition field of `W` over `E`. Then so does `M`. -/
theorem exists_valuation_of_forall_finite {k : Type*} [Field k] [Algebra k F] [Algebra k Ω]
    [IsScalarTower k F Ω] [IsGalois F Ω] (D : Type*) [Ring D] [Nontrivial D] [Algebra k D]
    (S : Set Ω) (y : Ω) (M : IntermediateField F Ω)
    (h : ∀ E ≤ M, FiniteDimensional F E → ∃ W : ValuationSubring Ω, S ⊆ W ∧ y ∉ W ∧
      IsDomain (D ⊗[k] fixedField (decompositionSubgroup F W ⊓ E.fixingSubgroup))) :
    ∃ W : ValuationSubring Ω, S ⊆ W ∧ y ∉ W ∧
      IsDomain (D ⊗[k] fixedField (decompositionSubgroup F W ⊓ M.fixingSubgroup)) := by
  let I := {E : IntermediateField F Ω // E ≤ M ∧ FiniteDimensional F E}
  have : Nonempty I := ⟨⟨⊥, bot_le, inferInstance⟩⟩
  have : IsDirectedOrder I := ⟨fun E E' =>
    have := E.2.2
    have := E'.2.2
    ⟨⟨E.1 ⊔ E'.1, sup_le E.2.1 E'.2.1, inferInstance⟩, le_sup_left (a := E.1),
      le_sup_right (a := E.1)⟩⟩
  choose W hS hy hW using fun E : I => h E.1 E.2.1 E.2.2
  let U : Ultrafilter I := Ultrafilter.of atTop
  have hU : (U : Filter I) ≤ atTop := Ultrafilter.of_le _
  have hE (m : Ω) (hm : m ∈ M) : ∀ᶠ E : I in U, m ∈ E.1 := by
    have : FiniteDimensional F F⟮m⟯ :=
      adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic m).isIntegral
    let E₀ : I := ⟨F⟮m⟯, adjoin_simple_le_iff.mpr hm, this⟩
    exact hU ((eventually_ge_atTop E₀).mono fun E hE => hE (mem_adjoin_simple_self F m))
  refine ⟨ultralimit U W, fun x hx => Eventually.of_forall fun E => hS E hx, fun hyU => ?_, ?_⟩
  · obtain ⟨E, hE⟩ := (mem_ultralimit.mp hyU).exists
    exact hy E hE
  · refine SectionBrauerIndex.isDomain_tensor_of_forall_finite D _ fun N hN _ => ?_
    obtain ⟨E, hNE⟩ := (eventually_le_decompositionField U W (fun E => E.1) M hE N hN).exists
    exact ⟨_, hNE, hW E⟩

end SectionConjecture.Standard.DecompositionFieldLimit
