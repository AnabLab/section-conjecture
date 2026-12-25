import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.NumberTheory.Padics.Module

/-!
# An open p-adic lattice and its inverse image
-/

open Module Topology

namespace SectionConjecture.Standard.Mattuck

/-- A closed additive subgroup spanning a finite-dimensional p-adic vector space contains
an open copy of the full-rank lattice of p-adic integers. -/
theorem exists_open_lattice (p : ℕ) [Fact p.Prime] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℚ_[p] E] [FiniteDimensional ℚ_[p] E] (H : AddSubgroup E)
    (hc : IsClosed (H : Set E)) (hs : Submodule.span ℚ_[p] (H : Set E) = ⊤) :
    ∃ U : AddSubgroup E, U ≤ H ∧ IsOpen (U : Set E) ∧
      Nonempty (U ≃+ (Fin (Module.finrank ℚ_[p] E) → ℤ_[p])) := by
  classical
  have hspan : ⊤ ≤ Submodule.span ℚ_[p] (H : Set E) := hs.ge
  let b₀ := Basis.ofSpan hspan
  let := FiniteDimensional.fintypeBasisIndex b₀
  let ι := Fin (Module.finrank ℚ_[p] E)
  let reindex := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let b : Basis ι ℚ_[p] E := b₀.reindex reindex
  have hb (i : ι) : b i ∈ H := by
    change b₀.reindex reindex i ∈ H
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hspan (Set.mem_range_self (reindex.symm i))
  let coePi : (ι → ℤ_[p]) →+ (ι → ℚ_[p]) :=
    { toFun := Pi.map fun _ ↦ (↑)
      map_zero' := by funext i; exact PadicInt.coe_zero
      map_add' x y := by funext i; exact PadicInt.coe_add (x i) (y i) }
  let f : (ι → ℤ_[p]) →+ E :=
    b.equivFunL.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom.comp coePi
  have hcoe : IsOpenEmbedding coePi := by
    change IsOpenEmbedding (Pi.map fun _ : ι ↦ ((↑) : ℤ_[p] → ℚ_[p]))
    exact IsOpenEmbedding.piMap fun _ ↦ PadicInt.isOpenEmbedding_coe
  have hf : IsOpenEmbedding f := b.equivFunL.symm.toHomeomorph.isOpenEmbedding.comp hcoe
  refine ⟨f.range, ?_, ?_, ⟨(AddMonoidHom.ofInjective hf.injective).symm⟩⟩
  · rintro _ ⟨c, rfl⟩
    change b.equivFun.symm (coePi c) ∈ H
    rw [Basis.equivFun_symm_apply]
    let _ : Module ℤ_[p] E := Module.compHom E PadicInt.Coe.ringHom
    let _ : ContinuousSMul ℤ_[p] E :=
      ⟨(PadicInt.isOpenEmbedding_coe.continuous.comp continuous_fst).smul continuous_snd⟩
    let closedH : ClosedAddSubgroup E := ⟨H, hc⟩
    exact H.sum_mem fun i _ ↦ closedH.padicInt_smul_mem p (hb i) (c i)
  · exact hf.isOpen_range

/-- Pull a full lattice back through a continuous additive map with discrete
kernel. Passing to an open subgroup of the compact source preserves the span
because the index is finite. -/
theorem exists_isOpen_of_log (p : ℕ) [Fact p.Prime] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℚ_[p] E] [FiniteDimensional ℚ_[p] E] {G : Type} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    (f : G →+ E) (hf : Continuous f) (hs : Submodule.span ℚ_[p] (Set.range f) = ⊤)
    (H : AddSubgroup G) (hH : IsOpen (H : Set G)) (hk : ∀ x ∈ H, f x = 0 → x = 0) :
    ∃ U : AddSubgroup G, IsOpen (U : Set G) ∧
      Nonempty (U ≃+ (Fin (finrank ℚ_[p] E) → ℤ_[p])) := by
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  have hm : (H.index : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by rw [H.index_eq_card]; exact Nat.card_pos.ne')
  have hc : IsClosed (H.map f : Set E) :=
    ((H.isClosed_of_isOpen hH).isCompact.image hf).isClosed
  have hspan : Submodule.span ℚ_[p] (H.map f : Set E) = ⊤ := by
    refine eq_top_iff.mpr (hs ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨x, rfl⟩
    have hx : (H.index : ℚ_[p]) • f x ∈ Submodule.span ℚ_[p] (H.map f : Set E) := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]
      exact Submodule.subset_span (AddSubgroup.mem_map_of_mem f (H.nsmul_index_mem x))
    change f x ∈ Submodule.span ℚ_[p] (H.map f : Set E)
    simpa only [inv_smul_smul₀ hm] using!
      (Submodule.smul_mem _ (H.index : ℚ_[p])⁻¹ hx)
  obtain ⟨V, hV, ho, ⟨e⟩⟩ := exists_open_lattice p (H.map f) hc hspan
  let U := H ⊓ V.comap f
  let g : U →+ V := (f.comp U.subtype).codRestrict V fun x ↦ x.property.2
  have hg : Function.Bijective g := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply hk _ (H.sub_mem x.property.1 y.property.1)
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val he)
    · intro y
      obtain ⟨x, hx, he⟩ := hV y.property
      exact ⟨⟨x, hx, show f x ∈ V from he.symm ▸ y.property⟩, Subtype.ext he⟩
  exact ⟨U, hH.inter (ho.preimage hf), ⟨(AddEquiv.ofBijective g hg).trans e⟩⟩

end SectionConjecture.Standard.Mattuck
