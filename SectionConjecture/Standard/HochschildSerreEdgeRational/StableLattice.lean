import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Stable integral coordinates for a compact group action
-/

noncomputable section

open CategoryTheory Topology Filter

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime] {N : Type} [Group N] [TopologicalSpace N]
  [CompactSpace N]

/-- A compact group acting continuously on a finite-dimensional `ℚ_p`-vector space
preserves a finite free open `ℤ_p`-submodule. Take the intersection of the translates
of the coordinate lattice. Compactness makes this intersection a neighborhood of zero. -/
theorem exists_stable_open_padic_lattice (M : TopRep.{0} ℚ_[p] N)
    [Module ℤ_[p] M.V] [IsScalarTower ℤ_[p] ℚ_[p] M.V]
    [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    (hM : Continuous fun x : N × M.V ↦ M.ρ x.1 x.2) :
    ∃ T : Submodule ℤ_[p] M.V, IsOpen (T : Set M.V) ∧ Module.Finite ℤ_[p] T ∧
      ∀ g : N, ∀ x ∈ T, M.ρ g x ∈ T := by
  let ι := Fin (Module.finrank ℚ_[p] M.V)
  let e : (ι → ℚ_[p]) ≃L[ℚ_[p]] M.V :=
    (Module.finBasis ℚ_[p] M.V).equivFun.symm.toContinuousLinearEquiv
  let f : (ι → ℤ_[p]) →ₗ[ℤ_[p]] M.V :=
    (e.toLinearEquiv.toLinearMap.restrictScalars ℤ_[p]).comp
      (LinearMap.pi fun i ↦ (Algebra.linearMap ℤ_[p] ℚ_[p]).comp (LinearMap.proj i))
  have hf : IsOpenEmbedding f :=
    e.toHomeomorph.isOpenEmbedding.comp
      (IsOpenEmbedding.piMap (f := fun _ : ι ↦ ((↑) : ℤ_[p] → ℚ_[p]))
        fun _ ↦ PadicInt.isOpenEmbedding_coe)
  let T : Submodule ℤ_[p] M.V :=
    { carrier := {x | ∀ g : N, M.ρ g x ∈ LinearMap.range f}
      zero_mem' := fun g ↦ by rw [map_zero]; exact Submodule.zero_mem _
      add_mem' := fun {x y} hx hy g ↦ by rw [map_add]; exact Submodule.add_mem _ (hx g) (hy g)
      smul_mem' := fun a x hx g ↦ by
        rw [← IsScalarTower.algebraMap_smul ℚ_[p], map_smul,
          IsScalarTower.algebraMap_smul]
        exact Submodule.smul_mem _ a (hx g) }
  have hT : T ≤ LinearMap.range f := by
    intro x hx
    simpa only [map_one, one_apply_eq_self] using hx 1
  have hopen : IsOpen (LinearMap.range f : Set M.V) := hf.isOpen_range
  have htube := generalized_tube_lemma (isCompact_univ (X := N))
    (isCompact_singleton (x := (0 : M.V))) (hopen.preimage hM)
    (by rintro ⟨g, x⟩ ⟨_, hx⟩; change x = 0 at hx; subst x
        exact show M.ρ g 0 ∈ LinearMap.range f by rw [map_zero]; exact Submodule.zero_mem _)
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := htube
  refine ⟨T, T.toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_, ?_, ?_⟩
  · exact mem_of_superset (hv.mem_nhds (hv0 (Set.mem_singleton _))) fun x hx g ↦
      huv (show (g, x) ∈ u ×ˢ v from ⟨hu (Set.mem_univ _), hx⟩)
  · exact Module.Finite.of_injective (Submodule.inclusion hT) (Submodule.inclusion_injective hT)
  · intro g x hx g'
    rw [← mul_apply_eq_comp, ← map_mul]
    exact hx _

/-- A continuous finite-dimensional `ℚ_p`-representation of a compact group has
a stable lattice with integral coordinates, open in the original representation. -/
theorem exists_padic_lattice_rep (M : TopRep.{0} ℚ_[p] N)
    [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
    (hM : Continuous fun x : N × M.V ↦ M.ρ x.1 x.2) :
    ∃ (n : ℕ) (ρ : ContRepresentation ℤ_[p] N (Fin n → ℤ_[p]))
      (f : (Fin n → ℤ_[p]) →SL[algebraMap ℤ_[p] ℚ_[p]] M.V),
      (∀ g x, f (ρ g x) = M.ρ g (f x)) ∧ IsOpenEmbedding f ∧
      (∀ y : M.V, ∃ a : ℕ, (p : ℚ_[p]) ^ a • y ∈ Set.range f) ∧
      ∀ x, Continuous fun g ↦ ρ g x := by
  let : Module ℤ_[p] M.V := Module.compHom M.V (algebraMap ℤ_[p] ℚ_[p])
  let : IsScalarTower ℤ_[p] ℚ_[p] M.V :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨T, hopen, hfin, hT⟩ := exists_stable_open_padic_lattice M hM
  let n := Module.finrank ℤ_[p] T
  have := Module.IsTorsionFree.trans_faithfulSMul ℤ_[p] ℚ_[p] M.V
  let b := Module.finBasis ℤ_[p] T
  let e : (Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] T := b.equivFun.symm
  let f₀ := T.subtype.comp e.toLinearMap
  have hc : Continuous f₀ := by
    change Continuous fun x : Fin n → ℤ_[p] ↦ (b.equivFun.symm x : M.V)
    simp only [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact continuous_finsetSum _ fun i _ ↦
      ((PadicInt.isOpenEmbedding_coe.continuous.comp (continuous_apply i)).smul continuous_const)
  let f : (Fin n → ℤ_[p]) →SL[algebraMap ℤ_[p] ℚ_[p]] M.V :=
    { toFun := f₀
      map_add' := map_add f₀
      map_smul' := fun a x ↦ f₀.map_smul a x
      cont := hc }
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  have he := (hc.isClosedEmbedding hi).isEmbedding
  have hf : IsOpenEmbedding f := by
    refine ⟨he, ?_⟩
    rwa [show Set.range f = (T : Set M.V) from Set.ext fun y ↦ by
      constructor
      · rintro ⟨x, rfl⟩
        exact (e x).property
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩]
  let α (g : N) (x : Fin n → ℤ_[p]) := e.symm ⟨M.ρ g (f x), hT g _ (e x).2⟩
  have ha (g : N) (x : Fin n → ℤ_[p]) : f (α g x) = M.ρ g (f x) :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let A (g : N) : (Fin n → ℤ_[p]) →L[ℤ_[p]] (Fin n → ℤ_[p]) :=
    { toFun := α g
      map_add' := fun x y ↦ hi (by simp only [ha, map_add])
      map_smul' := fun a x ↦ hi (by simp only [ha, map_smulₛₗ, RingHom.id_apply])
      cont := he.continuous_iff.mpr (by
        change Continuous (f ∘ α g)
        simp only [Function.comp_def, ha]
        exact (M.ρ g).continuous.comp hc) }
  let ρ : ContRepresentation ℤ_[p] N (Fin n → ℤ_[p]) := .ofMonoidHom
    { toFun := A
      map_one' := ContinuousLinearMap.ext fun x ↦ hi (by
        change f (α 1 x) = f x
        rw [ha, map_one, one_apply_eq_self])
      map_mul' := fun g h ↦ ContinuousLinearMap.ext fun x ↦ hi (by
        change f (α (g * h) x) = f (α g (α h x))
        rw [ha, ha, ha, map_mul, mul_apply_eq_comp]) }
  refine ⟨n, ρ, f, ha, hf, ?_, ?_⟩
  · intro y
    have h : Tendsto (fun k : ℕ ↦ (p : ℚ_[p]) ^ k • y) atTop (𝓝 (0 : M.V)) := by
      simpa only [zero_smul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul_const y
    exact (h.eventually (hf.isOpen_range.mem_nhds ⟨0, map_zero f⟩)).exists
  · intro x
    apply he.continuous_iff.mpr
    change Continuous fun g : N ↦ f (α g x)
    simp only [ha]
    exact hM.comp (continuous_id.prodMk continuous_const)

end SectionConjecture.Standard
