import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Ranks of linear maps on subspaces

Linear algebra for §3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026,
`03-tangent.tex`): the rank of a linear map on a subspace grows by at most the dimension added to
the domain (`lem:finite-directions`), and a rank upper bound is closed under limits
(`prop:tangent`).
-/

open Module Filter
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]

/-- The rank on a larger subspace grows by at most the dimension added to the domain. -/
theorem finrank_map_add_le [FiniteDimensional L V] (g : V →ₗ[L] W) {U U' : Submodule L V}
    (h : U ≤ U') : finrank L (U'.map g) + finrank L U ≤ finrank L (U.map g) + finrank L U' := by
  have h1 := g.finrank_map_add_finrank_inf_ker U
  have h2 := g.finrank_map_add_finrank_inf_ker U'
  have h3 := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker g) h)
  omega

/-- The dimension of a product of subspaces. -/
theorem finrank_submodule_pi {ι : Type*} [Fintype ι] [FiniteDimensional L V]
    (P : ι → Submodule L V) :
    finrank L (Submodule.pi Set.univ P) = ∑ l, finrank L (P l) := by
  let e : Submodule.pi Set.univ P ≃ₗ[L] ∀ l, P l :=
    { toFun := fun v l => ⟨v.1 l, v.2 l (Set.mem_univ l)⟩
      invFun := fun v => ⟨fun l => (v l).1, fun l _ => (v l).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-- The rank of a linear map which depends continuously on a parameter does not drop near a point:
a rank upper bound is closed under limits of linear maps (`prop:tangent`, `03-tangent.tex`, lines
444–449). -/
theorem eventually_finrank_map_le {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {m : ℕ}
    (M : Fin m → V →ₗ[ℂ] W) (U : Submodule ℂ V) (w : Fin m → ℝ) :
    ∀ᶠ q : Fin m → ℝ in 𝓝 w, finrank ℂ (U.map (∑ a, (w a : ℂ) • M a)) ≤
      finrank ℂ (U.map (∑ a, (q a : ℂ) • M a)) := by
  let g (q : Fin m → ℝ) : V →ₗ[ℂ] W := ∑ a, (q a : ℂ) • M a
  let b := Module.finBasis ℂ (U.map (g w))
  choose x hxU hx using fun i => Submodule.mem_map.mp (b i).2
  let e := (Module.finBasis ℂ W).equivFun
  have hind : LinearIndependent ℂ fun i => e (g w (x i)) := by
    have h1 : LinearIndependent ℂ fun i => ((b i : U.map (g w)) : W) :=
      b.linearIndependent.map' (U.map (g w)).subtype (Submodule.ker_subtype _)
    simp only [hx]
    exact h1.map' e.toLinearMap e.ker
  have hcont : Continuous fun q : Fin m → ℝ => fun i => e (g q (x i)) := by
    refine continuous_pi fun i => ?_
    have : (fun q : Fin m → ℝ => e (g q (x i))) =
        fun q => ∑ a, (q a : ℂ) • e (M a (x i)) := by
      funext q
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [this]
    fun_prop
  filter_upwards [hcont.continuousAt.eventually hind.eventually] with q hq
  have h2 : LinearIndependent ℂ fun i => (⟨g q (x i), Submodule.mem_map_of_mem (hxU i)⟩ :
      U.map (g q)) := by
    refine LinearIndependent.of_comp (e.toLinearMap ∘ₗ (U.map (g q)).subtype) ?_
    exact hq
  have h3 := h2.fintype_card_le_finrank
  rwa [Fintype.card_fin] at h3

section Matrix

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {m s : ℕ}
  (M : Fin m → Fin s → Fin s → V →ₗ[ℂ] W) (c : Fin m → ℂ)

/-- The linear combination `∑ a, c a • M a` of matrices of linear maps. -/
def matrixMap : (Fin s → V) →ₗ[ℂ] (Fin s → W) :=
  LinearMap.pi fun l => ∑ a, ∑ j, c a • M a l j ∘ₗ LinearMap.proj j

/-- The value of a linear combination of matrices of linear maps. -/
theorem matrixMap_apply (v : Fin s → V) (l : Fin s) :
    matrixMap M c v l = ∑ a, ∑ j, c a • M a l j (v j) := by
  simp [matrixMap]

/-- A linear combination of matrices is linear in the coefficients. -/
theorem matrixMap_eq_sum :
    matrixMap M c =
      ∑ a, c a • (LinearMap.pi fun l => ∑ j, M a l j ∘ₗ LinearMap.proj j :
        (Fin s → V) →ₗ[ℂ] (Fin s → W)) := by
  refine LinearMap.ext fun v => funext fun l => ?_
  rw [matrixMap_apply]
  simp [Finset.smul_sum]

/-- The image of a product of ranges under a linear combination of matrices is spanned by the
values `f x` on the points of the product. -/
theorem map_pi_range {U : Type*} [AddCommGroup U] [Module ℂ U] (N : Fin s → U →ₗ[ℂ] V)
    (f : (Fin s → U) → Fin s → W)
    (hf : ∀ x l, f x l = ∑ a, ∑ j, c a • M a l j (N j (x j))) :
    (Submodule.pi Set.univ fun l => LinearMap.range (N l)).map (matrixMap M c) =
      Submodule.span ℂ (Set.range f) := by
  have key (x : Fin s → U) : matrixMap M c (fun j => N j (x j)) = f x := by
    funext l
    rw [matrixMap_apply, hf]
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    choose x hx using fun l => hv l (Set.mem_univ l)
    refine Submodule.subset_span ⟨x, ?_⟩
    rw [← funext hx]
    exact (key x).symm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, fun l _ => ⟨x l, rfl⟩, key x⟩

end Matrix

end SectionConjecture.Phase2.AllHigh
