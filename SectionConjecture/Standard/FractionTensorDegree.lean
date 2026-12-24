import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The degree of a finite extension after extending the constants

Let `E ⊆ E'` be a finite extension of fields over `K`, and `k/K` a field such that `k ⊗_K E'` is a
domain, with fraction field `L'`; let `L` be the fraction field of `k ⊗_K E`. Then `L'` has degree
`[E' : E]` over `L`. For curves this says that `[k(Y) : k(X)] = [K(Y) : K(X)]` for a map `Y → X` of
geometrically integral curves over `K`.
-/

namespace SectionConjecture

open scoped TensorProduct

variable {K k E E' L L' : Type} [Field K] [Field k] [Algebra K k]
  [Field E] [Algebra K E] [Field E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K E E']
  [Field L] [Algebra (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L]
  [Field L'] [Algebra (k ⊗[K] E') L'] [IsFractionRing (k ⊗[K] E') L']

/-- **Standard result.** Let `E ⊆ E'` be a finite extension of fields over `K` and `k/K` a field,
and let `L`, `L'` be fraction fields of `k ⊗_K E` and `k ⊗_K E'`, with an inclusion `L → L'`
extending `k ⊗_K E → k ⊗_K E'`. Then `[L' : L] = [E' : E]`.

Proof: let `b` be a basis of `E'` over `E`. The images `e_i` of `1 ⊗ b_i` in `L'` span the image
of `k ⊗_K E'` over `L` (expand `c ⊗ y = Σ_i (c ⊗ b^*_i(y)) (1 ⊗ b_i)`), so their span `V` is a
subalgebra of `L'` of finite dimension over the field `L`, hence closed under inverses, hence all of
`L' = Frac(k ⊗_K E')`. They are independent over `L`: clearing denominators, a relation gives
`Σ_i a_i (1 ⊗ b_i) = 0` in `k ⊗_K E'` with `a_i ∈ k ⊗_K E`, and the coordinates of both sides in a
basis of `k` over `K` give `Σ_i a_{ij} b_i = 0` in `E'`, so every `a_{ij} = 0`. This is the
statement that `k` and `E'` are linearly disjoint over `K` and therefore `kE'` has degree
`[E' : E]` over `kE`
(S. Lang, *Algebra*, Graduate Texts in Mathematics 211, Springer, 2002, Ch. VIII, §3, "Linearly
disjoint extensions").

Searched: Mathlib, openai/math and TauCeti have the base change of ranks along tensor products
(`Module.finrank_baseChange`) and along localizations
(`Module.finrank_of_isLocalizedModule_of_free`), but not this statement. -/
theorem finrank_fractionRing_tensor [FiniteDimensional E E'] [Algebra L L']
    (hc : ∀ z : k ⊗[K] E, algebraMap L L' (algebraMap (k ⊗[K] E) L z) =
      algebraMap (k ⊗[K] E') L'
        (Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom K E E') z)) :
    Module.finrank L L' = Module.finrank E E' := by
  classical
  set incl := Algebra.TensorProduct.map (AlgHom.id k k) (IsScalarTower.toAlgHom K E E')
  let b := Module.finBasis E E'
  let e : Fin (Module.finrank E E') → L' := fun i ↦ algebraMap (k ⊗[K] E') L' (1 ⊗ₜ b i)
  set V := Submodule.span L (Set.range e)
  have hmulb (a : k ⊗[K] E) (y : E') :
      algebraMap (k ⊗[K] E') L' (incl a * (1 ⊗ₜ y)) =
        algebraMap (k ⊗[K] E) L a • algebraMap (k ⊗[K] E') L' (1 ⊗ₜ y) := by
    rw [map_mul, ← hc, ← Algebra.smul_def]
  -- the image of `k ⊗_K E'` lies in the span of the `e_i`
  have hspan (z : k ⊗[K] E') : algebraMap (k ⊗[K] E') L' z ∈ V := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add]; exact V.add_mem hz hw
    | tmul c y =>
      rw [← b.sum_repr y, TensorProduct.tmul_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have h : c ⊗ₜ[K] (b.repr y i • b i) = incl (c ⊗ₜ[K] b.repr y i) * (1 ⊗ₜ b i) := by
        rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          AlgHom.id_apply, Algebra.smul_def]
        rfl
      rw [h, hmulb]
      exact V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  -- the span is a subalgebra of finite dimension, hence a field, hence everything
  have hmul (x y : L') (hx : x ∈ V) (hy : y ∈ V) : x * y ∈ V := by
    have hVV : V * V ≤ V := by
      rw [Submodule.span_mul_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      change algebraMap (k ⊗[K] E') L' (1 ⊗ₜ b i) * algebraMap (k ⊗[K] E') L' (1 ⊗ₜ b j) ∈ V
      rw [← map_mul]
      exact hspan _
    exact hVV (Submodule.mul_mem_mul hx hy)
  have hone : (1 : L') ∈ V := by
    rw [← map_one (algebraMap (k ⊗[K] E') L')]
    exact hspan 1
  let T : Subalgebra L L' := V.toSubalgebra hone hmul
  have : FiniteDimensional L V := FiniteDimensional.span_of_finite L (Set.finite_range e)
  have : FiniteDimensional L T := this
  have hV : V = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (k ⊗[K] E') z
    have hy : algebraMap (k ⊗[K] E') L' y ∈ T := hspan y
    have hinv := T.inv_mem_of_algebraic (x := ⟨_, hy⟩)
      (IsIntegral.isAlgebraic ((IsIntegral.of_finite L (⟨_, hy⟩ : T)).map T.val))
    rw [div_eq_mul_inv]
    exact hmul _ _ (hspan x) hinv
  -- the `e_i` are independent: coordinates in a basis of `k` over `K`
  let 𝒞 := Module.Free.chooseBasis K k
  let Φ := TensorProduct.equivFinsuppOfBasisLeft (N := E') 𝒞
  let Ψ := TensorProduct.equivFinsuppOfBasisLeft (N := E) 𝒞
  have hΦ (a : k ⊗[K] E) (y : E') (j : Module.Free.ChooseBasisIndex K k) :
      Φ (incl a * (1 ⊗ₜ y)) j = algebraMap E E' (Ψ a j) * y := by
    induction a using TensorProduct.inductionOn with
    | add a a' ha ha' =>
      simp only [map_add, add_mul, Finsupp.coe_add, Pi.add_apply, ha, ha']
    | tmul c μ =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        AlgHom.id_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, ← smul_mul_assoc,
        ← map_smul]
      rfl
  have hind (a : Fin (Module.finrank E E') → k ⊗[K] E)
      (h : ∑ i, incl (a i) * (1 ⊗ₜ b i) = 0) (i : Fin (Module.finrank E E')) : a i = 0 := by
    refine Ψ.injective (Finsupp.ext fun j ↦ ?_)
    have hj := congrArg (fun z ↦ Φ z j) h
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, hΦ, map_zero,
      Finsupp.coe_zero, Pi.zero_apply, ← Algebra.smul_def] at hj
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ Ψ (a i) j) hj i
  have : Nontrivial (k ⊗[K] E) := (algebraMap (k ⊗[K] E) L).domain_nontrivial
  have hli : LinearIndependent L e := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    obtain ⟨⟨d, hd⟩, hdg⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (k ⊗[K] E))
      Finset.univ g
    choose a ha using fun i ↦ hdg i (Finset.mem_univ i)
    have hsum : algebraMap (k ⊗[K] E') L' (∑ i, incl (a i) * (1 ⊗ₜ b i)) = 0 := by
      rw [map_sum, Finset.sum_congr rfl fun i _ ↦ by
        rw [hmulb, ha i, Algebra.smul_def _ (g i), mul_smul], ← Finset.smul_sum]
      exact (congrArg _ hg).trans (smul_zero _)
    have h0 := hind a (IsFractionRing.injective (k ⊗[K] E') L' (hsum.trans (map_zero _).symm)) i
    have hdi : d • g i = 0 := by rw [← ha i, h0, map_zero]
    rw [Algebra.smul_def, mul_eq_zero] at hdi
    exact hdi.resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hV.ge), Fintype.card_fin]

end SectionConjecture
