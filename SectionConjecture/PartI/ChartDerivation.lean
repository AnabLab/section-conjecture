import SectionConjecture.Ported.WeilCurves.FunctionField.Chart
import OAI.AlgebraicGeometry.Foundations.Scheme.StrictTranscendenceDrop
import SectionConjecture.PartI.ConstantCharts

/-!
# Realizing the constant extension in a common overfield

For Corollary 9.4 (`cor:full`), the compositum of a curve field and extended constants
is the fraction field of their tensor product if an old parameter stays transcendental.
On the corresponding affine chart every regular function is a linear combination
of old regular functions. Coefficient derivations therefore preserve the chart.
-/

namespace SectionConjecture.ConstantExtension

open OAI.AlgebraicGeometry.Foundations.Scheme
open scoped TensorProduct

noncomputable section

/-- The multiplication map presents the compositum as the fraction field of the
tensor product. The presentation respects the given inclusion of the old function field. -/
theorem exists_tensor_fraction_of_compositum {K E C T : Type}
    [Field K] [CharZero K] [Field E] [Algebra K E] [Field C] [CharZero C]
    [Field T] [Algebra C T] [Algebra E T]
    (hE : IsCurveFunctionField K E) (i : K →+* C)
    (hi : (algebraMap C T).comp i = (algebraMap E T).comp (algebraMap K E))
    (B : IntermediateField C T)
    (hb : B = IntermediateField.adjoin C (Set.range (algebraMap E T)))
    (t : B) (ht : Transcendental C t) (htE : (t : T) ∈ Set.range (algebraMap E T)) :
    letI : Algebra K C := i.toAlgebra
    ∃ (_ : Algebra (C ⊗[K] E) B), IsScalarTower C (C ⊗[K] E) B ∧
      IsFractionRing (C ⊗[K] E) B ∧ ∀ x : E, (inc (K := K) C B x : T) = algebraMap E T x := by
  let : Algebra K C := i.toAlgebra
  let : Algebra K T := ((algebraMap C T).comp i).toAlgebra
  have : IsScalarTower K C T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K C B := IsScalarTower.of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K C T a)
  let j₀ : E →ₐ[K] T :=
    { toRingHom := algebraMap E T
      commutes' := fun a ↦ (DFunLike.congr_fun hi a).symm }
  let j : E →ₐ[K] B := j₀.codRestrict (B.toSubalgebra.restrictScalars K) fun x ↦ by
    change algebraMap E T x ∈ B
    rw [hb]
    exact IntermediateField.subset_adjoin C _ ⟨x, rfl⟩
  let R := C ⊗[K] E
  let μ : R →ₐ[C] B := Algebra.TensorProduct.lift (Algebra.ofId C B) j (fun _ _ ↦ mul_comm _ _)
  have hμ_right (x : E) : μ ((1 : C) ⊗ₜ[K] x) = j x := by
    calc
      _ = Algebra.ofId C B 1 * j x :=
        Algebra.TensorProduct.lift_tmul (Algebra.ofId C B) j (fun _ _ ↦ mul_comm _ _) 1 x
      _ = _ := by rw [map_one, one_mul]
  have : IsDomain R := tensor_domain C hE
  let D := FractionRing R
  have htr : Algebra.trdeg C R ≤ 1 :=
    (trdeg_le_of_injective (IsScalarTower.toAlgHom C R D)
      (IsFractionRing.injective R D)).trans_eq (curve (k := C) hE D).trdeg_eq_one
  obtain ⟨x, hx⟩ := htE
  let v : Unit → R := fun _ ↦ (1 : C) ⊗ₜ[K] x
  have hv : AlgebraicIndependent C (μ ∘ v) := algebraicIndependent_unique_type_iff.mpr (by
    change Transcendental C (μ ((1 : C) ⊗ₜ[K] x))
    rw [hμ_right, show j x = t from Subtype.ext hx]
    exact ht)
  have hvb : IsTranscendenceBasis C v :=
    (hv.of_comp μ).isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using htr)
  have hμ : Function.Injective μ :=
    StrictTranscendenceDrop.injective_of_transcendenceBasis_image_independent μ hvb hv
  let ν : D →ₐ[C] B := IsFractionRing.liftAlgHom hμ
  have hν (z : R) : ν (algebraMap R D z) = μ z := IsFractionRing.lift_algebraMap hμ z
  have hle : B ≤ (B.val.comp ν).fieldRange := by
    apply hb.le.trans
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨algebraMap R D ((1 : C) ⊗ₜ[K] u), ?_⟩
    change (ν (algebraMap R D ((1 : C) ⊗ₜ[K] u)) : T) = algebraMap E T u
    rw [hν, hμ_right]
    rfl
  have hs : Function.Surjective ν := fun b ↦ by
    obtain ⟨a, ha⟩ := hle b.property
    exact ⟨a, Subtype.ext ha⟩
  let : Algebra R B := μ.toAlgebra
  have hTower : IsScalarTower C R B :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (μ.commutes c).symm
  let g : D →ₐ[R] B := { ν.toRingHom with commutes' := hν }
  have hFrac : IsFractionRing R B :=
    IsFractionRing.of_algEquiv (AlgEquiv.ofBijective g ⟨ν.injective, hs⟩)
  refine ⟨μ.toAlgebra, hTower, hFrac, fun x ↦ ?_⟩
  change (μ ((1 : C) ⊗ₜ[K] x) : T) = algebraMap E T x
  rw [hμ_right]
  rfl

end

open WeilCurves.FunctionField (chartRing)

/-- A derivation preserving the new constants and killing the original field
preserves the affine chart of a parameter from the original field
(Corollary 9.4, `cor:full`). -/
theorem derivation_preserves_chart_of_tensor {K E C T : Type}
    [Field K] [CharZero K] [Field E] [Algebra K E] [Field C] [Algebra K C]
    [Field T] [Algebra C T] [Algebra E T]
    (hE : IsCurveFunctionField K E) (B : IntermediateField C T)
    [Algebra (C ⊗[K] E) B] [IsScalarTower C (C ⊗[K] E) B] [IsFractionRing (C ⊗[K] E) B]
    (hinc : ∀ x : E, (inc (K := K) C B x : T) = algebraMap E T x)
    (N : IntermediateField B T)
    (t : B) (ht : Transcendental C t) (htE : (t : T) ∈ Set.range (algebraMap E T))
    (D : Derivation ℤ N N)
    (hDC : ∀ c, ∃ c', D (algebraMap C N c) = algebraMap C N c')
    (hDE : ∀ x : N, (x : T) ∈ Set.range (algebraMap E T) → D x = 0) :
    ∀ b ∈ chartRing C t, ∃ b' ∈ chartRing C t, D (algebraMap B N b) = algebraMap B N b' := by
  obtain ⟨x, hx⟩ := htE
  let j := inc (K := K) (E := E) C B
  have hxt : j x = t := Subtype.ext ((hinc x).trans hx)
  have hc : j.comp (algebraMap K E) = (algebraMap C B).comp (algebraMap K C) := by
    apply RingHom.ext
    intro a
    change algebraMap (C ⊗[K] E) B ((1 : C) ⊗ₜ[K] algebraMap K E a) =
      algebraMap C B (algebraMap K C a)
    rw [IsScalarTower.algebraMap_apply C (C ⊗[K] E) B,
      ← IsScalarTower.algebraMap_apply K C (C ⊗[K] E)]
    exact congrArg (algebraMap (C ⊗[K] E) B)
      ((Algebra.TensorProduct.includeRight : E →ₐ[K] C ⊗[K] E).commutes a)
  have hxtr : Transcendental K x := by
    intro halg
    apply ht
    rw [← hxt]
    exact (IsIntegral.map_of_comp_eq (algebraMap K C) j hc.symm halg.isIntegral).isAlgebraic
  subst t
  let A := chart K x
  let g : C ⊗[K] A →+* B :=
    (algebraMap (C ⊗[K] E) B).comp
      (Algebra.TensorProduct.map (AlgHom.id C C) A.val).toRingHom
  have htmul (c : C) (u : A) : g (c ⊗ₜ[K] u) = algebraMap C B c * j (u : E) := by
    change algebraMap (C ⊗[K] E) B
      (Algebra.TensorProduct.map (AlgHom.id C C) A.val (c ⊗ₜ[K] u)) = _
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change algebraMap (C ⊗[K] E) B (c ⊗ₜ[K] (u : E)) = _
    rw [IsScalarTower.algebraMap_apply C (C ⊗[K] E) B]
    change _ = algebraMap (C ⊗[K] E) B (c ⊗ₜ[K] (1 : E)) *
      algebraMap (C ⊗[K] E) B ((1 : C) ⊗ₜ[K] (u : E))
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hG (z : C ⊗[K] A) :
      ∃ b' ∈ chartRing C (j x), D (algebraMap B N (g z)) = algebraMap B N b' := by
    induction z using TensorProduct.inductionOn with
    | tmul c u =>
      obtain ⟨c', hc'⟩ := hDC c
      have hDu : D (algebraMap B N (j u)) = 0 := by
        apply hDE
        change (j (u : E) : T) ∈ Set.range (algebraMap E T)
        rw [hinc]
        exact Set.mem_range_self _
      refine ⟨algebraMap C B c' * j u, mul_mem
        (WeilCurves.FunctionField.algebraMap_mem_chartRing (j x) c')
        (inc_regular (k := C) (L := B) u.property), ?_⟩
      rw [htmul, map_mul, D.leibniz, hDu, smul_zero, zero_add, smul_eq_mul,
        ← IsScalarTower.algebraMap_apply, hc', map_mul, ← IsScalarTower.algebraMap_apply, mul_comm]
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨b₁, hb₁, h₁⟩ := h₁
      obtain ⟨b₂, hb₂, h₂⟩ := h₂
      refine ⟨b₁ + b₂, add_mem hb₁ hb₂, ?_⟩
      rw [map_add, map_add, map_add, h₁, h₂, map_add]
  intro b hb
  obtain ⟨z, hz⟩ := lift_regular (k := C) (L := B) hE hxtr hb
  change g z = b at hz
  rw [← hz]
  exact hG z

/-- A coefficient derivation preserves the chart of an original parameter in
the compositum of the function field and the new constants (Corollary 9.4). -/
theorem derivation_preserves_chart {K E C T : Type}
    [Field K] [CharZero K] [Field E] [Algebra K E] [Field C] [CharZero C]
    [Field T] [Algebra C T] [Algebra E T]
    (hE : IsCurveFunctionField K E) (i : K →+* C)
    (hi : (algebraMap C T).comp i = (algebraMap E T).comp (algebraMap K E))
    (B : IntermediateField C T)
    (hb : B = IntermediateField.adjoin C (Set.range (algebraMap E T)))
    (N : IntermediateField B T)
    (t : B) (ht : Transcendental C t) (htE : (t : T) ∈ Set.range (algebraMap E T))
    (D : Derivation ℤ N N)
    (hDC : ∀ c, ∃ c', D (algebraMap C N c) = algebraMap C N c')
    (hDE : ∀ x : N, (x : T) ∈ Set.range (algebraMap E T) → D x = 0) :
    ∀ b ∈ chartRing C t, ∃ b' ∈ chartRing C t, D (algebraMap B N b) = algebraMap B N b' := by
  let : Algebra K C := i.toAlgebra
  obtain ⟨a, hTower, hFrac, hinc⟩ :=
    exists_tensor_fraction_of_compositum hE i hi B hb t ht htE
  let : Algebra (C ⊗[K] E) B := a
  let : IsScalarTower C (C ⊗[K] E) B := hTower
  let : IsFractionRing (C ⊗[K] E) B := hFrac
  exact derivation_preserves_chart_of_tensor hE B hinc N t ht htE D hDC hDE

end SectionConjecture.ConstantExtension
