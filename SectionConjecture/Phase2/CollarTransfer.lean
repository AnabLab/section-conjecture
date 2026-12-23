import Mathlib.RingTheory.Localization.Integral
import SectionConjecture.Phase2.CoverTransfer
import SectionConjecture.Phase2.HorizontalInertia

/-!
# Collar roots and point transfer

The field-theoretic steps between the geometric constructions of §§3 and 5
of *The p-adic section conjecture* and their use in §6.
-/

namespace SectionConjecture.Phase2

/-- An evaluation of an affine chart over the generic point of its base extends
to an embedding of function fields. Algebraicity over the base function field
makes the evaluation injective on the chart. This is the field-embedding step
of `lem:point-transfer` in the p-adic section conjecture preprint. -/
theorem exists_algHom_of_affine_evaluation {R₀ R K E H : Type*}
    [CommRing R₀] [IsDomain R₀] [CommRing R] [IsDomain R]
    [Field K] [Field E] [Field H]
    [Algebra R₀ K] [IsFractionRing R₀ K] [Algebra R E] [IsFractionRing R E]
    [Algebra R₀ R] [Algebra R₀ E] [Algebra K E] [Algebra K H]
    [IsScalarTower R₀ R E] [IsScalarTower R₀ K E] [Algebra.IsAlgebraic K E]
    (f : R →+* H)
    (hf : ∀ a : R₀, f (algebraMap R₀ R a) = algebraMap K H (algebraMap R₀ K a)) :
    Function.Injective f ∧ ∃ i : E →ₐ[K] H, ∀ r : R, i (algebraMap R E r) = f r := by
  have : Algebra.IsAlgebraic R₀ E := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K E)
  have : Algebra.IsAlgebraic R₀ R := Algebra.IsAlgebraic.of_injective
    (IsScalarTower.toAlgHom R₀ R E) (IsFractionRing.injective R E)
  let : Algebra R₀ H := ((algebraMap K H).comp (algebraMap R₀ K)).toAlgebra
  let : Algebra R H := f.toAlgebra
  have : IsScalarTower R₀ R H := IsScalarTower.of_algebraMap_eq fun a ↦ (hf a).symm
  have hbase : Function.Injective (algebraMap R₀ H) :=
    (algebraMap K H).injective.comp (IsFractionRing.injective R₀ K)
  have hi : Function.Injective f := Algebra.IsAlgebraic.injective_tower_top R hbase
  let i : E →+* H := IsFractionRing.lift hi
  have he (r : R) : i (algebraMap R E r) = f r := IsFractionRing.lift_algebraMap hi r
  have hc : i.comp (algebraMap K E) = algebraMap K H := by
    refine IsFractionRing.ringHom_ext (A := R₀) fun a ↦ ?_
    change i (algebraMap K E (algebraMap R₀ K a)) = algebraMap K H (algebraMap R₀ K a)
    rw [← IsScalarTower.algebraMap_apply R₀ K E, IsScalarTower.algebraMap_apply R₀ R E, he]
    exact hf a
  exact ⟨hi, ⟨i, DFunLike.congr_fun hc⟩, he⟩

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

open UniformSpace

section CompletionClosure

variable {B M Γ₀ : Type*} [Field B] [Field M] [Algebra B M]
  [LinearOrderedCommGroupWithZero Γ₀] [Valued M Γ₀]

/-- The closure of an intermediate field in the valued completion of the ambient
field. Its base algebra is induced by the two inclusions into the completion. -/
noncomputable def completionClosure (D : IntermediateField B M) :
    letI : Algebra B (Completion M) :=
      ((algebraMap M (Completion M)).comp (algebraMap B M)).toAlgebra
    IntermediateField B (Completion M) := by
  letI : Algebra B (Completion M) :=
    ((algebraMap M (Completion M)).comp (algebraMap B M)).toAlgebra
  let S := D.toSubfield.map (algebraMap M (Completion M))
  exact { S.topologicalClosure with
    algebraMap_mem' := fun a =>
      S.le_topologicalClosure ⟨algebraMap B M a, D.algebraMap_mem a, rfl⟩ }

/-- Membership in the completed intermediate field is membership in the closure
of the image under the completion map. -/
theorem mem_completionClosure_iff (D : IntermediateField B M) (x : Completion M) :
    x ∈ completionClosure D ↔ x ∈ closure ((↑) '' (D : Set M)) :=
  Iff.rfl

end CompletionClosure

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The field embedding obtained in the point-transfer step of *The p-adic section
conjecture* (`lem:point-transfer`) gives `HasCoverTransfer` when its target is
the completed auxiliary field of bounded horizontal inertia. -/
theorem HasCoverTransfer.of_embedding (W : ValuationSubring (Ω F))
    (E D : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D] (n : ℕ)
    (hD : ∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x) :
    letI := Valued.mk' W.valuation
    letI : Algebra K₀ (Completion (Ω F)) :=
      ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
    (E →ₐ[K₀] completionClosure D) → HasCoverTransfer W E n := by
  let := Valued.mk' W.valuation
  let : Algebra K₀ (Completion (Ω F)) :=
    ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  intro i
  exact ⟨D, inferInstance, hD, (completionClosure D).val.comp i, fun x =>
    (mem_completionClosure_iff D _).mp (i x).property⟩

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

open UniformSpace

/-- The output at the exterior point of the analytic map in §3,
`lem:point-transfer` of *The p-adic section conjecture*. Evaluate on an
affine chart of the input cover above a chart of the base. Its restriction
to the base is the given generic point. -/
def HasAffineEvaluation (K E H : Type) [Field K] [Field E] [Field H]
    [Algebra K E] [Algebra K H] : Prop :=
  ∃ (R₀ R : Type) (_ : CommRing R₀) (_ : IsDomain R₀) (_ : CommRing R) (_ : IsDomain R)
    (_ : Algebra R₀ K) (_ : IsFractionRing R₀ K) (_ : Algebra R E) (_ : IsFractionRing R E)
    (_ : Algebra R₀ R) (_ : Algebra R₀ E) (_ : IsScalarTower R₀ R E) (_ : IsScalarTower R₀ K E)
    (f : R →+* H), ∀ a : R₀, f (algebraMap R₀ R a) = algebraMap K H (algebraMap R₀ K a)

/-- The generic support argument of `lem:point-transfer`. -/
theorem HasAffineEvaluation.exists_embedding {K E H : Type} [Field K] [Field E] [Field H]
    [Algebra K E] [Algebra K H] [Algebra.IsAlgebraic K E] (h : HasAffineEvaluation K E H) :
    Nonempty (E →ₐ[K] H) := by
  obtain ⟨R₀, R, _, _, _, _, _, _, _, _, _, _, _, _, f, hf⟩ := h
  obtain ⟨i, -⟩ := (exists_algHom_of_affine_evaluation (E := E) f hf).2
  exact ⟨i⟩

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The uniform approximation form of an analytic collar root, §5,
`prop:arbitrary-roots` and §6, `sec:realization`. Use a smaller closed
annulus `|p|^b ≤ |t| ≤ |p|^a` inside the open annulus. The approximants
are regular over the punctured line. The error bounds are uniform on the
*entire* preimage, measured at rank-one valuations extending the chosen
absolute value on the algebraic constants. -/
def HasCollarRoot (p : ℕ) (W : ValuationSubring (Ω F))
    (D : IntermediateField K₀ (Ω F)) (t : K₀) (m N : ℕ) : Prop :=
  ∃ a b : ℕ, N ≤ a ∧ a < b ∧ ∃ q : ℕ → Ω F, (∀ n, q n ∈ D) ∧
    (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      V.valuation (t : Ω F) = 1 → ∀ n, q n ∈ V) ∧
    ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
      V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
      ∀ n, V.valuation (q n ^ m - (t : Ω F)) ≤ V.valuation (p : Ω F) ^ n ∧
        V.valuation (q (n + 1) - q n) ≤ V.valuation (p : Ω F) ^ n

/-- The same functions give the collar root after passage to a dominating
cover, as in §6 (`sec:realization`). -/
theorem HasCollarRoot.mono {p m N : ℕ} {W : ValuationSubring (Ω F)}
    {B D : IntermediateField K₀ (Ω F)} {t : K₀}
    (h : HasCollarRoot p W B t m N) (hBD : B ≤ D) : HasCollarRoot p W D t m N := by
  obtain ⟨a, b, ha, hb, q, hq, hr, he⟩ := h
  exact ⟨a, b, ha, hb, q, fun n ↦ hBD (hq n), hr, he⟩

/-- The geometric output of §3 (`prop:patching`, `lem:point-transfer`).
The upper cover is unramified over the auxiliary one. The exterior point
gives an evaluation in the completion of its function field. -/
def HasPatchedEvaluation (W : ValuationSubring (Ω F))
    (E D : IntermediateField K₀ (Ω F)) : Prop :=
  letI := Valued.mk' W.valuation
  letI : Algebra K₀ (Completion (Ω F)) :=
    ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  ∃ U : IntermediateField K₀ (Ω F), FiniteDimensional K₀ U ∧ D ≤ U ∧
    (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ x ∈ U, ∃ y ∈ D, V.valuation x = V.valuation y) ∧
    HasAffineEvaluation K₀ E (completionClosure U)

/-- Pass the inertia bound to the patched cover and extend evaluation
on its exterior region to the input function field (§6, `sec:realization`). -/
theorem HasPatchedEvaluation.transfer [CharZero k] (hF : IsCurveFunctionField k F)
    {W : ValuationSubring (Ω F)} {E D : IntermediateField K₀ (Ω F)}
    [FiniteDimensional K₀ E] {n : ℕ} (h : HasPatchedEvaluation W E D)
    (hD : ∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x) : HasCoverTransfer W E n := by
  let := Valued.mk' W.valuation
  let : Algebra K₀ (Completion (Ω F)) :=
    ((algebraMap (Ω F) (Completion (Ω F))).comp (algebraMap K₀ (Ω F))).toAlgebra
  obtain ⟨U, _, hDU, hunr, hpt⟩ := h
  obtain ⟨i⟩ := hpt.exists_embedding
  exact HasCoverTransfer.of_embedding W E U n (inertia_pow_fixes_of_unramified hF hDU hD hunr) i

end SectionConjecture.Phase2
