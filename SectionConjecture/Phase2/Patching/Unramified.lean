import SectionConjecture.Phase2.Patching.Regular
import SectionConjecture.Standard.PuncturedLine.Etale

/-!
# The cover is étale away from the branch points

In the gluing step of §3 (`prop:patching`) of *The p-adic section conjecture* (6 October 2026), the
poles of `h` are the geometric branch points of the cover `E / X`. So the cover is finite étale over
the affine curve `h ≠ ∞`.
-/

namespace SectionConjecture.Phase2

open Standard

variable {K X E : Type} [Field K] [CharZero K] [Field X] [Algebra K X]
  [WeilCurves.FunctionField.IsFunctionField K X] [Field E] [Algebra X E] [FiniteDimensional X E]

/-- A Galois cover with trivial inertia where `h` is finite is finite étale there. -/
theorem finite_etale_of_inertia_trivial [IsGalois X E] {h : X} (hh : Transcendental K h)
    (hfix : ∀ V : ValuationSubring E, (∀ c : K, algebraMap X E (algebraMap K X c) ∈ V) →
      algebraMap X E h ∈ V → V ≠ ⊤ → ∀ σ : Gal(E / X), (∀ x : E, σ x ∈ V ↔ x ∈ V) →
        (∀ x : V, V.valuation (σ x.val - x.val) < 1) → σ = 1) :
    Module.Finite (regularRing K {h}) (integralClosure (regularRing K {h}) E) ∧
      Algebra.Etale (regularRing K {h}) (integralClosure (regularRing K {h}) E) := by
  have : Fact (Transcendental K h) := ⟨hh⟩
  have : IsDedekindDomain (regularRing K {h}) :=
    inferInstanceAs (IsDedekindDomain (WeilCurves.FunctionField.chartRing K h))
  have : IsFractionRing (regularRing K {h}) X :=
    inferInstanceAs (IsFractionRing (WeilCurves.FunctionField.chartRing K h) X)
  have : CharZero X := charZero_of_injective_algebraMap (algebraMap K X).injective
  refine ⟨IsIntegralClosure.finite _ X E _,
    PuncturedLine.etale_of_inertia_trivial _ X E (fun P hP ↦ ?_) fun V hV hne σ h1 h2 ↦ ?_⟩
  · have := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
    exact charZero_of_injective_algebraMap (algebraMap K (regularRing K {h} ⧸ P)).injective
  · exact hfix V (fun c ↦ hV (algebraMap K _ c)) (hV (regularRing.of rfl)) hne σ h1 h2

end SectionConjecture.Phase2
