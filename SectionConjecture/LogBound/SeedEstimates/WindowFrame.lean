import SectionConjecture.LogBound.SeedEstimates.GradedChoice
import SectionConjecture.LogBound.SeedCategory.StepColumns

/-!
# A frame fixed before the choice of the compact window

Each occurrence of a leaf contributes a curve to the parameter type A.
The predicates on W specify the Taylor and uniform analytic hypotheses
on these curves. Only the curves and analytic bounds can depend on W.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open SeedCategory Pivot
open scoped LaurentSeries PowerSeries

variable {R S T I P A : Type} [CommRing R] [CommRing S] [CommRing T]
    [Fintype I] [DecidableEq I] [TopologicalSpace P]

/-- The matrix and its grading use the given indices. Only the analytic
bounds need a numbering. -/
structure BasisData (S I : Type) [CommRing S] [Fintype I] [DecidableEq I] where
  m : ℕ
  order : Fin m ≃ I
  deg : I → ℤ
  series : GL I S⟦X⟧

/-- One analytic realization of the given series. Agreement with the
specified punctured family makes no use of its value at zero. -/
def BasisData.Realizes (b : BasisData S I) (W : Set P) (ψ : P → S →+* ℂ)
    (G : P → ℂ → ModuleFlag ℂ I) : Prop :=
  ∃ (U : P → ℂ → Matrix I I ℂ) (r C : ℝ), 0 < r ∧ 0 < C ∧
    FrameFamilyBounds W (b.deg ∘ b.order)
      (fun p z => (U p z).submatrix b.order b.order) r C ∧
    (∀ p ∈ W, ∀ i j, taylorSeries 0 (fun z => U p z i j) =
      PowerSeries.map (ψ p) (b.series.val i j)) ∧
    (∀ p ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r → G p z = framed (U p z) b.deg)

/-- Simultaneous formal and analytic readings over a specified base change. -/
def Presented (φ : P → R →+* ℂ) (ok : A → Set P → Prop) (F : FlagFamily R I)
    (G : A → P → ℂ → ModuleFlag ℂ I) (ρ : R →+* S) : Prop :=
  ∃ b : BasisData S I,
    (∀ {K : Type} [Field K] (σ : S →+* K),
      F K (σ.comp ρ) = framed (spec σ b.series.val) b.deg) ∧
    ∀ (W : Set P), W.Nonempty → IsCompact W → ∀ (ψ : P → S →+* ℂ),
      (∀ p ∈ W, (ψ p).comp ρ = φ p) → (∀ x, ContinuousOn (fun p => ψ p x) W) →
      ∀ a, ok a W → b.Realizes W ψ (G a)

/-- One principal open of the original domain. -/
def OnOpen (φ : P → R →+* ℂ) (ok : A → Set P → Prop) (F : FlagFamily R I)
    (G : A → P → ℂ → ModuleFlag ℂ I) : Prop :=
  ∃ h : R, h ≠ 0 ∧ Presented φ ok F G (algebraMap R (Localization.Away h))

variable {φ : P → R →+* ℂ} {ok : A → Set P → Prop} {F : FlagFamily R I}
    {G : A → P → ℂ → ModuleFlag ℂ I} {ρ : R →+* S}

/-- Pull the same frame and all its evaluations to a further open. -/
theorem Presented.change (h : Presented φ ok F G ρ) (τ : S →+* T) :
    Presented φ ok F G (τ.comp ρ) := by
  obtain ⟨b, hf, ha⟩ := h
  let B : BasisData T I := ⟨b.m, b.order, b.deg,
    GeneralLinearGroup.map (PowerSeries.map τ) b.series⟩
  have e {K : Type} [Field K] (σ : T →+* K) (i j : I) :
      PowerSeries.map σ (B.series.val i j) =
        PowerSeries.map (σ.comp τ) (b.series.val i j) := by
    change PowerSeries.map σ (PowerSeries.map τ _) = _
    ext
    simp only [PowerSeries.coeff_map, RingHom.comp_apply]
  refine ⟨B, ?_, ?_⟩
  · intro K _ σ
    rw [← RingHom.comp_assoc, hf]
    have eq : spec σ B.series.val = spec (σ.comp τ) b.series.val :=
      Matrix.ext fun i j => congrArg (algebraMap K⟦X⟧ K⸨X⸩) (e σ i j)
    rw [eq]
  · intro W hw hW ψ hp hc a hok
    obtain ⟨U,r,C,hr,hC,hb,ht,hg⟩ := ha W hw hW (fun p => (ψ p).comp τ)
      (fun p hy => hp p hy) (fun x => hc (τ x)) a hok
    exact ⟨U,r,C,hr,hC,hb,fun p hy i j => (ht p hy i j).trans (e (ψ p) i j).symm,hg⟩

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
