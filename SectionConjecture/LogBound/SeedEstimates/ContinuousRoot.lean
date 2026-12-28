import SectionConjecture.LogBound.SeedEstimates.PlanWindow
import SectionConjecture.LogBound.JointPlan.Centres.RawBlocks

/-!
# A continuous basis for the active moving tape

Read the constant term of the formal frame on the principal open.
This only uses the regular evaluations and the actual period matrix.
In particular no continuity in the choice of punctured curves or
of the analytic realizations is necessary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push push_mul std)
open SeedCategory Pivot JointPlan.Centres.WireSide
open scoped LaurentSeries PowerSeries

variable {R I P A : Type} [CommRing R] [Fintype I] [DecidableEq I] [TopologicalSpace P]
    {φ : P → R →+* ℂ} {ok : A → Set P → Prop} {F : FlagFamily R I}
    {G : A → P → ℂ → ModuleFlag ℂ I}

theorem OnOpen.continuous_root (h : OnOpen φ ok F G) :
    ∃ x : R, x ≠ 0 ∧ ∃ d : I → ℤ, ∀ {T : Type} [TopologicalSpace T] (W : Set T),
      W.Nonempty → ∀ (ρ : T → R →+* ℂ), (∀ a, ContinuousOn (fun p => ρ p a) W) →
      (∀ p ∈ W, ρ p x ≠ 0) → ∀ (U : T → GL I ℂ), ContinuousOn (fun p => (U p).val) W →
      ∃ M : T → BlockFrame I, (∀ p, (M p).degree = d) ∧
        ContinuousOn (fun p => (M p).mat) W ∧
        ∀ p ∈ W, (M p).tape = push (U p).val (F ℂ (ρ p)).sp := by
  obtain ⟨x, hx, b, hf, _⟩ := h
  refine ⟨x, hx, b.deg, fun {T} _ W hw ρ hρ hx U hU => ?_⟩
  obtain ⟨ψ, hψ, cont⟩ := lift_window ρ x hw hρ hx
  let B (p : T) := GeneralLinearGroup.map (PowerSeries.map (ψ p)) b.series
  let A₀ (p : T) := GeneralLinearGroup.map (PowerSeries.constantCoeff : ℂ⟦X⟧ →+* ℂ) (B p)
  let M (p : T) : BlockFrame I :=
    ⟨b.deg, (U p).val * (A₀ p).val, (U p).isUnit.mul (A₀ p).isUnit⟩
  refine ⟨M, fun _ => rfl, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hU.domRestrict.matrix_mul ?_
    apply continuous_matrix
    intro i j
    change Continuous (fun p : W =>
      PowerSeries.constantCoeff (PowerSeries.map (ψ p.val) (b.series.val i j)))
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map] using
      (cont (PowerSeries.constantCoeff (b.series.val i j))).domRestrict
  · intro p hp
    have eq : (F ℂ (ρ p)).sp = framed (A₀ p).val b.deg := by
      rw [← hψ p hp, hf]
      exact ModuleFlag.sp_framed (B p) b.deg
    rw [eq]
    exact push_mul (U p).val (A₀ p).val (std b.deg)

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
