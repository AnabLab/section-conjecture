import SectionConjecture.LogBound.PlaneAnchor.FaceLocation
import SectionConjecture.LogBound.PlaneAnchor.LocalPencil

/-!
# A common open for a local inverse and the actual pencil

For trperiod Lemma `lem:gen`, C2.12–15. Choose the neighbourhood before
choosing the two exterior products, so that the base coefficients are
continuous there and the plane equation localizes throughout it.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Fintype ι]
    {S : AffineChart E} {F : MvPolynomial (Option τ) S.A}

local notation "par" => ((ι → ℂ) × (τ → ℂ) × ℂ)

/-- Use at any free coefficient, including zero. Both hypotheses for
the marked product persist on arbitrary smaller neighbourhoods. -/
theorem working_base (hF : IsUnit (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) F))
    (p : ι → ℂ) (g : τ → ℂ) (e : (ι → ℂ) → S.H.Pt) (he : HolAt e p) :
    ∃ U ∈ 𝓝 (p, g, (0 : ℂ)), ∀ V : Set par, V ⊆ U →
      Continuous (fun y : V => e y.val.1) ∧
      ∀ y : V, eval₂ (e y.val.1).toRingHom (splice y.val.2.1 y.val.2.2) F ≠ 0 := by
  let val (y : S.H.Pt × (τ → ℂ) × ℂ) := eval₂Hom y.1.toRingHom (splice y.2.1 y.2.2) F
  have cv : Continuous val := by
    refine FaceLocation.continuous_eval continuous_fst (fun i => ?_) F
    cases i with
    | none => exact continuous_snd.snd
    | some i => exact (continuous_apply i).comp continuous_snd.fst
  have nz : val (e p, g, 0) ≠ 0 := by
    change eval₂Hom _ (splice g 0) F ≠ 0
    rw [FaceLocation.eval_zero]
    exact (hF.map _).ne_zero
  have move : ContinuousAt (fun y : par => (e y.1, y.2)) (p, g, 0) :=
    (he.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  have good := (cv.continuousAt.comp move).eventually_ne nz
  have base : ∀ᶠ y : par in 𝓝 (p, g, 0), HolAt e y.1 :=
    continuous_fst.continuousAt.eventually he.eventually
  refine ⟨_, good.and base, fun V sub => ⟨?_, fun y => (sub y.property).1⟩⟩
  exact continuous_iff_continuousAt.mpr fun y =>
    (sub y.property).2.continuousAt.comp (f := fun z : V => z.val.1)
      continuous_subtype_val.fst.continuousAt

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
