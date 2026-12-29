import SectionConjecture.LogBound.PlaneAnchor.ReferenceGerm
import SectionConjecture.LogBound.PlaneAnchor.SectionFace

/-!
# Tangential comparison in the reference chart
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

open Filter Topology

variable {J : Hall} {V : Panel 2 J n}
    (T : ∀ x : D.Pt, MarkedStrip V (x, (0 : ℂ)) Prod.snd)

open Coefficients LegendreFamily LimitColumns

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {L' : Panel 2 (line K).H Ix} (A : Legendre.Frame L')
    (j k : Ix → ℚ) (a : ℚ) (hbasis : IsUnit (frame j k))
    (ha : a ≠ 0) (hfix : A.N *ᵥ j = 0) (hstep : A.N *ᵥ k = a • j)

open LimitFrame
open scoped KaehlerDifferential
open OAI.NumberTheory.Transcendence.IteratedPeriods (HasMatrixDerivAtZero)

variable {C : Continuation F} {d : n → ℤ} {B : ArithmeticSystem 2 S n}
    {M : ∀ s, PlaneFiber C (ι.lift s) d} (Y : SectionPanel C ι B M)

omit [Current] in
/-- The same rectangular comparison on the section, before extending
the projected panel to the whole face. -/
theorem SectionPanel.rectangular (R : Matrix n n S.A) (b : S.A) (s : S.Mark) {c : ℂ}
    (res : (F (ι.lift s)).Residues (R.map (S.eval s)) (S.eval s b) c) :
    (Y.Y.P s).val * (project R b).map (S.eval s) = (F (ι.lift s)).value := by
  rw [Y.period s, map_project]
  exact factor _ _ _ (kills _ _ res.ne (F (ι.lift s)).kill_complex
    (LimitComparison.intertwine _ _ _ _ _ _ _ res.plane res.legendre))

variable {g : D.Mark → GL n ℚ}
    {C' : Continuation (frames T A j k a hbasis ha hfix hstep g)}
    {M' : ∀ s, PlaneFiber C' (ι.lift s) d} (Y' : SectionPanel C' ι B M')

omit [Current] in
/-- For any plot on the section use the derivative in the one fixed
plane chart at its centre. Both other matrices in the comparison are
constant along the plot. -/
theorem SectionPanel.chart_plot (law : ProjectionLaw n) (germ : GermLaw D n)
    (near : Nearby T) (R : Matrix n n S.A) (b : S.A) {c : ℂ}
    (res : ∀ s, (frames T A j k a hbasis ha hfix hstep g (ι.lift s)).Residues
      (R.map (S.eval s)) (S.eval s b) c)
    (ω : Matrix n n Ω[S.A⁄ℚ]) (p : Plot S)
    (der : let y := fun z => D.loc (ι.lift (p.pt z))
      let U := fun z => (T (y 0)).U (y z, 0)
      HasMatrixDerivAtZero U (U 0 * ω.map p.hit)) :
    ∃ (q : Matrix n (n × Fin 2) ℂ) (U : ℂ → Matrix n n ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ),
      HasMatrixDerivAtZero U (U 0 * ω.map p.hit) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (Y'.Y.P (p.pt z)).val * (project R b).map (S.eval (p.pt z)) =
        q * (U z ⊗ₖ V) := by
  obtain ⟨G, hG⟩ := near.germ T A j k a hbasis ha hfix hstep C' germ (ι.lift (p.pt 0))
  let Q := LimitColumns.projection (C'.N.map φ)
    (fun i => (C'.j i : ℂ)) (fun i => (C'.k i : ℂ)) (C'.a : ℂ)
  let U := fun z => (T (D.loc (ι.lift (p.pt 0)))).U (D.loc (ι.lift (p.pt z)), 0)
  refine ⟨Q * (G.val.map φ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)), U, C'.V.invᵀ, der, ?_⟩
  have h : ContinuousAt (fun z => ι.lift (p.pt z)) 0 := ι.lift.continuous.continuousAt.comp p.cont
  filter_upwards [h.eventually hG] with z hz
  rw [Y'.rectangular R b _ (res _), C'.value law, hz, Matrix.mul_assoc, ← mul_kronecker_mul,
    Matrix.one_mul]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
