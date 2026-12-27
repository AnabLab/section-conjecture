import SectionConjecture.LogBound.ScalarSteps.MarkedStep
import SectionConjecture.LogBound.ScalarSteps.ChartMotor

/-!
# The marked transport between finite representatives

Row S8 of the log bound work list (#2098). Run `marked_model_leg` in
the chart motor, on the read states of two balanced points of the
dome, and pay the transport error between arbitrary finite
representatives by `jet_charge`. The tails of the read states are
paid by strip approximations (`tail_strip`), and the loops are the
dome loops read in the motor (`loop`).

The step `k` is fixed. The two balanced points are the specified
initial and final states at that step. The theorem does not select `k`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit ShiftedLattice CAT Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths
open TorusActions TorusCovariance
open PeriodBounds HodgeBounds.FourierGates SurfaceEnergy.JetCost

variable {ι : Type} [InterpolationSystem] {F : Pod ι} [Disk.AtHeat F.W]
  {S : PeriodBounds.Mask (Safe F.C.mood)} [S.Full] {A : Safe F.C.mood}
  {s : Shape} {N : ℕ} [NeZero N] {c : s.Code} {i : s.Q} {η H t T B ζ τ : ℝ} {C K : ℕ}
  {D : ι → ℕ} [∀ j, NeZero (D j)]
  {x : Bool → ι → s.Q → ℂ} {u : Bool → s.Q → ℂ}

attribute [local instance] equipment

/-- **Marked transport between finite representatives.** The two
balanced points `y a` of the dome are read in the chart motor. Their
tails at `t` and `T` are paid by strip approximations, and the loops
are dome loops. Then one door `d` on the jet register has the
prescribed evaluations, and moves an arbitrary finite representative
`a₀` to within the stated distance of an arbitrary `b₀`. The two end
terms compare the representatives with the turned balanced points
with an exact cold mode. -/
theorem marked_transport (U : GHZ.System F.W) (p : Action s N A.post)
    (r : ∀ b j, Endpoint N (point (x b j)))
    (v : AbsoluteValue ℂ ℝ) (hv : ∀ z, v z = ‖z‖)
    (supply : DiskEstimates s C K τ H) (order : H ^ K ≤ (N : ℝ))
    (code : s.CodeBounds c (H ^ C)) (ends : ∀ a, s.AdmissibleEndpoint c H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (x a) F.W.thermalScale.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in F.W.thermalScale.U, EqOutside i (x a j) (x b j))
    (hH : 100 ≤ H) (tune : Tuned F.W.thermalScale D η H)
    (y : Bool → Dome F.C S A) (q : ErrorBudget η t T (B * 2) ζ τ τ)
    (z₁ z₂ : Bool → AuxiliaryCompletion F.C S A)
    (strip₁ : ∀ a, Strip (z₁ a) (AuxiliaryCompletion.o F.C S A) t)
    (strip₂ : ∀ a, Strip (z₂ a) (AuxiliaryCompletion.o F.C S A) T)
    (short : ∀ a, dist (y a).val (z₁ a) ≤ η / 2)
    (deep : ∀ a, dist (y a).val (z₂ a) ≤ ζ / 2)
    (loops : ∀ a b (l : s.Label c i N), HasHorizontalDisk τ H K (u a) (u b) l →
      ∃ f : C(Circle, Dome F.C S A), dist (wCenter f) (y b) ≤ τ / 2 ∧
        (∀ z, dist (f z) (y a) ≤ B) ∧ ∀ z ∈ l.good,
          dist (f z).val.cell
            (run (R := ThermalReg F.W.thermalScale)
              (MatrixIso.perm fun j => p j (l.jump z)) (y a).val.cell) ≤ τ / 2)
    (a₀ b₀ : Cell F.W (JetRegister A.post D)) :
    ∃ d : JetRegister A.post D ⇝ JetRegister A.post D,
      (∀ᶠ j in F.W.thermalScale.U, EqOutside i (x false j) (x true j) ∧
        ∀ R : Route N i (point (x false j)) (point (x true j)),
          evalGL j d = Route.port (p j) v c (D j) R (r false j) (r true j)) ∧
      dist (run d a₀) b₀ ≤
        dist (Stable.pure a₀) (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x false) (r false))
            (y false).val.cell) +
        3 * 10 ^ 6 * η +
        dist (basePt (mode F.W.thermalScale D) ⊠
          run (R := ThermalReg F.W.thermalScale) (turn p (x true) (r true))
            (y true).val.cell) (Stable.pure b₀) := by
  obtain ⟨d, mat, fee⟩ := marked_model_leg (E := motor U) p r v hv supply order code ends off
    drift fixed hH tune (fun a => read U (y a)) q
    (fun a => (tail_strip U (y a) (strip₁ a)).trans (short a))
    (fun a => (tail_strip U (y a) (strip₂ a)).trans (deep a))
    (fun a b l hl => by
      obtain ⟨f, hc, hr, hb⟩ := loops a b l hl
      exact loop U (y a) (y b) f _ l.good hc hr hb)
  exact ⟨d, mat, jet_charge U _ _ (y false) (y true) _ d a₀ b₀ fee⟩

end
end SectionConjecture.LogBound.ScalarSteps
