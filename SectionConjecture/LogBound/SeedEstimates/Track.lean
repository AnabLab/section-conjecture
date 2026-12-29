import SectionConjecture.LogBound.SeedEstimates.Slice
import SectionConjecture.LogBound.SeedEstimates.Wire
import SectionConjecture.LogBound.CalibratedSides.Application
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketBounds

/-!
# The arithmetic gate on the upper and lower sides

Proof-SeedSquare §4. The same matrices must give the rectangular
test on the upper side and a track on the whole vertical disk.
For the latter, the argument of the gate may vary with the cloud
index and converge to the recorded phase only along the filter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Jet
open scoped Grid Alphabet Topology

variable [OriginalSpaceLaws] {k : ℝ} {a : ThermalData k}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {η : ℝ} {g : ∀ n, (counter k (melodies k η) n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {song : Spin → BlockStates ι R a.c.fuel.A}
    {J T δ ε : ℝ} {z : B × Fin N} {w : (band ι p z).Signal}

local notation "span" => Transport.TensorBand.span
local notation "freq" => Transport.TensorBand.tone k η

variable (a ℓ σ g z) in
/-- Uniform cost at the selected gate and agreement with the signal
on the entire arithmetic cloud, before passing to a limit angle. -/
structure SignalAt (w : (band ι p z).Signal) (cost : ℝ) : Prop where
  rates (n : ℕ) : ∀ᶠ i in a.c.pod.b.U,
    ℓ.Sturdy σ (a.c.pod.b.t i) (cost * uMac k n) (g n z i)
  qualified (n : ℕ) (θ : Spin) (i : ℕ) : (ℓ.port σ θ).Qualified (g n z i)
  eval (n : ℕ) (θ : Spin) (i : ℕ) : (ℓ.port σ θ).evalM (g n z i).val =
    w θ (span n) i (freq n i)

namespace SignalAt

variable {cost : ℝ} (h : SignalAt a ℓ σ g z w cost)
include h

local notation "runAt" => ℓ.play a.c.pod.b σ

omit [OriginalSpaceLaws] in
/-- Agreement holds for arbitrary through-cloud angles. -/
theorem matrix (n : ℕ) (θ : ℕ → Spin) (i : ℕ) :
    (runAt θ _ (g n z)).mat i = w (θ i) (span n) i (freq n i) := by
  have b := (h.rates n).mono fun i hi => (hi (θ i)).1
  exact (pilot_spec (m := a.c.pod.C.mood) (p := fun i => ℓ.port σ (θ i)) b
    (h.qualified n (θ i) i)).2.1.trans (h.eval n (θ i) i)

omit [OriginalSpaceLaws] in
/-- The determinant bound is needed on a filter-large set only. -/
theorem flat (n : ℕ) (θ : ℕ → Spin) : (runAt θ _ (g n z)).Flat := by
  apply Mov.flat_of_det
  filter_upwards [h.rates n] with i hi
  rw [h.matrix, ← h.eval]
  exact (hi (θ i)).2

/-- Move the external vertex by the same matrices as on the
analytic slice. The continuity input here is only for a leaf. -/
theorem track (n : ℕ)
    {F : ∀ X : Reg ℕ, Fleet Bool K X → Prop} {D : ℕ} {ρ e : ℝ}
    (hg : F _ (g n z))
    (rv : Reverb D e ρ (signal k n) ℓ σ a.c.pod F) :
    Transport.TensorBand.Track w a.c η n J (J+T) (vertex ℓ σ g I J T z n) := by
  have hfl := rv.wave.fluid (.leaf (g n z)) hg ((band ι p z).lampAt a.c η n J (J+T))
  refine ⟨hfl.continuous, ?_⟩
  intro θ x hx
  refine ⟨(runAt θ _ (g n z)).toAdmissibleGate (h.flat n θ), h.matrix n θ, ?_⟩
  rw [Mov.run_toHatch _ (h.flat n θ)]
  exact hfl.agrees hx

/-- The cost at the origin is paid in macro units on the same
register as the two calibrated loops. -/
theorem gate (n : ℕ) (θ : Spin) (hc : cost ≤ min ε δ)
    {q : AverageRule a.c.fuel η (p.M ι z) (p.M ι z)}
    (hq : ∀ᶠ i in a.c.pod.b.U, w θ (span n) i (freq n i) = (q n i).val) :
    CalibratedSides.Gate (register ℓ σ g I song J T z) n θ ε δ q := by
  refine ⟨rfl, h.flat n (fun _ => θ), ?_, ?_⟩
  · exact hq.mono fun i hi => heq_of_eq ((h.matrix n (fun _ => θ) i).trans hi)
  have earn := earnings_pilot a.c.pod.C (fun _ => ℓ.port σ θ)
    ((h.rates n).mono fun i hi => (hi θ).1)
  rw [Mov.run_toHatch _ (h.flat n (fun _ => θ))]
  exact (ShiftedLattice.Strip.dist_le earn).trans
    (mul_le_mul_of_nonneg_right hc (uMac_pos (one_lt_two.trans_le a.c.large) n).le)

end SignalAt
end
end SectionConjecture.LogBound.SeedEstimates
