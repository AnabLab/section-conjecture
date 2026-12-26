import SectionConjecture.LogBound.SeedEstimates.Comparison
import SectionConjecture.LogBound.SeedEstimates.Surface
import SectionConjecture.LogBound.SeedEstimates.Track

/-!
# Calibration on the issued preparation

Proof-SeedSquare §4 and addendum Proposition 15. At each wire one
signal is fixed before either the vertical slices or the two loop
calculations. The proof applies to a moving disk or a scalar seed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open scoped Grid Alphabet

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

variable [OriginalSpaceLaws] [Arena.Facts] {k : ℝ} {a : ThermalData k}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {η : ℝ} {g : ∀ n, (counter k (melodies k η) n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {song : Spin → BlockStates ι R a.c.fuel.A}
    {J T A ε e δ D H t : ℝ} {L : ℕ} {temp : Therm}
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {m : SampleProduct ι R Y} {q : Probe Y}

local notation "study" => register ℓ σ g I song J T
local notation "span" => Transport.TensorBand.span
local notation "freq" => Transport.TensorBand.tone k η

/-- The same allowed palette and choice of gates give the phase
estimate of the whole seed and the per-wire comparisons used in
both `Budget.moving` and `Budget.scalar`. -/
theorem Budget.calibrate (v : Budget ι N T J A ε)
    (hJ : 0 ≤ J) (hT : T = temp.width) (hη : 0 < η) (ready : Ready k m p)
    (hr : J ≤ H) (hw : ∀ z, width (p.M ι z) ≤ H * Real.log k)
    (ha : 0 ≤ A) (hm : max (J ^ 2) ((J + T) ^ 2) * H ≤ A ^ 2)
    (he : 0 < e) (hu : e ≤ 1) (tiny : 264 * (A+1) * e ≤ v.τ ^ 2)
    (balance : Balance a.c.fuel temp L D H (e/5) δ η)
    (modulus : GateModulus a.c ℓ σ g)
    (matched : ∀ z, ∃ (w : (band ι p z).Signal) (cost : ℝ),
      cost ≤ min e δ ∧ SignalAt a ℓ σ g z w cost ∧
      (∀ θ, ∃ u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z),
        Nonempty (CalibratedSides.Pair (study z) θ temp L D e δ u) ∧
        ∀ n, ∀ᶠ i in a.c.pod.b.U, w θ (span n) i (freq n i) = (u n i).val) ∧
      (Adapter.volume (band ι p z) J T k ≠ 0 →
        Adapter.Sight (band ι p z) (k := k) η J T w (2 * (4 * (A+1) * e)))) :
    ScaledContinuity a.c ℓ σ g (v.invoice.order k m p) q J t ∧
      ∀ z, Tests (study z) I.season.L A v.τ := by
  obtain ⟨F, hf, h⟩ := modulus
  have ht : 0 ≤ T := hT.symm ▸ temp.width_nonneg
  obtain ⟨sc, motion⟩ := v.regularity (I := I) (song := song) (q := q) (t := t)
    hJ ht ready hf h
  refine ⟨sc, fun z => ?_⟩
  obtain ⟨w, cost, hc, signal, pair, sight⟩ := matched z
  refine register_tests z hJ hT hη hr (hw z) ha hm he hu tiny balance ?_ (motion z) ?_
  · intro θ
    obtain ⟨u, loop, atθ⟩ := pair θ
    exact ⟨u, loop, .of_forall fun b => signal.gate b.n θ hc (atθ b.n)⟩
  · intro hv
    obtain ⟨_, _, rv⟩ := h 0 1 one_pos
    exact ⟨w, fun n => signal.track n (hf n z) (rv n), sight hv⟩

end
end SectionConjecture.LogBound.SeedEstimates
