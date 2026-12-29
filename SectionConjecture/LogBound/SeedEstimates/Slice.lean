import SectionConjecture.LogBound.SeedEstimates.Slots
import SectionConjecture.LogBound.ThermalSamples.Scale
import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.RadialEstimate

/-!
# A Haar lower estimate on the moving register

Proof-SeedSquare §4. Index the vertical disk by the same block and
region that the plan assigns to the wire. The trace estimate on this
disk uses the observed external vertex throughout. The second angle
can be integrated with Haar measure itself.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit Filter VolumeComparison MeasureTheory
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport
open scoped Grid Alphabet NNReal ENNReal

variable {k : ℝ}

/-- Regard a price sample as thermal data without resampling any day. -/
def thermal {u : Ultrafilter ℕ} {τ : ℕ → ℕ} {v : ∀ i, ThermalPrice.Thermal (VolumeComparison.tick (τ i))}
    (a : ThermalSamples.Sample k u τ v) [a.c.fuel.Policy] : ThermalData k where
  c := a.c
  policy := inferInstance
  flagTemplateLaws := a.laws
  matchedTemperature := a.matched
  east := a.east

variable [OriginalSpaceLaws] {a : ThermalData k}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {η : ℝ} {g : ∀ n, (counter k (melodies k η) n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {song : Spin → BlockStates ι R a.c.fuel.A}
    {J T δ : ℝ}

variable (ι p) in
/-- The band on precisely this register, including its sector layout. -/
abbrev band (z : B × Fin N) : Transport.TensorBand :=
  { I := { α := ι z.1, dec := Classical.typeDecidableEq _, fin := Fintype.ofFinite _ }
    R := (p.bin z).r }

variable (ℓ σ g I J T) in
/-- The uncompleted external vertex, before measuring its diagonal. -/
abbrev vertex (z : B × Fin N) (n : ℕ) (θ : Spin) :
    Hall a.c.fuel.C ((band ι p z).axis a.c η n) :=
  TorchScene.moved a.c.fuel n (band ι p z).cut J (J + T) (act ℓ σ g I θ n z)

/-- The slice hypothesis is needed only on bands of positive
amplitude. Its signal is the one followed for all cloud angles. -/
theorem lower_of_sight (hJ : 0 ≤ J) (hT : 0 ≤ T) (hη : 0 < η) (hδ : 0 ≤ δ)
    (z : B × Fin N) (b : Study.Cast I)
    (sight : Adapter.volume (band ι p z) J T k ≠ 0 →
      ∃ w : (band ι p z).Signal,
        Transport.TensorBand.Track w a.c η b.n J (J+T) (vertex ℓ σ g I J T z b.n) ∧
        Adapter.Sight (band ι p z) (k := k) η J T w δ) :
    Lower (register ℓ σ g I song J T z) b 1 δ := by
  let s := register ℓ σ g I song J T z
  let L := band ι p z
  have amp : s.amp b.n = Adapter.volume L J T k := Adapter.amp_eq L a b.n hJ hT
  refine ⟨circleMeasure, inferInstance, by simp, ?_⟩
  intro x
  have nn : 0 ≤ ∫ w, s.diag b.n (pair x w) ^ 2 ∂circleMeasure :=
    integral_nonneg fun _ => sq_nonneg _
  rw [amp]
  by_cases hz : Adapter.volume L J T k = 0
  · rw [hz]
    simpa using add_nonneg nn hδ
  obtain ⟨w, track, slices⟩ := sight hz
  obtain ⟨B, D, P, ⟨frame⟩, bound⟩ := slices x
  have estimate := frame.trace track a.flagTemplateLaws.out hη hJ (le_add_of_nonneg_right hT)
  rw [Adapter.amp_eq L a b.n hJ hT] at estimate
  exact bound _ nn estimate

end
end SectionConjecture.LogBound.SeedEstimates
