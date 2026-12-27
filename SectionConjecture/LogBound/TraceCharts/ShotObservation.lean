import SectionConjecture.LogBound.PriceChange.BeltObservation
import SectionConjecture.LogBound.TraceCharts.ShotFamily

/-!
# An issued bank at different observations

Trmean 190–253 and trchoice 348–425. The chart of an issued shot
uses the current archimedean embedding and angles. The arithmetic bank
is fixed before either choice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J] {b₀ : ℕ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

variable {h₀ : 1 ≤ b₀}
  {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {η : X₁ → Option I₁} {π : C.P.Cover B.ring →+* A₁}
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  {u₁ : Axes.Inputs d₁ E₁ I₁}

open SeedEstimates.ArchSlice
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {R paths frames levels} {ℓ : PrescribedBranch ℂ}
variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
    (σ₁ : qbar →+* ℂ)
    {Y₁ : Type}
    (sheet : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
      R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
    {p₁ : A₁ →+* qbar} {lift : Receiver.Lift k₁ p₁ η}
    (e₁ : Y₁ → ℕ+) (W : Y₁ → ℝ) (θ : Y₁ → Circle)
    (ψ : J₁ ↪ Y₁) (ax : Bool ↪ Y₁)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (hs₁ : W (ψ d₁.sigma) = ℓ.S true) (hc₁ : W (ψ d₁.cusp) = ℓ.S false)

variable (tickets : ∀ j : B₀ × Fin v.N, R.ShotPrice paths frames levels sheet
  (f j).i h₀ (f j).hi lift π u₁ (e₁ ∘ ψ) ℓ)

open CostedLists OperandSheets PriceChange LeafTemplates Groups
open ShearCalibration AnnularComparison
local instance observedBeltSky : InterpolationSystem := recovery.sky

variable {L₂ : Type} [Field L₂] [NumberField L₂] (φ : L₂ →+* qbar)
    (σ₂ : qbar →+* ℂ) (θ₂ : Y₁ → Circle)
    {m : Menu} (hm : v.prep.meal.menu = m) (η₀ : ℝ) (n₀ i : ℕ)

set_option maxHeartbeats 400000 in
/-- At every marked position the two readings use the very same formal
wires and budget. The ticket and the lift are fixed across the draw. -/
theorem shot_same_units :
    HRead.SameUnits hm η₀ n₀ i φ e₁
      ⟨beltRead v f tickets σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ),
        beltChart v f σ₁ e₁ W θ ψ ax hψ tickets hs₁ hc₁⟩
      ⟨beltRead v f tickets σ₂ (W ∘ ψ) hs₁ hc₁ (θ₂ ∘ ψ),
        beltChart v f σ₂ e₁ W θ₂ ψ ax hψ tickets hs₁ hc₁⟩ :=
  ⟨rfl, rfl, rfl, fun _ => Iff.rfl, rfl, fun _ => rfl⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
