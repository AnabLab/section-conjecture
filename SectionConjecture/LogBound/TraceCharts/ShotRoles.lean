import SectionConjecture.LogBound.TraceCharts.ShotFamily
import SectionConjecture.LogBound.PriceChange.RolePorts

/-!
# One issued reading on the role chart

Trmean 190–250 and trchoice 199–207. Keep the actual paid shots at the
raw occurrence when reading the same wires through the role chart.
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
open Arith LocalSplitting FullRows Specialize EndpointBase
variable (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)
open Receiver
open HodgeBounds.FourierGates (PrescribedBranch)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {E₁ : IntermediateField ℚ qbar} {ℓ : PrescribedBranch ℂ}

variable {R paths frames levels u h₀ L₁ π}
open SeedEstimates.ArchSlice (HRead Moving)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet
variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
    (σ₁ : qbar →+* ℂ)

open SectionConjecture.LogBound.PriceChange.RoleSlots

variable {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    (ord : Orders) (dep : Depths) (z₀ : ℝ) (θ : Arc Δ → Circle)
    (hs : κ ^ z₀ = ℓ.S true) (hc : dep.Sm.val = ℓ.S false)

section ArcRead

variable {arg : Axes.Inputs ((wireAxes (Δ := Δ)).right (Option Δ)) E₁ I₁}
    (paid : ∀ j, R.ShotPrice paths frames levels u (f j).i h₀ (f j).hi L₁ π arg
      (ord.arc ∘ arcWire) ℓ)

local notation "U₀" => dep.arc κ z₀ ∘ (arcWire (Δ := Δ))
local notation "V₀" => θ ∘ arcWire
local notation "raw₀" => beltRead v f paid σ₁ (U₀) hs hc (V₀)

/-- Use ord.wire_orders on the Fits goal of paid, before assembling this family. -/
def arcShotRoles : (raw₀).moving.ArcRoles ord dep z₀ θ :=
  fun j => (f j).roles (paid j) σ₁ (U₀) hs hc (V₀)

/-- The whole dependent pair at the original arc occurrence. -/
theorem arcShot_entry :
    (⟨raw₀, (raw₀).moving.arcChart ord dep z₀ θ
      (arcShotRoles v f σ₁ ord dep z₀ θ hs hc paid)⟩ :
        Σ p : HRead v, p.moving.Chart (Arc Δ)) =
      ⟨raw₀, beltChart v f σ₁ ord.arc (dep.arc κ z₀) θ arcWire
        (PriceChange.RoleSlots.moving.trans shared)
        (by rintro (_ | _) <;> rfl) paid hs hc⟩ := rfl

end ArcRead

section CommonRead

variable {arg : Axes.Inputs (wireAxes (Δ := Δ)) E₁ I₁}
    (paid : ∀ j, R.ShotPrice paths frames levels u (f j).i h₀ (f j).hi L₁ π arg
      (ord.common ∘ wire) ℓ)

local notation "U₀" => dep.common κ z₀ ∘ (wire (Δ := Δ))
local notation "V₀" => θ ∘ shared ∘ wire
local notation "raw₀" => beltRead v f paid σ₁ (U₀) hs hc (V₀)

/-- The common substitutions use the pullback along shared. -/
def commonShotRoles : (raw₀).moving.CommonRoles ord dep z₀ θ :=
  fun j => (f j).roles (paid j) σ₁ (U₀) hs hc (V₀)

/-- The whole dependent pair at the original common occurrence. -/
theorem commonShot_entry :
    (⟨raw₀, (raw₀).moving.commonChart ord dep z₀ θ
      (commonShotRoles v f σ₁ ord dep z₀ θ hs hc paid)⟩ :
        Σ p : HRead v, p.moving.Chart (Common Δ)) =
      ⟨raw₀, beltChart v f σ₁ ord.common (dep.common κ z₀) (θ ∘ shared) wire
        PriceChange.RoleSlots.moving
        (by rintro (_ | _) <;> rfl) paid hs hc⟩ := rfl

end CommonRead
end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
