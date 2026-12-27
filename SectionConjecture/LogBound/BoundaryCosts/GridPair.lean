import SectionConjecture.LogBound.JointPlan.Centres.MovingReset
import SectionConjecture.LogBound.SeedEstimates.GridSamples

/-!
# Pair the transported moving family with its issued scalar

Trcal 62–63, 114–189 and 193–311. Work with the original geometric
disk on the band. Use the prescribed placement to enter the moving
alphabet. The paths, prices and vertical tests are for those same
moving wires, before any reset to the free level marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type}
  [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
  {k η J ε G : ℝ} {M : ℕ}

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

namespace Paired

open ShearCalibration AnnularComparison HodgeState Transport.PeriodCalibration
open JointPlan.Centres

variable {L : ℕ} {D err : ℝ} (v : Moving ι k J ε)

local notation "bill" => v.bill L D M
local notation "H" => wireBound ι v.N J

/-- Use the moving paths on the grid of the measured circle, at the
price and scale of their issued tests. The geometric input is the
ordinary disk obtained from stage descent for the pulled-back sample.
The scalar uses the actual comparison flags, at the same depth. -/
def of_grid (η' : ℝ) (scalar : Program k η' J ε)
    (power : v.ℓ.S true = k ^ e) (exponent : e ≤ w.βmax)
    (span : Lengths.span ((v.N : ℝ) * v.N) v.temp.width J (ε / 4) ≤ w.L)
    (W : GridW (retained a) v.temp)
    (φ : ℂ → ℝ → ∀ b (K : Region), v.R b K.len → Smooth (ι b))
    (arg : Spin → ℝ) {sector : Set ℝ} (angles : ∀ θ, arg θ ∈ sector)
    {X : Type} [AddCommGroup X] (eM : X ≃+ v.Y)
    (y : ℂ → a.c.fuel.A X)
    (geom : SpecAt v.temp.width k (v.ℓ.S true) w.C (ε / 16)
      (v.onBand W φ eM) y sector)
    (defect : ∀ θ, (songs W (v.marks φ arg) θ).Still v.temp.width
      (v.budget.η * Real.log k))
    (hJ : 0 ≤ J) (ready : Ready k v.m v.p)
    {C : ℝ} {d : ℕ}
    (tests : PricedRim v.r (bill) k η G v.A (J + v.temp.width) C d)
    (paid : (bill).Paid a.c.fuel η err)
    {r : ℝ} (rate : 0 ≤ r)
    (small : v.temp.width * (2 * H + v.temp.width) * (2 * √H * r) ≤ ((bill).e / 2) ^ 2)
    (banked : ∀ z, bank (band ι v.p z) W J ≤ (bill).e / 5 * √(Real.log k))
    (walk : ∀ z θ, Nonempty (Traversal W (v.marks φ arg) r η L D err z (v.r z)
      ((v.r z).wet_of_room (tests.price.room z)) θ))
    (rim : ∀ z, Adapter.volume (band ι v.p z) J v.temp.width k ≠ 0 →
      let b := band ι v.p z
      letI : DecidableEq b.n := b.I.dec
      letI : Fintype b.n := b.I.fin
      let w := v.r z
      Moving.firstJets ≤ w.C ∧ ∃ A : Matrix b.n b.n ℤ,
        A.det ≠ 0 ∧ (∀ i j, (A i j).natAbs ≤ d) ∧
        w.Vertical (w.wet_of_room (tests.price.room z)) A)
    (paths : ∀ z, CuspPath.Family scalar.P scalar.o scalar.d (band scalar.ι scalar.p z))
    (cusp : scalar.mesh = tateMesh paths)
    [∀ b, Fintype (scalar.ι b)] [∀ b, DecidableEq (scalar.ι b)]
    (ω : ℤ → ComplexState a.c.fuel.A scalar.temp Unit)
    (x : Spin → HodgeState.Flags scalar.ι scalar.R) (f : HodgeState.Flags scalar.ι scalar.R)
    {δ : ℝ} (hd : 0 ≤ δ)
    (mark : ∀ θ b r g, (f b r g).m = (x θ b r g).m)
    (close : ∀ θ b r g, dist ((f b r g).roll ω) ((x θ b r g).roll ω) ≤ δ)
    (room : √(Nat.card scalar.m.src.J : ℝ) * δ ≤ ε / 16 * √(Real.log k))
    (height : 0 ≤ scalar.ℓ.S true)
    (still : ∀ θ, (HodgeState.states ω (x θ)).Still scalar.temp.width
      (scalar.budget.η * Real.log k))
    (fixed : scalar.Calibration (retained a) I (fun θ => HodgeState.states ω (x θ))) :
    Paired a ι I w η J ε e G M :=
  assemble v η' scalar power exponent span (v.reads W φ) arg (fun z => run eM.toEquiv (y z))
    (MarkedFibre.spec_run eM (geom.weaken le_rfl le_rfl (Set.range_subset_iff.mpr angles))
      (fun z _ θ _ => v.onBand_place W φ eM z θ)) defect
    (Moving.Calibration.of_issued_paths v I W (v.marks φ arg) hJ ready tests paid rate small
      banked walk rim)
    paths cusp ω x f hd mark close room height still fixed

end Paired
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
