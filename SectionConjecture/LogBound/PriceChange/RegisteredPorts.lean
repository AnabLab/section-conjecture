import SectionConjecture.LogBound.SeedEstimates.GridSamples
import SectionConjecture.LogBound.PriceChange.ChartEval

/-!
# The paid calibration in the installed seed

Trcal 114–189 and trmark 95–111. At a fixed retained address the
geometric estimate uses the original pattern and its restored sample.
Pair the calibrated page with the scalar data, preserving the selected
labels, probe and centre of the disk.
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
open HodgeState Transport.PeriodCalibration
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, DecidableEq (ι z)] [∀ z, Fintype (ι z)]
  {k η J ε G : ℝ} {M : ℕ}

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

namespace Paired

open LeafGates PriceChange LeafPlacement LeafTemplates PriceBounds BoundaryCosts.Physical
open FullRows ProductDisks
attribute [local instance] mask_full Sampling.full WindowErrors.Arch.nonzero

variable
    (moving : Moving ι k J ε) (η' : ℝ) (scalar : Program k η' J ε)
    (power : moving.ℓ.S true = k ^ e) (exponent : e ≤ w.βmax)
    (span : Lengths.span ((moving.N : ℝ) * moving.N) moving.temp.width J (ε / 4) ≤ w.L)
    (W : GridW (retained a) moving.temp)
    (notes : ℂ → ℝ → ∀ b (K : Region), moving.R b K.len → Smooth (ι b))
    (arg : Spin → ℝ)
    (installed : ℂ → ℝ → a.c.fuel.A moving.Y)
    (samePage : ∀ z u, moving.m.sample moving.temp.width (moving.reads W notes z u) =
      installed z u)
    (y : ℂ → a.c.fuel.A moving.Y)
    {sector : Set ℝ} (angles : ∀ θ, arg θ ∈ sector)
    (spec : SpecAt moving.temp.width k (moving.ℓ.S true) w.C (ε / 16) installed y sector)
    (defect : ∀ θ, (songs W (moving.marks notes arg) θ).Still moving.temp.width
      (moving.budget.η * Real.log k))
    (cal : moving.Calibration (retained a) I (songs W (moving.marks notes arg)) η G M)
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
    (fixed : scalar.Calibration (retained a) I (fun θ => HodgeState.states ω (x θ)))

/-- Install the same calibrated gates supplied by the marked walk.
The sector may cover more than the phases of this one page. -/
def of_calibration : Paired a ι I w η J ε e G M := by
  have hl : Set.range arg ⊆ sector := by
    rintro _ ⟨θ, rfl⟩
    exact angles θ
  have geom := spec.weaken le_rfl le_rfl hl
  rw [← show (fun z u => moving.m.sample moving.temp.width
    (moving.reads W notes z u)) = installed from funext fun z => funext (samePage z)] at geom
  exact assemble moving η' scalar power exponent span (moving.reads W notes) arg y geom
    defect cal paths cusp ω x f hd mark close room height still fixed


local notation "v₀" => of_calibration moving η' scalar power exponent span W notes arg
  installed samePage y angles spec defect cal paths cusp ω x f hd mark close room height still fixed

variable (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (clock : WindowCalendar w k e) {r d₀ : ℕ} {b : (fest I (melodies k η)).Cast}
    (hb : b.n = r + 3) (φ : Phases d₀) (z : UnitAddTorus (Fin d₀))
    {m m' : Menu} (hm : moving.prep.meal.menu = m) (hm' : scalar.prep.meal.menu = m')
    (D : Disk moving.ℓ (RingHom.id ℂ) cal.gates moving.prep moving.q J moving.t I y
      w.L w.C ε b)

local notation "info" => ArchSlice.Paired.sampling v₀ he inner
local notation "obj₀" => SamplingData.sample info clock r b hb φ
local notation "chart₀" => Seeds.Realized.chart (obj₀) D
local notation "θ₀" => (fun u => BoundaryCosts.angles φ.u φ.j (z, u))
local notation "θ₁" => BoundaryCosts.angles φ.u' φ.j' (z, φ.θ)
local notation "src₀" => seedSource (a := a) (s := ArchSlice.Paired.seed v₀ he inner)
  (b := b) hm (Paired.rates v₀ b.n) (Paired.gateModulus v₀)
local notation "slot₀" => atSlot moving.prep.meal (same moving.prep.meal hm)
local notation "slot₁" => atSlot scalar.prep.meal (same scalar.prep.meal hm')
local notation "actual₀" => (fun l i => collect (counter k (melodies k η) b.n) i
  (fun j => cal.gates b.n j i) ((slot₀) l))
local notation "g₁" => (fun l i => collect (counter k (melodies k η') b.n) i
  (fun j => scalar.gates b.n j i) ((slot₁) l))

set_option maxHeartbeats 400000 in
/-- At a cast chosen for the original moving calibration, use its disk unchanged.
The event works for every occurrence and every common port realizing both
moving coordinates and the passive phases of those same wires. -/
theorem calibrated_ports (fixedAngle : ∀ u v, φ.u.shift u φ.j = φ.u.shift v φ.j) :
    (v₀).move.gates = cal.gates ∧ (v₀).moving.prep = moving.prep ∧
    (v₀).y = y ∧
    ∀ᶠ i in (chart₀).F.W.U,
      (∀ {V : Type} [Fintype V] [DecidableEq V]
        (g : ∀ j, (moving.r j).A ↪ V) (p : Port V qbar .arch) (js jc : V),
        p.σ = moving.σ →
        (∀ j, p.z ∘ g j = (moving.r j).palette (θ₀ ((chart₀).angles z i))) →
        (∀ j, g j ((moving.r j).axis true) = js) →
        ∀ l,
          let A : Air V qbar ((chart₀).X i) := (v₀).fullUnit g b.n i (slot₀ l)
          let B : Air Bool ℂ ((chart₀).X i) := actual₀ l i
          let q := moving.ℓ.port (RingHom.id ℂ) (θ₀ ((chart₀).angles z i))
          ReadsBelt chart₀ (src₀ l) θ₀ z i js jc p A ∧
            ∀ (N : ℕ) (u : Fin N), (LeafLinks.samplePort N js jc p u).evalM A.val =
              (LeafLinks.samplePort N true false q u).evalM B.val) ∧
      (∀ l, LeafGates.Reads (X := (chart₀).Y i)
        (scalar.ℓ.port scalar.place θ₁) (g₁ l i)
        ((scalarGate (scalar_rates scalar fixed b.n) θ₁ (slot₁ l)).mat i)
        ((scalarGate (scalar_rates scalar fixed b.n) θ₁ (slot₁ l)).back i)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have read := (v₀).fullUnit_seed he inner clock hb φ z hm hm'
    ((v₀).rates b.n) (v₀).gateModulus (scalar_rates scalar fixed b.n) D fixedAngle
  filter_upwards [read] with i hi
  refine ⟨?_, hi.2⟩
  intro V _ _ g p js jc hσ hp haxis l
  exact ⟨hi.1 g p js jc hσ hp haxis l,
    fun N => ((v₀).fullUnit_samples g b.n i (slot₀ l) p (θ₀ ((chart₀).angles z i))
      jc hσ hp haxis N).2⟩

end Paired
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
