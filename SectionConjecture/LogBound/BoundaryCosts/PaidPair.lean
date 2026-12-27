import SectionConjecture.LogBound.BoundaryCosts.GridPair
import SectionConjecture.LogBound.SeedEstimates.IssuedVisits
import SectionConjecture.LogBound.SeedEstimates.VerticalPath

/-!
# Pair the paid moving visits with the prescribed scalar

Trcal 114–189, 193–312 and trchoice 6–9. Work at an arbitrary
address on the common grid and price event. Each band has one
action and list of labels throughout the visits, the vertical
comparison and both signal estimates. The scalar comparison and
the geometric disk remain explicit inputs.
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

/-- One entry in the retained list. This is the pointwise conclusion
of `priced_rim_sequence`, before the plan or wires are supplied. -/
def PricedEntry (ι : B → Type) [∀ b, Finite (ι b)]
    (c : WireCost) (η G A J' err D H₀ u t C : ℝ) (m n₀ C₀ N₀ d : ℕ)
    (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] : Prop :=
  c.Paid F η err ∧
    ∀ {n : ℕ} {R : B → ℕ → Type} {p : Plan R n}
      {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (w : Family ι p ℓ σ),
      (∀ z, (w z).Issued F.k D H₀ u t C m n₀ C₀) →
      (∀ z, (w z).S.C.holes.card ≤ N₀) → PricedRim w c F.k η G A J' C d

/-- Use one prescribed entry and the common grid event at any address.
In particular no price, path estimate or vertical comparison is assumed
for a completed gate. The disk at zero is placed by `eM` as required
by the subsequent change to the issued marking. -/
def of_visits (η' : ℝ) (scalar : Program k η' J ε)
    (power : v.ℓ.S true = k ^ e) (exponent : e ≤ w.βmax)
    (span : Lengths.span ((v.N : ℝ) * v.N) v.temp.width J (ε / 4) ≤ w.L)
    (W : GridW (retained a) v.temp)
    (φ : ℂ → ℝ → ∀ b (K : Region), v.R b K.len → Smooth (ι b))
    (arg : Spin → ℝ) {sector : Set ℝ} (angles : ∀ θ, arg θ ∈ sector)
    {X : Type} [AddCommGroup X] (eM : X ≃+ v.Y)
    (y : ℂ → a.c.fuel.A X)
    (stage_spec : SpecAt v.temp.width k (v.ℓ.S true) w.C (ε / 16)
      (v.onBand W φ eM) y sector)
    (defect : ∀ θ, (songs W (v.marks φ arg) θ).Still v.temp.width
      (v.budget.η * Real.log k))
    (hJ : 0 ≤ J) (ready : Ready k v.m v.p)
    {D₀ H₀ u t C : ℝ} {m n₀ C₀ N₀ d : ℕ}
    (entry : PricedEntry ι (bill) η G v.A (J + v.temp.width) err D₀ H₀ u t C
      m n₀ C₀ N₀ d a.c.fuel)
    (issued : ∀ z, (v.r z).Issued k D₀ H₀ u t C m n₀ C₀)
    (holes : ∀ z, (v.r z).S.C.holes.card ≤ N₀)
    {r : ℝ} (rate : 0 ≤ r)
    (small : v.temp.width * (2 * H + v.temp.width) * (2 * √H * r) ≤ ((bill).e / 2) ^ 2)
    {atChart : ∀ b, Smooth (ι b) → Prop}
    (grid : OnGrid ι v.N (a := retained a) W J (bill).e r atChart)
    (loc : ∀ (z : B × Fin v.N) θ, atChart z.1 (selected v.p (v.marks φ arg) z θ))
    (letters : ∀ z, (v.r z).Letters)
    (visits : ∀ z θ (wet : (v.r z).Wet),
      let g := selected v.p (v.marks φ arg) z θ
      let x := inBand (band ι v.p z) g
      Nonempty (BandVisits (letters z) wet θ (labels g (v.p.bin z).r).toEquiv W x
        D (err*η) L))
    (zero : Wire.ZeroArc)
    (pathsAtOne : ∀ z, Adapter.volume (band ι v.p z) J v.temp.width k ≠ 0 →
      let b := band ι v.p z
      letI : DecidableEq b.n := b.I.dec
      letI : Fintype b.n := b.I.fin
      Moving.firstJets ≤ (v.r z).C ∧ ∃ A : Matrix b.n b.n ℤ,
        A.det ≠ 0 ∧ (∀ i j, (A i j).natAbs ≤ d) ∧ ∀ wet, (letters z).Path wet A)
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
    Paired a ι I w η J ε e G M := by
  have tests := entry.2 v.r issued holes
  obtain ⟨banked, walk⟩ := grid v.p ready.plan
  refine of_grid v η' scalar power exponent span W φ arg angles eM y stage_spec defect hJ
    ready tests entry.1 rate small banked ?_ ?_ paths cusp ω x f hd mark close room height
    still fixed
  · intro z θ
    obtain ⟨trip⟩ := visits z θ ((v.r z).wet_of_room (tests.price.room z))
    exact walk _ z θ (loc z θ) (letters z) trip
  · intro z hz
    obtain ⟨jets, A, det, size, cross⟩ := pathsAtOne z hz
    exact ⟨jets, A, det, size, (cross _).vertical zero⟩

end Paired
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
