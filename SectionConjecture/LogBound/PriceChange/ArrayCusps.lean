import SectionConjecture.LogBound.PriceChange.ArrayRouting
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Calibration

/-!
# Cusp data for the source array

Fxstart 47–56 and trmark 189–219. Choose a level before varying
the lift and marking. Its frame group fixes the order of the
moving cusp. On the scalar side the degree comes from the pool.
Both preparations can use the same linear depth without identifying
their root angles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit CAT VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink Transport
open scoped Grid Alphabet Classical

local instance cuspSky : InterpolationSystem := recovery.sky
local instance cuspRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

/-- The substitution keeps the original cusp coordinate. Consequently the
degree of the complex slice is the exact order of its marked chart. -/
theorem chart_degree : ℓ.d = p.M.e := by
  calc
    ℓ.d = p.e (p.axis false) := (p.orders false).symm
    _ = p.e (p.s.ι none) := congrArg p.e p.cusp
    _ = p.M.e := p.fits.root_kept none p.fits.kept

theorem chart_depth : ℓ.S false = p.W (p.s.ι none) := by
  rw [← p.cusp, p.scale]

/-- At a level whose chart uses the full group order, a relabelling
of the frames leaves the branch degree unchanged. -/
theorem degree_of_frames {A : Type} (f : p.M.G ≃ A)
    (he : (p.M.e : ℕ) = Nat.card p.M.G) :
    (ℓ.d : ℕ) = Nat.card A := by
  rw [p.chart_degree, he, Nat.card_congr f]

end Wire

namespace MarkedArray

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)

open Plant.Readings (count)

/-- A single moving wire per marking determines both its order and
its depth. Every other wire of that marking has the same pair. -/
theorem CommonCusps.wire {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    (c : v.CommonCusps i) (j : Fin (count Γ m i)) (t) :
    let p := (v.pairAt i j).moving.r t
    p.M.e = c.em ∧ p.W (p.s.ι none) = c.Sm := by
  intro p
  exact ⟨p.chart_degree.symm.trans (c.order j), p.chart_depth.symm.trans (c.height j)⟩

variable (em es : ℕ+) (β : Fin (count Γ m i) → ℝ)
    (hs : ∀ j, (v.pairAt i j).scalar.P.e = es)
    (hS : ∀ j, (v.pairAt i j).scalar.ℓ.S = GridEstimates.pitch k w.C (β j))

/-- The prescribed depth schedule suffices also for empty wire families.
The sampling exponent of the scalar program may vary with the marking. -/
def commonCuspsOfPitch
    (hm : ∀ j, (v.pairAt i j).moving.ℓ.d = em)
    (hM : ∀ j, (v.pairAt i j).moving.ℓ.S = GridEstimates.pitch k w.C (e i.1 i.2)) :
    v.CommonCusps i where
  em := em
  es := es
  Sm := w.C * k
  Ss := w.C * k
  pos := mul_pos w.depth (zero_lt_one.trans (one_lt_two.trans_le a.c.large))
  pos' := mul_pos w.depth (zero_lt_one.trans (one_lt_two.trans_le a.c.large))
  order := hm
  order' j := (v.pairAt i j).fixed.field.degree.trans (hs j)
  height j := congrFun (hM j) false
  height' j := congrFun (hS j) false

/-- Read the common moving degree and depth on one actual chart
at each marking. The sampling depth follows from the retained exponent. -/
def commonCuspsOfCharts (hc : ∀ j, ∃ t,
    let p := (v.pairAt i j).moving.r t
    p.M.e = em ∧ p.W (p.s.ι none) = w.C * k) : v.CommonCusps i := by
  refine v.commonCuspsOfPitch i em es β hs hS ?_ ?_
  · intro j
    obtain ⟨t, hd, -⟩ := hc j
    exact ((v.pairAt i j).moving.r t).chart_degree.trans hd
  · intro j
    obtain ⟨t, -, h⟩ := hc j
    funext b
    cases b
    · exact ((v.pairAt i j).moving.r t).chart_depth.trans h
    · exact (v.pairAt i j).power

/-- For charts installed by `OverSpread.levelAt` and `BlockModel.marked`
the order equation in `hf` holds by definition. Use the group of the
chosen level for `A`, independently of the centre and the marking. -/
def commonCuspsOfFrames (A : Type) [Finite A] [Nonempty A]
    (hf : ∀ j, ∃ t, let p := (v.pairAt i j).moving.r t
      Nonempty (p.M.G ≃ A) ∧ (p.M.e : ℕ) = Nat.card p.M.G ∧
        p.W (p.s.ι none) = w.C * k) : v.CommonCusps i := by
  refine v.commonCuspsOfCharts i ⟨Nat.card A, Nat.card_pos⟩ es β hs hS ?_
  intro j
  obtain ⟨t, ⟨f⟩, he, hd⟩ := hf j
  refine ⟨t, ?_, hd⟩
  let p := (v.pairAt i j).moving.r t
  exact p.chart_degree.symm.trans (PNat.coe_injective (p.degree_of_frames f he))

end MarkedArray

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
