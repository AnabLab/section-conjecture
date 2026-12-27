import SectionConjecture.LogBound.SeedEstimates.IssuedPage
import SectionConjecture.LogBound.SeedEstimates.MarkedSpec

/-!
# The specializing disk for the actual issued pattern

Keep every marked test of the same preimage pattern. The digit restoration
and sample evaluation are those of the displayed page in its source order.
One analytic disk serves the entire prescribed sector.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register Lengths
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps
open JointPlan.DiskCentre

open CircleSeed MarkedWires Schanuel Circuit HodgeBounds DigitWindows
open scoped Grid Alphabet

variable {B J : Type} [Finite J] {Ib : B → Type} [∀ b, Finite (Ib b)] {R : B → ℕ → Type}
    {W : J → Type} [∀ j, Finite (W j)]

theorem issued_spec : ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a : ★ Arena} {c : ℕ}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P : ℕ} (width : rig.width = diskCap.width)
    {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I) (g : GL I (★ℚ_[2]))
    {U : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block Ib R (W j) (K j)))
    (q : ★((∀ j, panel (W j) (K j)) ≃+ U.X))
    (b : ★CentralBand) (w : ★ℕ) (f : Grid.Pattern U (CircleSeed.before b w (ixOf I)))
    {N : Type} (song : N → ★(ℂ → ℝ → BlockStates Ib R a))
    {T S C' ε : ★ℝ} (sector : ★(Set ℝ)),
    let B : Band := ☆(b.band w)
    OrientationData.ComesFromEngine a → 1 ≤ c → X.Costs k P →
    Wide k (OrientationData.margin P) B → BoundLE Limited p → Holds p k → Both p X.rack →
    X.F = A.F 0 → Both Limited g →
    Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ C' →
    diskCap.width = T → 0 < st ε →
    (∀ z, cnorm z = sExp (-S) → ∀ ν (θ : ★ℝ), ☆(θ ∈ sector) →
      (e.toRegisterModel.recast diskCap width).Rep
        (displayed v q T b w (ixOf I) f ☆(⬡(song ν) z θ))
        (untwist g (e.meter.run B {X with F := A.F z}))) →
    ∃ y : (B.line I).Field a,
      (∀ ν, IsSpec T k S C' ε (outputSample v q T b w (ixOf I) f (song ν)) y sector) ∧
      ∀ m : (B.line I).Register a, e.Rep m (untwist g (e.meter.run B X)) →
        ∀ δ : ★ℝ, 0 < st δ →
          rd (y 0) (m.shift (diskCap.lo - rig.lo)) ≤ δ * sSqrt (sLog k) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P width p _ A g U K v q b w f N song T S C' ε sector B warm hc costs wide
    low scale rack origin bg hS hSk hp hC hT hε circle
  refine ‡marked_spec e width A g (fun ν => outputSample v q T b w (ixOf I) f (song ν))
    sector warm hc costs wide low scale rack origin bg hS hSk hp hC hT hε ?_
  intro z hz ν θ hθ
  refine ⟨_, circle z hz ν θ hθ, ?_⟩
  rw [‡(outputSample_at (R := R) (I := Ib) (W₀ := W)) v q T b w (ixOf I) f (song ν) z θ
    ☆(⬡(song ν) z θ)
    (by transfer +merge; rfl)]
  exact Near.refl _

end SectionConjecture.LogBound.SeedEstimates.M5
