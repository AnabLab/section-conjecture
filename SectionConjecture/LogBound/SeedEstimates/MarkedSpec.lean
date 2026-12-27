import SectionConjecture.LogBound.SeedEstimates.OutputDisk
import SectionConjecture.LogBound.JointPlan.Centres.DiskIdentify

/-!
# One analytic output disk for the marked page

In M5 the markings and the arguments of the prescribed sector vary
after the disk is chosen. Use the whole family as the sample index
and keep the centre bound for every representative of the measured
case. The disk is on the translated cap, including the anchors.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register Lengths
open FlagInterpolation hiding ht Maps
open JointPlan.DiskCentre

theorem marked_spec : ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a : ★ Arena} {c : ℕ}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P : ℕ} {B : Band} (width : rig.width = diskCap.width)
    {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I) (g : GL I (★ℚ_[2]))
    {N : Type} (smp : N → Samples a (B.line I)) {T S C' ε : ★ℝ} (sector : ★(Set ℝ)),
    OrientationData.ComesFromEngine a → 1 ≤ c → X.Costs k P →
    Wide k (OrientationData.margin P) B → BoundLE Limited p → Holds p k → Both p X.rack →
    X.F = A.F 0 → Both Limited g →
    Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ C' →
    diskCap.width = T → 0 < st ε →
    (∀ z, cnorm z = sExp (-S) → ∀ ν (θ : ★ℝ), ☆(θ ∈ sector) → ∃ v,
      (e.toRegisterModel.recast diskCap width).Rep v
        (untwist g (e.meter.run B {X with F := A.F z})) ∧ Near (sLog k) v ((smp ν).at z θ)) →
    ∃ y : (B.line I).Field a, (∀ ν, IsSpec T k S C' ε (smp ν) y sector) ∧
      ∀ m : (B.line I).Register a, e.Rep m (untwist g (e.meter.run B X)) →
        ∀ δ : ★ℝ, 0 < st δ →
          rd (y 0) (m.shift (diskCap.lo - rig.lo)) ≤ δ * sSqrt (sLog k) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B width p _ A g N smp T S C' ε sector warm hc costs wide low
    scale rack origin bg hS hSk hp hC hT hε circle
  let angles : Set (★ℝ) := fun θ => ☆(θ ∈ sector)
  let sample (z : ★ℂ) (q : N × ↥angles) := (smp q.1).at z q.2.val
  obtain ⟨y, hy, hm⟩ := ‡OutputDisk.output_spec e width A g sample warm hc costs wide low
    scale rack origin bg hS hSk hp hC (‡diskCap_lo) hT
    (fun z hz q => circle z hz q.1 q.2.val q.2.property)
  exact ⟨y, fun ν => hy ε sector (smp ν) hε (fun _ θ _ hθ => ⟨(ν, ⟨θ, hθ⟩), rfl⟩), hm⟩

end SectionConjecture.LogBound.SeedEstimates.M5
