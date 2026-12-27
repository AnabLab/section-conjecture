import SectionConjecture.LogBound.JointPlan.Centres.DiskCentre
import OAI.AlgebraicGeometry.ZilberPink.Lengths.Measurements
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Disk

/-!
# From a disk of representatives to a transferred specializing disk

The internal half of (G3) on #2721: the field of a disk representative becomes, at the stage, the
transfer of a specializing disk `SpecAt` for the transferred sample, and its value at the centre
stays near every representative of the central object. This is `Lengths.enter` and
`Lengths.perform` of openai/math for `SpecAt` instead of `Realizable`.

* `Samples`, `Samples.at`, `IsSpec`: internal samples on a wire and the transferred `SpecAt` of an
  internal field, so that statements need no transfer of internal wires;
* `enter_spec`: the transferred `SpecAt` from internal bounds on the holomorphic field, its caps,
  the circle and the deep centre;
* `spec_of_reps`: the bounds from representatives on a model with lower temperature `0`: the field
  represents the disk of objects, the transferred sample represents the same objects on the
  circle, and the objects are constant on the deep centre;
* `exists_spec_of_diskRep`: the same from a `DiskRep`, keeping the comparison at the centre with
  any other representative (step 5, `DiskCentre`).

The geometric inputs (the disk of objects, its constancy near the centre and the identification of
the sample on the circle) are hypotheses here. They are the seam (G1) on #2721.
-/

namespace SectionConjecture.LogBound.JointPlan.DiskCentre

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Wire Wire.Register Lengths

section Defs

variable [M : World] {a : ★ Arena} {A : Wire}

/-- Internal samples on a wire: a value at each point and angle. -/
@[implicit_reducible] def Samples (a : ★ Arena) (A : Wire) := ★ (ℂ → ℝ → a A.X)

/-- The value of internal samples at an internal point and angle. -/
@[implicit_reducible] def Samples.at (x : Samples a A) (z : ★ ℂ) (θ : ★ ℝ) : A.Register a :=
  ☆(x z θ)

/-- The transferred specializing disk `SpecAt` of an internal field for internal samples. -/
@[implicit_reducible] def IsSpec (T k S C' ε : ★ ℝ) (x : Samples a A) (y : A.Field a)
    (sector : ★ (Set ℝ)) : Prop :=
  ☆(HodgeBounds.SpecAt T k S C' ε x y sector)

end Defs

private theorem enter_spec_raw : ∀ᵂ M, ∀ {a : ★ Arena} {Y : Wire} {T k S C' ε R : ★ ℝ}
    {sector : ★ (Set ℝ)} (sample : ★ (ℂ → ℝ → a Y.X)) (u : Temp) (y : Y.Field a),
    u.lo = 0 → u.width = T → sExp (-4 * S / 5) ≤ R → y.WireDisk R →
    (∀ z, cnorm z ≤ R → (y z).Caps u) →
    (∀ (s : ★ ℂ) (θ : ★ ℝ), cnorm s = sExp (-S) → ☆(θ ∈ sector) →
      rd (y s) (☆(sample s θ) : Y.Register a) ≤ ε * sSqrt (sLog k)) →
    (∀ s, cnorm s ≤ sExp (-C' * k) → rd (y s) (y 0) ≤ ε * sSqrt (sLog k)) →
    ☆(HodgeBounds.SpecAt T k S C' ε sample y sector) := by
  eventually M =>
  transfer
  intro a Y T k S C' ε R sector sample u y hl hu hR disk caps circle center
  have hD : HodgeBounds.specDom S ⊆ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall hR
  refine ⟨disk.mono hD, fun s hs => ?_, fun s hs θ hθ => circle s θ hs hθ, center⟩
  have hi : u.u = T := by simpa [Therm.width, hl] using hu
  have h := caps s (by simpa using hD hs)
  rwa [hl, hi] at h

/-- `Lengths.enter` for `SpecAt`: internal bounds on the holomorphic field, its caps on `[0, T]`,
the samples on the circle and the deep centre give the transferred specializing disk. -/
theorem enter_spec : ∀ᵂ M, ∀ {a : ★ Arena} {Y : Wire} {T k S C' ε R : ★ ℝ}
    {sector : ★ (Set ℝ)} (sample : Samples a Y) (u : Temp) (y : Y.Field a),
    u.lo = 0 → u.width = T → sExp (-4 * S / 5) ≤ R → y.WireDisk R →
    (∀ z, cnorm z ≤ R → (y z).Caps u) →
    (∀ (s : ★ ℂ) (θ : ★ ℝ), cnorm s = sExp (-S) → ☆(θ ∈ sector) →
      rd (y s) (sample.at s θ) ≤ ε * sSqrt (sLog k)) →
    (∀ s, cnorm s ≤ sExp (-C' * k) → rd (y s) (y 0) ≤ ε * sSqrt (sLog k)) →
    IsSpec T k S C' ε sample y sector := by
  eventually M =>
  intro a Y T k S C' ε R sector sample u y hl hu hR disk caps circle center
  exact ‡enter_spec_raw sample u y hl hu hR disk caps circle center

/-- The bounds of `enter_spec` from representatives (`Lengths.perform`). The model has lower
temperature `0` and upper temperature `T`; the field represents the disk of objects, the
transferred sample represents the same objects on the circle, and the objects are constant on
the deep centre. -/
theorem spec_of_reps : ∀ᵂ M, ∀ [RegisterKit M] {a : ★ Arena} {u : Temp} {Y : Wire}
    {k T S C' ε R : ★ ℝ} {sector : ★ (Set ℝ)} {b : RegisterModel (sLog k) a u}
    (sample : Samples a Y) (y : Y.Field a) {X : ★ ℂ → b.Obj Y},
    u.lo = 0 → u.width = T → 0 < st ε → sExp (-4 * S / 5) ≤ R → sExp (-S) ≤ R →
    sExp (-C' * k) ≤ R → y.WireDisk R → (∀ z, cnorm z ≤ R → b.Rep (y z) (X z)) →
    (∀ z, cnorm z ≤ sExp (-C' * k) → X z = X 0) →
    (∀ (s : ★ ℂ) (θ : ★ ℝ), cnorm s = sExp (-S) → ☆(θ ∈ sector) →
      b.Rep (sample.at s θ) (X s)) →
    IsSpec T k S C' ε sample y sector := by
  eventually M =>
  intro _ a u Y k T S C' ε R sector b sample y X hl hu hε hR hS hC disk reps const circ
  have h0 : cnorm (0 : ★ ℂ) ≤ R := by
    rw [ComplexAPI.cnorm_zero]
    exact (RealAPI.exp_pos _).le.trans hC
  refine ‡enter_spec sample u y hl hu hR disk (fun z hz => (reps z hz).caps) ?_ ?_
  · intro s θ hs hθ
    exact near_margin (reps s (hs.le.trans hS)) (circ s θ hs hθ) hε
  · intro s hs
    have hr := reps s (hs.trans hC)
    rw [const s hs] at hr
    exact near_margin hr (reps 0 h0) hε

/-- `spec_of_reps` from a disk representative: some field gives the transferred specializing
disk, represents the disk of objects, and its value at the centre is within every standard
multiple of `√(log k)` of any other representative of the central object. -/
theorem exists_spec_of_diskRep : ∀ᵂ M, ∀ [RegisterKit M] {a : ★ Arena} {u : Temp} {Y : Wire}
    {k T S C' ε R : ★ ℝ} {sector : ★ (Set ℝ)} {b : RegisterModel (sLog k) a u}
    (sample : Samples a Y) {X : ★ ℂ → b.Obj Y} {p : Y.Register a},
    u.lo = 0 → u.width = T → 0 < st ε → sExp (-4 * S / 5) ≤ R → sExp (-S) ≤ R →
    sExp (-C' * k) ≤ R → b.DiskRep R X →
    (∀ z, cnorm z ≤ sExp (-C' * k) → X z = X 0) →
    (∀ (s : ★ ℂ) (θ : ★ ℝ), cnorm s = sExp (-S) → ☆(θ ∈ sector) →
      b.Rep (sample.at s θ) (X s)) →
    b.Rep p (X 0) →
    ∃ y : Y.Field a, IsSpec T k S C' ε sample y sector ∧
      (∀ z, cnorm z ≤ R → b.Rep (y z) (X z)) ∧
      ∀ c : ★ ℝ, 0 < st c → rd (y 0) p ≤ c * sSqrt (sLog k) := by
  eventually M =>
  intro _ a u Y k T S C' ε R sector b sample X p hl hu hε hR hS hC hd const circ hp
  obtain ⟨y, disk, reps, h0⟩ := DiskRep.centre ((RealAPI.exp_pos _).le.trans hC) hd
  exact ⟨y, ‡spec_of_reps sample y hl hu hε hR hS hC disk reps const circ, reps,
    fun c hc => near_margin h0 hp hc⟩

end

end SectionConjecture.LogBound.JointPlan.DiskCentre
