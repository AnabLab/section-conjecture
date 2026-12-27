import SectionConjecture.LogBound.SeedEstimates.MovingFrames

/-!
# Doubt 3: the disk at the output of the construction

Part of #2721 and of the register #3672, doubt 3 (addendum, the moving system, M4, and
`prop:disks`). The specializing disk is built at the output of the construction, after the
Laurent steps and the removal of the phase actions (`CircleSeed.Reads.still`), not at a fixed
phase on an individual leaf. Its central case has distinct active and dormant flags.

`MovingInput.spec` (JointPlan/Centres/MovingInput.lean) needs a field of definition for the
moving flag (`SmallDisc`). At displaced complex centres there is none, so here the moving flag
is read through one analytic frame `A` of the whole output flag (`AnalyticFrame`, #2938):

* `output_disk`: `AnalyticFrame.interpolate` at the radius `exp(-4S/5)` gives one field near
  the sample on the circle `|z| = exp(-S)`, nearly constant on the deep disk `exp(-(c+3)k)`
  (`AnalyticFrame.deep_of_scale` and `Measure.stable`), and near every representative of the
  measured central case at the centre. The field is chosen before the representative.
* `output_spec`: hence the transferred `SpecAt` for every transferred sample which the sample
  contains on the circle (all markings at once), and the centre bound, as in
  `MovingInput.spec`. The circle hypothesis is the conclusion of `CircleSeed.local_circle` at
  the shifted case, for all arguments `θ`. Neither `Scale.Good` nor a field of definition of
  the centre enters; the dormant flag `X.G` is arbitrary, and the gauge `g` is one bounded
  dyadic matrix (the output move at turn zero).

The analytic output frame and the identification of its flags with the issued ones are
hypotheses here.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.OutputDisk

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register Lengths
open FlagInterpolation hiding ht Maps
open JointPlan.DiskCentre

/-- The subpowers of `exp S` are subpowers of `exp k` for `S ≤ k`. -/
theorem subpower_exp_mono [M : World] [Arith M] {S k : ★ℝ} (hSk : S ≤ k)
    {p : ★ℝ → Prop} (hp : BoundLE p (Subpower (sExp S))) : BoundLE p (Subpower (sExp k)) := by
  intro x hx px q hq
  refine (hp hx px q hq).trans ?_
  have hq0 : (0 : ★ℝ) ≤ (q : ★ℝ) := Rat.cast_nonneg.mpr (by exact_mod_cast hq.le)
  rw [RealAPI.rpow_def_of_pos (RealAPI.exp_pos _), RealAPI.rpow_def_of_pos (RealAPI.exp_pos _),
    RealAPI.log_exp, RealAPI.log_exp]
  exact RealAPI.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSk hq0)

/-- The disk at the output of the construction, for an analytic frame of the output flag
(addendum, the moving system; `MovingInput.disk` without a field of definition, at the radii of
the regime): one field, chosen before any representative of the centre. -/
theorem output_disk : ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a : ★ Arena} {c : ℕ}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P : ℕ} {B : Band} {t : Temp} (width : rig.width = t.width)
    {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I) (g : GL I (★ℚ_[2]))
    {Θ : Type} (sample : ★ℂ → Θ → (B.line I).Register a) {S : ★ℝ},
    OrientationData.ComesFromEngine a → 1 ≤ c → X.Costs k P →
    Wide k (OrientationData.margin P) B → BoundLE Limited p → Holds p k → Both p X.rack →
    X.F = A.F 0 → Both Limited g →
    Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) →
    (∀ s, cnorm s = sExp (-S) → ∀ θ, ∃ v,
      (e.toRegisterModel.recast t width).Rep v
        (untwist g (e.meter.run B {X with F := A.F s})) ∧ Near (sLog k) v (sample s θ)) →
    ∃ y : (B.line I).Field a, y.WireDisk (sExp (-4 * S / 5)) ∧
      (∀ z, cnorm z ≤ sExp (-4 * S / 5) → (y z).Caps t) ∧
      (∀ z, cnorm z = sExp (-S) → ∀ θ, Near (sLog k) (y z) (sample z θ)) ∧
      (∀ z, cnorm z ≤ sExp (-((c + 3 : ℕ) : ★ℝ) * k) → Near (sLog k) (y z) (y 0)) ∧
      ∀ m : (B.line I).Register a, e.Rep m (untwist g (e.meter.run B X)) →
        Near (sLog k) (y 0) (m.shift (t.lo - rig.lo)) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B t width p _ A g Θ sample S warm hc costs wide low scale rack
    origin bg hS hSk hp circle
  have := e.giant
  have := e.meter.swell_giant
  have hk : Huge k := Giant.huge
  obtain ⟨wet, -, rim, inner⟩ := scale_radii (k := k) (c := c) hk hS hSk hp
  have H := ‡AnalyticFrame.interpolate e warm hc costs wide A low scale rack origin wet bg
  obtain ⟨y, hy, rep⟩ := (RegisterModel.diskRep_recast (e := width)).mpr H
  dsimp only at rep
  have hr := rep 0 (by rw [ComplexAPI.cnorm_zero]; exact (RealAPI.exp_pos _).le)
  rw [← origin] at hr
  have hdeep := AnalyticFrame.deep_of_scale (β := β) (c := c) hk A origin (subpower_exp_mono hSk hp)
  refine ⟨y, hy, fun z hz => (rep z hz).caps, ?_, ?_, fun m hm => hr.near (hm.recast width)⟩
  · intro z hz θ
    obtain ⟨v, hv, near⟩ := circle z hz θ
    exact ((rep z (hz.le.trans rim)).near hv).trans near
  · intro z hz
    have hz' := rep z (hz.trans inner)
    have hn := hdeep z hz
    rw [← e.meter.stable wide.1 costs.good (costs.of_haze hn).good hn] at hz'
    exact hz'.near hr

/-- `MovingInput.spec` at the output of the construction (addendum, the moving system and
`prop:disks`; #3672, doubt 3): one analytic frame `A` of the whole output flag with
`X.F = A.F 0`, an arbitrary dormant flag `X.G`, and one bounded output gauge `g`. The circle
hypothesis is the conclusion of `CircleSeed.local_circle` at the shifted case, for all
arguments `θ`. No `Scale.Good` and no field of definition. One field `y`, chosen first, has the
transferred `SpecAt` for every transferred sample which `sample` contains on the circle, and
its centre is within every standard multiple of `√(log k)` of every representative of the
measured central case. -/
theorem output_spec : ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a : ★ Arena} {c : ℕ}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P : ℕ} {B : Band} {t : Temp} (width : rig.width = t.width)
    {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I) (g : GL I (★ℚ_[2]))
    {Θ : Type} (sample : ★ℂ → Θ → (B.line I).Register a) {T S C' : ★ℝ},
    OrientationData.ComesFromEngine a → 1 ≤ c → X.Costs k P →
    Wide k (OrientationData.margin P) B → BoundLE Limited p → Holds p k → Both p X.rack →
    X.F = A.F 0 → Both Limited g →
    Huge S → S ≤ k → BoundLE p (Subpower (sExp S)) → ((c + 3 : ℕ) : ★ℝ) ≤ C' →
    t.lo = 0 → t.width = T →
    (∀ s, cnorm s = sExp (-S) → ∀ θ, ∃ v,
      (e.toRegisterModel.recast t width).Rep v
        (untwist g (e.meter.run B {X with F := A.F s})) ∧ Near (sLog k) v (sample s θ)) →
    ∃ y : (B.line I).Field a,
      (∀ (ε : ★ℝ) (sector : ★ (Set ℝ)) (smp : Samples a (B.line I)), 0 < st ε →
        (∀ (z : ★ℂ) (θ : ★ℝ), cnorm z = sExp (-S) → ☆(θ ∈ sector) →
          ∃ q, sample z q = smp.at z θ) →
        IsSpec T k S C' ε smp y sector) ∧
      ∀ m : (B.line I).Register a, e.Rep m (untwist g (e.meter.run B X)) →
        ∀ ε : ★ℝ, 0 < st ε → rd (y 0) (m.shift (t.lo - rig.lo)) ≤ ε * sSqrt (sLog k) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B t width p _ A g Θ sample T S C' warm hc costs wide low scale
    rack origin bg hS hSk hp hC hl hT circle
  obtain ⟨y, hy, caps, circ, deep, cen⟩ := ‡output_disk e width A g sample warm hc costs wide
    low scale rack origin bg hS hSk hp circle
  have hpos : 0 < sSqrt (sLog k) := e.toRegisterModel.huge.sqrt.pos
  have := e.giant
  have hk : Huge k := Giant.huge
  have hd : sExp (-C' * k) ≤ sExp (-((c + 3 : ℕ) : ★ℝ) * k) := by
    have := mul_le_mul_of_nonneg_right hC hk.nonneg
    exact RealAPI.exp_le_exp.mpr (by linarith)
  refine ⟨y, fun ε sector smp hε hsmp => ?_, fun m hm ε hε => error_of_tiny (cen m hm) hpos hε⟩
  refine ‡enter_spec smp t y hl hT le_rfl hy caps ?_ ?_
  · intro z θ hz hθ
    obtain ⟨q, hq⟩ := hsmp z θ hz hθ
    rw [← hq]
    exact error_of_tiny (circ z hz q) hpos hε
  · intro z hz
    exact error_of_tiny (deep z (hz.trans hd)) hpos hε

end SectionConjecture.LogBound.SeedEstimates.OutputDisk
