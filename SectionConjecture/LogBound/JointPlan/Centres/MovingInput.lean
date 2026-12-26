import SectionConjecture.LogBound.JointPlan.Centres.DiskSpec
import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.GridMeasurements

/-!
# The geometric input of the moving disk

The seam (G1) on #2721 between the generation of the moving flags (`lem:gen`, #2719), the
calibration of the sample, and the moving disk with its value at the centre (steps 5–6 of the
roadmap on #2098). One structure at one internal index collects what
`OrientationData.interpolate` needs on the actual moving wires, together with the deep centre and
the comparison of the sample on the circle.

* `MovingInput`: the structure. The fields `deep` and `circle` are the two estimates beyond the
  hypotheses of `interpolate`.
* `MovingInput.disk`: one field on the disk, with caps, near the sample on the circle, nearly
  constant on the deep centre, and with value at the centre near the representative `m` of the
  measurement of the central case, after the recast to the cap `t`.
* `MovingInput.spec`: hence, for one field, the transferred `SpecAt` for every transferred
  sample which the sample of the input contains on the circle (all markings at once), and the
  centre within every standard multiple of `√(log k)` of the recast representative.
* `deep_of_view`, `deep_of_scale`: the field `deep` from the small-disc view of the moving flags
  (`coast_center`), at depth `exp(-(c+3)k)` for a small-disc class below the subpowers of `exp k`;
* `scale_radii`: the scale fields `wet`, `rim`, `inner` and `SmallDisc.Deep p` for the radii of the
  regime.
* `rep_probe_input`: the representative `m` for `g = 1`: the band of the probe, when the central
  case is near a case with the flags and markers of the probe (`rep_probe`, `Measure.stable`).
-/

namespace SectionConjecture.LogBound.JointPlan.DiskCentre

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Availability Wire Wire.Register Lengths
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

section

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ℝ} {a : ★ Arena} {c : ℕ}
    {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]

/-- The geometric input of the moving disk at one internal index: the hypotheses of
`OrientationData.interpolate` for the moving flags on the grid of `e`, the radii `R ≥ r, d` of
the disk, the circle and the deep centre, the comparison of the cases on the deep centre, and
the comparison of the sample with representatives on the circle, after the recast to the cap
`t`. -/
structure MovingInput (e : OrientationData k β a c) (X : Case I)
    (P : ℕ) (B : Band) (t : Temp) (R r d : ★ℝ) {Θ : Type}
    (sample : ★ℂ → Θ → (B.line I).Register a) where
  warm : OrientationData.ComesFromEngine a
  hc : 1 ≤ c
  costs : X.Costs k P
  wide : Wide k (OrientationData.margin P) B
  width : rig.width = t.width
  K : Type
  [field : Field K]
  [char : CharZero K]
  p : ★ℝ → Prop
  [alc : Alcove p]
  σ : K →+* ★ℂ
  l : SmallDisc p σ
  Y : ModuleFlag K⸨X⸩ I
  good : Y.Good
  reel : l.d.DescendsToFractionField Y
  griff : Y.Griff (cov dsLaurent 0)
  low : BoundLE Limited p
  scale : Holds p k
  u : GL I (★ℂ)
  frame : Both p u
  rack : Both p X.rack
  origin : X.F = push u.val (l.view Y (wet_zero p))
  nonneg : 0 ≤ R
  wet : Mist p R
  F : ★ℂ → ModuleFlag (★ℂ) I
  view : ∀ z (h : InSmallDisc p z), F z = push u.val (l.view Y h)
  g : GL I (★ℚ_[2])
  bounded : Both Limited g
  rim : r ≤ R
  inner : d ≤ R
  deep : ∀ z, cnorm z ≤ d → X.NearCases k β (c+3) {X with F := F z}
  circle : ∀ z, cnorm z = r → ∀ θ, ∃ v,
    (e.toRegisterModel.recast t width).Rep v
      (untwist g (e.meter.run B {X with F := F z})) ∧ Near (sLog k) v (sample z θ)

end

attribute [instance] MovingInput.field MovingInput.char MovingInput.alc

section Deep

variable [M : World] [Arith M]
variable {k β : ★ℝ} {c : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- The field `deep` of `MovingInput` (`coast_center`): on a disk where the points are in the
small disc and small for a cost class `q` that relaxes to the active stability `sharp k (c+3)`,
the moving active flags are near the central one (`SmallDisc.view_near`, conjugated by `u`); the
dormant flag and the gauge do not move. -/
theorem deep_of_view [Giant k] [Giant (swell k β)] {X : Case I} {K : Type} [Field K]
    [CharZero K] {p q : ★ℝ → Prop} [Alcove p] [AddCut q] [MulTo q p q] {σ : K →+* ★ℂ}
    (l : SmallDisc p σ) {Y : ModuleFlag K⸨X⸩ I} {u : GL I (★ℂ)} {F : ★ℂ → ModuleFlag (★ℂ) I}
    {d : ★ℝ} (good : Y.Good) (reel : l.d.DescendsToFractionField Y) (frame : Both p u)
    (origin : X.F = push u.val (l.view Y (wet_zero p)))
    (view : ∀ z (h : InSmallDisc p z), F z = push u.val (l.view Y h))
    (small : ∀ z, cnorm z ≤ d → InSmallDisc p z ∧ Holds q z)
    (sharpens : BoundLE q (sharp k (c + 3))) :
    ∀ z, cnorm z ≤ d → X.NearCases k β (c + 3) {X with F := F z} := by
  intro z hz
  obtain ⟨w, hq⟩ := small z hz
  refine ⟨?_, ⟨1, one_pos, .refl _⟩, .refl _⟩
  change NearFlags _ X.F (F z)
  rw [origin, view z w]
  exact ((l.view_near reel good w hq).symm.act frame).relax sharpens

/-- An exponentially small number is a cost of the exponential scale. -/
theorem cost_exp_le {S x : ★ℝ} (hS : Huge S) (q : ℚ) (h : x ≤ sExp ((q : ★ℝ) * S)) :
    Cost (sExp S) q x := by
  have t := cost_rpow_rat hS.exp q
  rw [RealAPI.rpow_def_of_pos (RealAPI.exp_pos _), RealAPI.log_exp, mul_comm] at t
  exact t.of_le h

/-- An exponentially small number is in the small disc of every cost class below the subpowers
of the exponential scale. -/
theorem mist_of_le {p : ★ℝ → Prop} {S x : ★ℝ} (hS : Huge S)
    (hp : BoundLE p (Subpower (sExp S))) (q : ℚ) (hq : q < 0) (hx : 0 ≤ x)
    (h : x ≤ sExp ((q : ★ℝ) * S)) : Mist p x :=
  ((BoundLE.drop hS.exp (r := (q : ℝ)) (by exact_mod_cast hq)).trans hp.mist) hx
    (cost_exp_le hS q h)

/-- The field `deep` of `MovingInput` at depth `d = exp(-(c+3)k)`, for a small-disc class below
the subpowers of `exp k`: the cost class of the deep disk is `sharp k (c+3)` itself. -/
theorem deep_of_scale [Giant (swell k β)] (hk : Huge k) {X : Case I} {K : Type} [Field K]
    [CharZero K] {p : ★ℝ → Prop} [Alcove p] {σ : K →+* ★ℂ} (l : SmallDisc p σ)
    {Y : ModuleFlag K⸨X⸩ I} {u : GL I (★ℂ)} {F : ★ℂ → ModuleFlag (★ℂ) I} (good : Y.Good)
    (reel : l.d.DescendsToFractionField Y) (frame : Both p u)
    (origin : X.F = push u.val (l.view Y (wet_zero p)))
    (view : ∀ z (h : InSmallDisc p z), F z = push u.val (l.view Y h))
    (hp : BoundLE p (Subpower (sExp k))) :
    ∀ z, cnorm z ≤ sExp (-((c + 3 : ℕ) : ★ℝ) * k) →
      X.NearCases k β (c + 3) {X with F := F z} := by
  have : Giant k := ⟨hk⟩
  have : Giant (sExp k) := ⟨hk.exp⟩
  have : MulTo (sharp k (c + 3)) p (sharp k (c + 3)) := hp.mul_right
  have hq : ((-((c + 3 : ℕ) : ℚ) : ℚ) : ★ℝ) = -((c + 3 : ℕ) : ★ℝ) := by push_cast; ring
  have hq' : ((-((c + 3 : ℕ) : ℚ) : ℚ) : ℝ) = -((c + 3 : ℕ) : ℝ) := by push_cast; ring
  refine deep_of_view (q := sharp k (c + 3)) l good reel frame origin view
    (fun z hz => ⟨?_, ?_⟩) (fun _ _ h => h)
  · show Mist p (cnorm z)
    exact mist_of_le hk hp (-((c + 3 : ℕ) : ℚ)) (neg_neg_of_pos (Nat.cast_pos.mpr (by omega)))
      (ComplexAPI.cnorm_nonneg z) (by rw [hq]; exact hz)
  · show Cost (sExp k) (-((c + 3 : ℕ) : ℝ)) (cnorm z)
    rw [← hq']
    exact cost_exp_le hk _ (by rw [hq]; exact hz)

/-- The scale fields of `MovingInput` for the radii `R = exp(-4S/5)`, `r = exp(-S)` and
`d = exp(-(c+3)k)` with `S ≤ k`, for a small-disc class below the subpowers of `exp S`: the
large disk is in the small disc (`wet`), the class is `SmallDisc.Deep`, and `r, d ≤ R` (`rim`,
`inner`). -/
theorem scale_radii {p : ★ℝ → Prop} {S : ★ℝ} (hk : Huge k) (hS : Huge S) (hSk : S ≤ k)
    (hp : BoundLE p (Subpower (sExp S))) :
    Mist p (sExp (-4 * S / 5)) ∧ SmallDisc.Deep p ∧ sExp (-S) ≤ sExp (-4 * S / 5) ∧
      sExp (-((c + 3 : ℕ) : ★ℝ) * k) ≤ sExp (-4 * S / 5) := by
  have h45 : ((-4 / 5 : ℚ) : ★ℝ) * S = -4 * S / 5 := by push_cast; ring
  have h1 : ((-1 : ℚ) : ★ℝ) * S = -S := by push_cast; ring
  have hS0 := hS.nonneg
  have hk0 := hk.nonneg
  refine ⟨mist_of_le hS hp (-4 / 5) (by norm_num) (RealAPI.exp_pos _).le (by rw [h45]),
    ⟨sExp (-S), RealAPI.exp_pos _,
      mist_of_le hS hp (-1) (by norm_num) (RealAPI.exp_pos _).le (by rw [h1])⟩,
    RealAPI.exp_le_exp.mpr (by linarith), RealAPI.exp_le_exp.mpr ?_⟩
  have hc : (1 : ★ℝ) ≤ ((c + 3 : ℕ) : ★ℝ) := by exact_mod_cast (by omega : 1 ≤ c + 3)
  nlinarith

end Deep

/-- The disk of the moving input. `interpolate` gives a disk representative of the measurements
of the moving cases; the recast to `t` keeps it. On the circle, `circle` compares it with the
sample; on the deep centre, `deep` and `Measure.stable` compare it with the centre; at the
centre it represents the measurement of `X`, as does `m`. -/
theorem MovingInput.disk : ∀ᵂ M, ∀ [BandRules M] {k β a c}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B t R r d} {Θ : Type} {sample : ★ℂ → Θ → (B.line I).Register a}
    (D : MovingInput e X P B t R r d sample) (m : (B.line I).Register a),
    e.Rep m (untwist D.g (e.meter.run B X)) →
    ∃ y : (B.line I).Field a, y.WireDisk R ∧
      (∀ z, cnorm z ≤ R → (y z).Caps t) ∧
      (∀ z, cnorm z = r → ∀ θ, Near (sLog k) (y z) (sample z θ)) ∧
      (∀ z, cnorm z ≤ d → Near (sLog k) (y z) (y 0)) ∧
      Near (sLog k) (y 0) (m.shift (t.lo - rig.lo)) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B t R r d Θ sample D m hm
  have H := ‡OrientationData.interpolate e D.warm D.hc D.costs D.wide
    D.l D.good D.reel D.griff D.low D.scale D.frame D.rack D.origin D.wet D.view D.bounded
  obtain ⟨y, hy, rep⟩ := (RegisterModel.diskRep_recast (e := D.width)).mpr H
  dsimp only at rep
  have hzero : D.F 0 = X.F := (D.view _ (wet_zero _)).trans D.origin.symm
  have hr := rep 0 (by rw [ComplexAPI.cnorm_zero]; exact D.nonneg)
  rw [hzero] at hr
  have := e.giant
  have := e.meter.swell_giant
  refine ⟨y, hy, fun z hz => (rep z hz).caps, ?_, ?_, hr.near (hm.recast D.width)⟩
  · intro z hz θ
    obtain ⟨v, hv, near⟩ := D.circle z hz θ
    exact ((rep z (hz.le.trans D.rim)).near hv).trans near
  · intro z hz
    have hz' := rep z (hz.trans D.inner)
    have hn := D.deep z hz
    rw [← e.meter.stable D.wide.1 D.costs.good (D.costs.of_haze hn).good hn] at hz'
    exact hz'.near hr

/-- The transferred specializing disks of the moving input. With the cap `t = [0, T]`, the radii
`R ≥ exp(-4S/5)`, `r = exp(-S)` and `d ≥ exp(-C'k)`, one field gives `SpecAt` for every standard
positive accuracy and every transferred sample which the sample of the input contains on the
circle, so for all markings at once. Its value at the centre is within every standard multiple of
`√(log k)` of the recast representative `m`. -/
theorem MovingInput.spec : ∀ᵂ M, ∀ [BandRules M] {k β a c}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B t R r d} {Θ : Type} {sample : ★ℂ → Θ → (B.line I).Register a}
    (D : MovingInput e X P B t R r d sample) (m : (B.line I).Register a) {T S C' : ★ℝ},
    e.Rep m (untwist D.g (e.meter.run B X)) →
    t.lo = 0 → t.width = T → sExp (-4 * S / 5) ≤ R → r = sExp (-S) → sExp (-C' * k) ≤ d →
    ∃ y : (B.line I).Field a,
      (∀ (ε : ★ℝ) (sector : ★ (Set ℝ)) (smp : Samples a (B.line I)), 0 < st ε →
        (∀ (z : ★ℂ) (θ : ★ℝ), cnorm z = r → ☆(θ ∈ sector) → ∃ q, sample z q = smp.at z θ) →
        IsSpec T k S C' ε smp y sector) ∧
      ∀ ε : ★ℝ, 0 < st ε → rd (y 0) (m.shift (t.lo - rig.lo)) ≤ ε * sSqrt (sLog k) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B t R r d Θ sample D m T S C' hm hl hT hR hr hd
  obtain ⟨y, hy, caps, circ, deep, cen⟩ := ‡MovingInput.disk e D m hm
  have hpos : 0 < sSqrt (sLog k) := e.toRegisterModel.huge.sqrt.pos
  refine ⟨y, fun ε sector smp hε hsmp => ?_, fun ε hε => error_of_tiny cen hpos hε⟩
  refine ‡enter_spec smp t y hl hT hR hy caps ?_ ?_
  · intro z θ hz hθ
    obtain ⟨q, hq⟩ := hsmp z θ (hz.trans hr.symm) hθ
    rw [← hq]
    exact error_of_tiny (circ z (hz.trans hr.symm) q) hpos hε
  · intro z hz
    exact error_of_tiny (deep z (hz.trans hd)) hpos hε

/-- The representative `m` of `MovingInput.disk` for `g = 1`: the band of the probe on the same
grid, when the central case is near a case with the flags and markers of the probe. -/
theorem rep_probe_input (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I]
    [DecidableEq I] [Fintype I] {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
    (h : m.Generic β) (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I) (J : Band)
    {X Y : Case I} {Q : ℕ},
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
    Y.F = asFlt ℂ I F → Y.G = asFlt ℂ I G →
    Active.Markers k Y (fun j => st (asVec ℝ I w j)) → Y.Costs k Q →
    Valid k J → X.Good k → X.NearCases k β (c + 3) Y →
    m.toRegisterModel.Rep ((ProbeState.probeAt W P k β F G w).band J)
      (untwist 1 ((Active.measure m h).run J X)) := by
  eventually M =>
  intro _ _ I _ _ _ k β a c m h W F G w J X Y Q sound hF hG hw hYF hYG hm hc hJ hX hn
  rw [untwist_one, (Active.measure m h).stable hJ hX ⟨Q, hc⟩ hn]
  exact ‡(ProbeState.rep_probe P) I m h W F G w J sound hF hG hw hYF hYG hm (fun _ => rfl) hc

end

end SectionConjecture.LogBound.JointPlan.DiskCentre
