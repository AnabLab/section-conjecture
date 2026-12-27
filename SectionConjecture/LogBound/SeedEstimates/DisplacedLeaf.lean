import SectionConjecture.LogBound.JointPlan.Centres.MovingInput
import SectionConjecture.LogBound.SeedEstimates.CircleLocal
import SectionConjecture.LogBound.SeedEstimates.FamilyFrames
import OAI.AlgebraicGeometry.ZilberPink.Availability.PhaseBounds
import OAI.AlgebraicGeometry.ZilberPink.Availability.SmoothTensor
import OAI.AlgebraicGeometry.ZilberPink.Transport.RegularSamples
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.MovingCusp
import OAI.AlgebraicGeometry.ZilberPink.Availability.ExternalMatrices
import OAI.AlgebraicGeometry.ZilberPink.Availability.ExponentialCost
import OAI.AlgebraicGeometry.ZilberPink.Availability.RationalGauge

/-!
# Doubt 3: the leaf comparison at displaced complex centres

Addendum, the moving system (D1–D5), Propositions `prop:disks` and `prop:moving`, and Remark
`rem:beyond` (addendum 616–618): the comparison on the moving circle is uniform at the displaced
complex centres, which need not have small height or even be algebraic (doubt 3 of #3672,
section 3 of oai-miner's review on #2721).

Every estimate at an internal centre `p.y` of a standard compact window comes by transfer from
the standard estimates of OAI's `HodgeEstimate.Good` over the window; `Scale.Good` is not used.

* `phase_star`: the phase package of the issued seed state (`HodgeEstimate.note`) at every
  internal centre: regularity, polarization, the frame against the common gauge at the centre,
  the blur against the cusp spin of the leg flag, and the move of the turn.
* `surface_of_phase`, `near_of_phase`: the per-note `Scale.Surface` and the active blur at the
  precision `sharp k (c+3)`, which needs exactly the cusp exponent `C ≥ 2(c+3)` (`sharp_cusp`).
* `gauge_cost`, `spin_cost`: the costs of the common gauge at depth `C k` and of the cusp spin.
* `LeafComparison`, `disc_leaf_pinned`, `disc_leaf_displaced`: the paired seed
  `note(dir₁) ⊗ dual note(dir₂)` (weight zero, as in `Cert.measured`) through
  `CircleSeed.local_seed`, for every family of lifts, with analytic frames chosen once and pinned
  to the leg flags along the marked walk (`AnalyticFrame.of_legFrame_flag_family`), for internal
  directions.
* `AnalyticMovingInput`: `MovingInput` with an analytic frame of the moving flag in place of the
  small disc, with the same `disk` and `spec`; `MovingInput.toAnalytic` gives the algebraic case.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.Displaced

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register Lengths
open FlagInterpolation hiding ht Maps
open JointPlan.DiskCentre

section
variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ℝ} {a : ★ Arena} {c : ℕ} {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]

/-- `MovingInput` with an analytic frame of the moving flag in place of the algebraic small
disc (no field of coefficients, so the centre need not be algebraic). -/
structure AnalyticMovingInput (e : OrientationData k β a c) (X : Case I)
    (P : ℕ) (B : Band) (t : Temp) (R r d : ★ℝ) {Θ : Type}
    (sample : ★ℂ → Θ → (B.line I).Register a) where
  warm : OrientationData.ComesFromEngine a
  hc : 1 ≤ c
  costs : X.Costs k P
  wide : Wide k (OrientationData.margin P) B
  width : rig.width = t.width
  p : ★ℝ → Prop
  [alc : Alcove p]
  A : AnalyticFrame p I
  low : BoundLE Limited p
  scale : Holds p k
  rack : Both p X.rack
  origin : X.F = A.F 0
  nonneg : 0 ≤ R
  wet : Mist p R
  g : GL I (★ℚ_[2])
  bounded : Both Limited g
  rim : r ≤ R
  inner : d ≤ R
  deep : ∀ z, cnorm z ≤ d → X.NearCases k β (c+3) {X with F := A.F z}
  circle : ∀ z, cnorm z = r → ∀ θ, ∃ v,
    (e.toRegisterModel.recast t width).Rep v
      (untwist g (e.meter.run B {X with F := A.F z})) ∧ Near (sLog k) v (sample z θ)

end

attribute [instance] AnalyticMovingInput.alc

/-- `MovingInput.disk` for the analytic input: `AnalyticFrame.interpolate` in place of
`OrientationData.interpolate`, otherwise the same proof. -/
theorem AnalyticMovingInput.disk : ∀ᵂ M, ∀ [BandRules M] {k β a c}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B t R r d} {Θ : Type} {sample : ★ℂ → Θ → (B.line I).Register a}
    (D : AnalyticMovingInput e X P B t R r d sample) (m : (B.line I).Register a),
    e.Rep m (untwist D.g (e.meter.run B X)) →
    ∃ y : (B.line I).Field a, y.WireDisk R ∧
      (∀ z, cnorm z ≤ R → (y z).Caps t) ∧
      (∀ z, cnorm z = r → ∀ θ, Near (sLog k) (y z) (sample z θ)) ∧
      (∀ z, cnorm z ≤ d → Near (sLog k) (y z) (y 0)) ∧
      Near (sLog k) (y 0) (m.shift (t.lo - rig.lo)) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B t R r d Θ sample D m hm
  have H := ‡AnalyticFrame.interpolate e D.warm D.hc D.costs D.wide D.A D.low D.scale D.rack
    D.origin D.wet D.bounded
  obtain ⟨y, hy, rep⟩ := (RegisterModel.diskRep_recast (e := D.width)).mpr H
  dsimp only at rep
  have hzero : D.A.F 0 = X.F := D.origin.symm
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

/-- `MovingInput.spec` for the analytic input (same proof). -/
theorem AnalyticMovingInput.spec : ∀ᵂ M, ∀ [BandRules M] {k β a c}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B t R r d} {Θ : Type} {sample : ★ℂ → Θ → (B.line I).Register a}
    (D : AnalyticMovingInput e X P B t R r d sample) (m : (B.line I).Register a) {T S C' : ★ℝ},
    e.Rep m (untwist D.g (e.meter.run B X)) →
    t.lo = 0 → t.width = T → sExp (-4 * S / 5) ≤ R → r = sExp (-S) → sExp (-C' * k) ≤ d →
    ∃ y : (B.line I).Field a,
      (∀ (ε : ★ℝ) (sector : ★ (Set ℝ)) (smp : Samples a (B.line I)), 0 < st ε →
        (∀ (z : ★ℂ) (θ : ★ℝ), cnorm z = r → ☆(θ ∈ sector) → ∃ q, sample z q = smp.at z θ) →
        IsSpec T k S C' ε smp y sector) ∧
      ∀ ε : ★ℝ, 0 < st ε → rd (y 0) (m.shift (t.lo - rig.lo)) ≤ ε * sSqrt (sLog k) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B t R r d Θ sample D m T S C' hm hl hT hR hr hd
  obtain ⟨y, hy, caps, circ, deep, cen⟩ := ‡AnalyticMovingInput.disk e D m hm
  have hpos : 0 < sSqrt (sLog k) := e.toRegisterModel.huge.sqrt.pos
  refine ⟨y, fun ε sector smp hε hsmp => ?_, fun ε hε => error_of_tiny cen hpos hε⟩
  refine ‡enter_spec smp t y hl hT hR hy caps ?_ ?_
  · intro z θ hz hθ
    obtain ⟨q, hq⟩ := hsmp z θ (hz.trans hr.symm) hθ
    rw [← hq]
    exact error_of_tiny (circ z (hz.trans hr.symm) q) hpos hε
  · intro z hz
    exact error_of_tiny (deep z (hz.trans hd)) hpos hε

/-- The algebraic input is a special case (`AnalyticFrame.exists_of_smallDisc`): on the disk of
radius `R` the analytic frame has the same moving flag. -/
theorem MovingInput.toAnalytic : ∀ᵂ M, ∀ [BandRules M] {k β a c}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B t R r d} {Θ : Type} {sample : ★ℂ → Θ → (B.line I).Register a},
    MovingInput e X P B t R r d sample → Nonempty (AnalyticMovingInput e X P B t R r d sample) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B t R r d Θ sample D
  obtain ⟨A, hA⟩ := ‡AnalyticFrame.exists_of_smallDisc D.l D.good D.reel D.griff D.frame
  have wet {z : ★ℂ} (hz : cnorm z ≤ R) : InSmallDisc D.p z := D.wet.mono hz
  have same {z : ★ℂ} (hz : cnorm z ≤ R) : D.F z = A.F z :=
    (D.view z (wet hz)).trans (hA z _).symm
  exact ⟨{
    warm := D.warm, hc := D.hc, costs := D.costs, wide := D.wide, width := D.width
    p := D.p, A := A, low := D.low, scale := D.scale, rack := D.rack
    origin := D.origin.trans (hA 0 (wet_zero _)).symm, nonneg := D.nonneg, wet := D.wet
    g := D.g, bounded := D.bounded, rim := D.rim, inner := D.inner
    deep := fun z hz => by rw [← same (hz.trans D.inner)]; exact D.deep z hz
    circle := fun z hz θ => by rw [← same (hz.le.trans D.rim)]; exact D.circle z hz θ }⟩

open Classical in
/-- The issued seed state of the leaf at the displaced point `walk p.y a s`, cusp phase `τ`
and turn `j` (OAI `HodgeEstimate.note`), indexed by every finite index `N` so that it can be
evaluated at the internal index `ixOf (Fin m)` (whose type is `Fin ↑m`, not `Fin m`). -/
def noteAt [Tangent.Current] {m : ℕ} (X₀ : Availability.HodgeEstimate (Fin m))
    (p : EmbeddingReturn X₀.B.D) (dir : X₀.ι → ℂ) (s τ : ℂ) (j : ℤ) (N : FI) :
    Transport.Smooth N.α :=
  if h : N = FI.of (Fin m) then h ▸ X₀.note p dir s τ j else
    ⟨fun _ => ⊤, ⟨1, Matrix.isHermitian_one, isUnit_one, 0⟩, 1⟩

section Standard
open scoped Matrix.Norms.Elementwise
local instance : HodgeMetric.Rules := HodgeMetric.rules
variable [Tangent.Current] {n : Type} [Fintype n] [DecidableEq n]
  {X : Availability.HodgeEstimate n} {d : ℕ}

/-- OAI's private `HodgeEstimate.Good.receipt` (Availability/PhaseBounds.lean:36), restated: the
issued seed state `note` at a ready centre is a phase estimate (hit, polarization, frame bound
against the gauge at the centre, blur). Nothing is assumed about the centre beyond `Ready`. -/
theorem receipt (h : X.Good d) {p : EmbeddingReturn X.B.D} {u : ℝ} (r : X.Ready p.y u)
    {a : X.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) {s : ℂ} (hs : ‖s‖ < Real.exp (-(X.K * u)))
    {t : ℝ} {τ : ℂ} (ht : X.K * u ≤ t) (hq : ‖Puiseux.q τ‖ = Real.exp (-t)) (hz : |τ.re| ≤ 1)
    (m : ℤ) : X.PhaseEstimate p a t s τ m (X.note p a s τ m) := by
  obtain ⟨hit, c, blur⟩ := h.note r ha hs ht hq hz m
  have b : (X.note p a s τ m).B.Antipodal X.V.w (X.note p a s τ m).F :=
    h.periodVariation.vine_anti _
  obtain ⟨_, _, g⟩ :=
    OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive b.1
  refine ⟨hit, rfl, rfl, b, ?_, ⟨g.isUnit.unit, ⟨_, g⟩, c _ _ g⟩, blur⟩
  rw [HodgeMetric.both, GeneralLinearGroup.coe_inv]
  exact h.cuspEstimate.polar

/-- The issued seed state is regular when its direction comes from the embedding: positivity
from the period variation and integrality of the transport of the hit. -/
theorem note_regular (h : X.Good d) {p : EmbeddingReturn X.B.D} {u : ℝ} (r : X.Ready p.y u)
    {a : X.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) {s : ℂ} (hs : ‖s‖ < Real.exp (-(X.K * u)))
    {t : ℝ} {τ : ℂ} (ht : X.K * u ≤ t) (hq : ‖Puiseux.q τ‖ = Real.exp (-t)) (hz : |τ.re| ≤ 1)
    (m : ℤ) {a₀ : X.ι → ℂ} (h₀ : p.φ ∘ a₀ = a) : (X.note p a s τ m).Regular := by
  obtain ⟨f, hf⟩ := (receipt h r ha hs ht hq hz m).hit a₀ h₀
  rw [hf]
  exact ⟨(h.periodVariation.vine_anti _).1, h.periodVariation.integral _ _ _⟩

/-- Along a walk from a ready centre, the limiting Hodge flag is the flag of the adapted frame
`legFrame` with the degrees `X.e` (`HodgeEstimate.Good.dance`). -/
theorem hodge_legFrame (h : X.Good d) {y : X.B.D.Mark} {u : ℝ} (r : X.Ready y u)
    {a : X.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) {s : ℂ} (hs : ‖s‖ < Real.exp (-(X.K * u))) :
    (X.c.fiber (X.walk y a s)).F = push (legFrame X y a s) (std X.e) := by
  rw [(h.dance r ha hs).eq, ← push_mul, legFrame, HodgeEstimate.travel, Units.val_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mul]

end Standard

section Bridge
variable [Tangent.Current]

omit [Tangent.Current] in
/-- The internal numbered index of `Fin m` is the standard `FI.of (Fin m)`. -/
theorem ixOf_fin_star (m : ℕ) : ∀ᵂ M, ∀ [IndexWorld M], ☆(⬡(ixOf (Fin m)) = FI.of (Fin m)) := by
  eventually M =>
  intro _
  have hm := ‡(natCast_star m)
  show ☆(⬡(Ix.number (m : ★ℕ)) = FI.of (Fin m))
  unfold Ix.number
  lin_transfer [hm]
  intros
  subst_vars
  rfl

end Bridge

section Indexed
variable [Tangent.Current]
open scoped Matrix.Norms.Elementwise

open Classical in
/-- A standard object on `Fin m`, read at every finite index (a default elsewhere), so that it can
be evaluated at the internal index `ixOf (Fin m)`. -/
def atIx {T : FI → Type} (dflt : ∀ N, T N) {m : ℕ} (x : T (FI.of (Fin m))) (N : FI) : T N :=
  if h : N = FI.of (Fin m) then cast (congrArg T h.symm) x else dflt N

omit [Tangent.Current] in
/-- `atIx` at `Fin m` is the given object. -/
@[simp] theorem atIx_self {T : FI → Type} (dflt : ∀ N, T N) {m : ℕ} (x : T (FI.of (Fin m))) :
    atIx dflt x (FI.of (Fin m)) = x := by
  simp [atIx]

/-- `noteAt` at `Fin m` is the issued seed state. -/
@[simp] theorem noteAt_self {m : ℕ} (X₀ : Availability.HodgeEstimate (Fin m))
    (p : EmbeddingReturn X₀.B.D) (dir : X₀.ι → ℂ) (s τ : ℂ) (j : ℤ) :
    noteAt X₀ p dir s τ j (FI.of (Fin m)) = X₀.note p dir s τ j := by
  simp [noteAt]

variable {m : ℕ} (X₀ : Availability.HodgeEstimate (Fin m))

/-- The metric gauge at the centre `y` and cusp depth `t`, at every finite index. -/
def gaugeN (y : X₀.B.D.Mark) (t : ℝ) : ∀ N : FI, GL N.α ℝ :=
  atIx (T := fun N => GL N.α ℝ) (fun _ => 1) (X₀.gaugeAt y t)

/-- The cusp spin of the lift at the phase `τ`, at every finite index. -/
def spinN (p : EmbeddingReturn X₀.B.D) (τ : ℂ) : ∀ N : FI, GL N.α ℂ :=
  atIx (T := fun N => GL N.α ℂ) (fun _ => 1) ((X₀.shot p).spin τ)

/-- The dyadic move of the turn `j`, at every finite index. -/
def moveN (p : EmbeddingReturn X₀.B.D) (j : ℤ) : ∀ N : FI, GL N.α ℚ_[2] :=
  atIx (T := fun N => GL N.α ℚ_[2]) (fun _ => 1) ((X₀.shot p).move j)

/-- The limiting Hodge flag along the walk, as the flag of the adapted frame `legFrame`, at every
finite index. -/
def legFlagN (y : X₀.B.D.Mark) (a : X₀.ι → ℂ) (s : ℂ) : ∀ N : FI, ModuleFlag ℂ N.α :=
  atIx (T := fun N => ModuleFlag ℂ N.α) (fun _ => std fun _ => 0)
    (push (legFrame X₀ y a s) (std X₀.e))

/-- What OAI's phase estimate gives for the issued seed state, with every object read at the
finite index `N`: regularity, polarization, the frame bound against the common gauge at the
centre, the blur against the cusp spin of the leg flag, and the dyadic move. -/
structure PhaseAt (d₀ : ℕ) (p : EmbeddingReturn X₀.B.D) (dir : X₀.ι → ℂ) (t : ℝ) (s τ : ℂ)
    (j : ℤ) (N : FI) : Prop where
  regular : (noteAt X₀ p dir s τ j N).Regular
  anti : (noteAt X₀ p dir s τ j N).B.Antipodal X₀.V.w (noteAt X₀ p dir s τ j N).F
  polar : HodgeMetric.both (noteAt X₀ p dir s τ j N).B.isUnit.unit ≤ X₀.K
  bound : (noteAt X₀ p dir s τ j N).B.L ≤ d₀
  frame : ∃ g : GL N.α ℂ, (∃ e, IteratedPeriods.PolarizedFlagFrame (noteAt X₀ p dir s τ j N).B
      (noteAt X₀ p dir s τ j N).F e g.val) ∧
    HodgeMetric.both ((GeneralLinearGroup.map (algebraMap ℝ ℂ) (gaugeN X₀ p.y t N))⁻¹ * g) ≤ X₀.K
  blur : ∃ g : GL N.α ℂ, ‖g.val - 1‖ ≤ Real.exp (-t / 2) ∧
    (noteAt X₀ p dir s τ j N).F = push g.val (push (spinN X₀ p τ N).val (legFlagN X₀ p.y dir s N))
  move : (noteAt X₀ p dir s τ j N).m = moveN X₀ p j N

local instance : HodgeMetric.Rules := HodgeMetric.rules

variable {X₀} {d₀ : ℕ}

/-- The phase package at the standard index `Fin m`, at any centre of a ready window. -/
theorem phase_at (h : X₀.Good d₀) {W : Set X₀.B.D.Mark} {u : ℝ} (hr : ∀ y ∈ W, X₀.Ready y u)
    {dir : X₀.ι → ℂ} (ha : ‖dir‖ ≤ Real.exp u) {p : EmbeddingReturn X₀.B.D} {s τ : ℂ} {j : ℤ}
    {t : ℝ} (hp : p.y ∈ W) (hs : ‖s‖ < Real.exp (-(X₀.K * u))) (ht : X₀.K * u ≤ t)
    (hq : ‖Puiseux.q τ‖ = Real.exp (-t)) (hz : |τ.re| ≤ 1) (h₀ : ∃ a₀, p.φ ∘ a₀ = dir) :
    PhaseAt X₀ d₀ p dir t s τ j (FI.of (Fin m)) := by
  have r := hr _ hp
  obtain ⟨a₀, e₀⟩ := h₀
  have E := receipt h r ha hs ht hq hz j
  obtain ⟨g, hg, hF⟩ := E.blur
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [noteAt_self, gaugeN, spinN, legFlagN, moveN, atIx_self]
  · exact note_regular h r ha hs ht hq hz j e₀
  · exact E.anti
  · exact E.polar
  · exact E.bound ▸ h.L_le
  · exact E.frame
  · exact ⟨g, hg, by rw [hF, HodgeEstimate.hodge, hodge_legFrame h r ha hs]⟩
  · exact E.move.symm

/-- The phase package at the internal index `ixOf (Fin m)`, at every internal centre of the
window: the transfer of `phase_at`. -/
theorem phase_star (h : X₀.Good d₀) {W : Set X₀.B.D.Mark} {u : ℝ}
    (hr : ∀ y ∈ W, X₀.Ready y u) :
    ∀ᵂ M, ∀ [IndexWorld M] (dir : ★(X₀.ι → ℂ)) (p : ★(EmbeddingReturn X₀.B.D)) (s τ : ★ℂ)
      (j : ★ℤ) (t : ★ℝ), ☆(‖⬡dir‖ ≤ Real.exp u) →
      ☆((⬡p).y ∈ W) → ☆(‖⬡s‖ < Real.exp (-(X₀.K * u))) → ☆((X₀.K : ℝ) * u ≤ ⬡t) →
      ☆(‖Puiseux.q ⬡τ‖ = Real.exp (-⬡t)) → ☆(|(⬡τ).re| ≤ 1) → ☆(∃ a₀, (⬡p).φ ∘ a₀ = ⬡dir) →
      ☆(PhaseAt X₀ d₀ ⬡p ⬡dir ⬡t ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m))) := by
  eventually M =>
  intro _ dir p s τ j t ha hp hs ht hq hz h₀
  have hm := ‡(natCast_star m)
  show ☆(PhaseAt X₀ d₀ ⬡p ⬡dir ⬡t ⬡s ⬡τ ⬡j ⬡(Ix.number (m : ★ℕ)))
  unfold Ix.number
  lin_transfer [hm, ha, hp, hs, ht, hq, hz, h₀]
  intros
  simp only [Nat.cast_id] at *
  subst_vars
  exact phase_at h hr ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›

end Indexed

section Surfaces
variable [Tangent.Current]
open Scale

/-- The issued seed state at an internal centre is a `Surface` at its actual weight, with the
common gauge at the centre and cusp depth `t` (`Cert.gloss` without `Scale.Good`: only `S.k`
enters, through `dust = Subpower S.k`). -/
theorem surface_of_phase {m : ℕ} (X₀ : Availability.HodgeEstimate (Fin m)) (d₀ : ℕ) :
    ∀ᵂ M, ∀ [TwoAdic M] [IndexWorld M] (S : Scale) [Giant S.k] (dir : ★(X₀.ι → ℂ))
      (p : ★(EmbeddingReturn X₀.B.D)) (t : ★ℝ) (s τ : ★ℂ) (j : ★ℤ),
      ☆(PhaseAt X₀ d₀ ⬡p ⬡dir ⬡t ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m))) →
      S.Surface (i := Fin m) ☆(noteAt X₀ ⬡p ⬡dir ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m))) ☆X₀.V.w d₀
        (asGL ℝ (Fin m) ✧(gaugeN X₀ (⬡p).y ⬡t ⬡(ixOf (Fin m))))
        (sailMove ☆(noteAt X₀ ⬡p ⬡dir ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m))))
        (sailFlag ☆(noteAt X₀ ⬡p ⬡dir ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m)))) := by
  eventually M =>
  intro _ _ S hk dir p t s τ j r
  have price := ‡(limited_fixed (X₀.K : ℝ))
  refine ⟨⟨?_, ?_, ?_⟩, ?_, rfl, rfl⟩
  · transfer [r]; exact r.anti
  · apply ‡(asGL_bound ℂ) readsComplex price
    transfer [r]; exact r.polar
  · obtain ⟨g, b, c⟩ : ∃ g : iGL ℂ (Fin m),
        carriesFrame ☆(noteAt X₀ ⬡p ⬡dir ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m))) g ∧
        ☆(HodgeMetric.both ((GeneralLinearGroup.map (algebraMap ℝ ℂ)
          (gaugeN X₀ (⬡p).y ⬡t ⬡(ixOf (Fin m))))⁻¹ * ⬡g)) ≤ ☆(X₀.K : ℝ) := by
      transfer [r]; exact r.frame
    refine ⟨g, b, ?_⟩
    unfold GaugeClose cxGL cxMap
    lin_simp
    apply ‡(asGL_bound ℂ) readsComplex (price.subpower hk.huge)
    transfer [c]
    exact c
  · have hd := ‡(natCast_star d₀)
    lin_transfer [r, hd]
    intros
    simp only [Nat.cast_id] at *
    subst_vars
    exact (‹PhaseAt _ _ _ _ _ _ _ _ _›).bound

end Surfaces

section Blur
variable [Tangent.Current]
open Scale
open scoped Matrix.Norms.Elementwise

omit [Tangent.Current] in
/-- **The precision condition.** With cusp depth `t = C k`, the blur `exp(-t/2)` of `note` has
the active precision `sharp k (c+3)` exactly when `C ≥ 2(c+3)`. -/
theorem sharp_cusp [M : World] [Arith M] {k C : ★ℝ} {c : ℕ} (hk : 0 ≤ k)
    (hC : 2 * ((c + 3 : ℕ) : ★ℝ) ≤ C) : sharp k (c + 3) (sExp (-(C * k) / 2)) := by
  intro q hq
  rw [RealAPI.rpow_def_of_pos (RealAPI.exp_pos _), RealAPI.log_exp, RealAPI.exp_le_exp]
  have hq' : -((c + 3 : ℕ) : ★ℝ) < (q : ★ℝ) := by
    have h : -((c + 3 : ℕ) : ℚ) < q := by exact_mod_cast hq
    exact_mod_cast h
  have h1 : k * (-((c + 3 : ℕ) : ★ℝ)) ≤ k * q := mul_le_mul_of_nonneg_left hq'.le hk
  have h2 : (2 * ((c + 3 : ℕ) : ★ℝ)) * k ≤ C * k := mul_le_mul_of_nonneg_right hC hk
  linarith

/-- The blur of the issued seed state against the cusp spin of the leg flag, at the active
precision: the flag of the state is `sharp k (c+3)`-near the spun leg flag (`Cert.blur` without
`Scale.Good`). -/
theorem near_of_phase {m : ℕ} (X₀ : Availability.HodgeEstimate (Fin m)) (d₀ : ℕ) :
    ∀ᵂ M, ∀ [TwoAdic M] [IndexWorld M] {k : ★ℝ} [Giant k] (c : ℕ) {C : ★ℝ}
      (dir : ★(X₀.ι → ℂ)) (p : ★(EmbeddingReturn X₀.B.D)) (s τ : ★ℂ) (j : ★ℤ),
      ☆(PhaseAt X₀ d₀ ⬡p ⬡dir ⬡(C * k) ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m))) →
      2 * ((c + 3 : ℕ) : ★ℝ) ≤ C →
      NearFlags (sharp k (c + 3))
        (push (asGL ℂ (Fin m) ✧(spinN X₀ ⬡p ⬡τ ⬡(ixOf (Fin m)))).val
          (asFlt ℂ (Fin m) ✧(legFlagN X₀ (⬡p).y ⬡dir ⬡s ⬡(ixOf (Fin m)))))
        (sailFlag ☆(noteAt X₀ ⬡p ⬡dir ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m)))) := by
  eventually M =>
  intro _ _ k hk c C dir p s τ j r hC
  have hu : Huge (sExp k) := hk.huge.exp
  have : Giant (sExp k) := ⟨hu⟩
  obtain ⟨g, b, e⟩ : ∃ g : iGL ℂ (Fin m), ☆‖(⬡g).val - 1‖ ≤ sExp (-(C * k) / 2) ∧
      ☆((noteAt X₀ ⬡p ⬡dir ⬡s ⬡τ ⬡j ⬡(ixOf (Fin m))).F = push (⬡g).val
        (push (spinN X₀ ⬡p ⬡τ ⬡(ixOf (Fin m))).val
          (legFlagN X₀ (⬡p).y ⬡dir ⬡s ⬡(ixOf (Fin m))))) := by
    transfer [r]; exact r.blur
  refine ⟨asGL ℂ (Fin m) g, ?_, ?_⟩
  · apply Pert.of_mist _ (BoundLE.drop hu (neg_neg_of_pos (by positivity) :
      -((c + 3 : ℕ) : ℝ) < 0))
    lin_simp
    apply ‡(asMat_bound ℂ) readsComplex (sharp_cusp hk.huge.pos.le hC)
    transfer [b]
    exact b
  · funext i
    unfold sailFlag
    lin_transfer [e]
    exact fun q => congrFun q.symm _

end Blur

section Costs
variable [Tangent.Current]
open Scale
open FlagGeneration.GrowthBounds (HeightBound)
open scoped Matrix.Norms.Elementwise

variable {m : ℕ} (X₀ : Availability.HodgeEstimate (Fin m))

/-- The rational cusp nilpotent at a finite index (zero away from `Fin m`). -/
noncomputable def nilN : ∀ N : FI, Matrix N.α N.α ℚ :=
  atIx (T := fun N => Matrix N.α N.α ℚ) (fun _ => 0) X₀.c.N

variable {X₀} {d₀ : ℕ}

/-- The common gauge at a centre of a ready window, at cusp depth `t ≥ K u`, has size at most
`t ^ d₀` (`CuspEstimate.gauge_bound`). -/
theorem gauge_at (h : X₀.Good d₀) {W : Set X₀.B.D.Mark} {u : ℝ} (hr : ∀ y ∈ W, X₀.Ready y u)
    {y : X₀.B.D.Mark} (hy : y ∈ W) {t : ℝ} (ht : X₀.K * u ≤ t) :
    HodgeMetric.both (gaugeN X₀ y t (FI.of (Fin m))) ≤ t ^ d₀ := by
  have r := hr y hy
  have hK : (2 : ℝ) ≤ X₀.K := by exact_mod_cast h.cuspEstimate.ge
  have h1 : 1 ≤ t := by nlinarith [r.one_le]
  simp only [gaugeN, atIx_self]
  exact (h.cuspEstimate.gauge_bound y r.mem u t r.one_le r.bulk ht).trans
    (pow_le_pow_right₀ h1 h.K_le)

/-- **Gauge cost at displaced centres.** At every internal centre of a ready window, the common
gauge at cusp depth `C k` (`C` limited, `C ≥ 1`) has cost `k ^ d₀` in both directions. -/
theorem gauge_cost (h : X₀.Good d₀) {W : Set X₀.B.D.Mark} {u : ℝ}
    (hr : ∀ y ∈ W, X₀.Ready y u) :
    ∀ᵂ M, ∀ [IndexWorld M] {k : ★ℝ} [Giant k] {C : ★ℝ}, Limited C → 1 ≤ C →
      ∀ p : ★(EmbeddingReturn X₀.B.D), ☆((⬡p).y ∈ W) →
      Both (Cost k d₀) (asGL ℝ (Fin m) ✧(gaugeN X₀ (⬡p).y ⬡(C * k) ⬡(ixOf (Fin m)))) := by
  eventually M =>
  intro _ k _ C hC hC1 y hy
  have hk : Huge k := Giant.huge
  have hCk : Huge (C * k) := fun n => (hk n).trans_le (le_mul_of_one_le_left hk.nonneg hC1)
  have c1 : Cost k 1 (C * k) := by
    simpa using (hC.subpower hk).cost.mul hk.cost (zero_le_one.trans hC1) hk
  have a : Cost k d₀ ((C * k) ^ d₀) := by simpa using c1.pow hCk.nonneg d₀ hk
  apply ‡(asGL_bound ℝ) ‡readsReal a
  obtain ⟨n, hn⟩ := ‡(limited_fixed ((X₀.K : ℝ) * u))
  have ht : ☆((X₀.K : ℝ) * u) ≤ C * k := (le_abs_self _).trans (hn.trans (hCk n).le)
  have hN := ‡(ixOf_fin_star m)
  have hm := ‡(natCast_star m)
  have hd := ‡(natCast_star d₀)
  lin_transfer [hN, hm, hd, hy, ht]
  intros
  simp only [Nat.cast_id] at *
  subst_vars
  exact gauge_at h hr ‹_› ‹_›

omit [Tangent.Current] in
/-- The cusp parameter is polynomially bounded by the cusp depth. -/
theorem tau_norm {τ : ℂ} {t : ℝ} (ht : 0 ≤ t) (hq : ‖Puiseux.q τ‖ = Real.exp (-t))
    (hz : |τ.re| ≤ 1) : ‖τ‖ ≤ 1 + t := by
  rw [Puiseux.q, Complex.norm_exp, Real.exp_eq_exp] at hq
  have him : 2 * Real.pi * τ.im = t := by
    simp [Complex.mul_re, Complex.mul_im] at hq
    linarith
  have hpi := Real.pi_gt_three
  have h0 : 0 ≤ τ.im := by nlinarith
  have hle : |τ.im| ≤ t := by rw [abs_of_nonneg h0]; nlinarith
  exact (Complex.norm_le_abs_re_add_abs_im τ).trans (add_le_add hz hle)

/-- The spin is the exponential of the cusp nilpotent, at every finite index. -/
theorem spinN_eq (p : EmbeddingReturn X₀.B.D) (τ : ℂ) (N : FI) :
    spinN X₀ p τ N = nilExp (τ • (nilN X₀ N).map (algebraMap ℚ ℂ)) := by
  unfold spinN nilN atIx
  split_ifs with hN
  · subst hN
    rfl
  · simp [nilExp_zero]

/-- The cusp nilpotent stays nilpotent at every finite index. -/
theorem nilN_nil (τ : ℂ) (N : FI) : IsNilpotent (τ • (nilN X₀ N).map (algebraMap ℚ ℂ)) := by
  unfold nilN atIx
  split_ifs with hN
  · subst hN
    exact (X₀.c.nil.map (algebraMap ℚ ℂ).mapMatrix).smul τ
  · simp

/-- **Spin cost at displaced centres.** For a polynomially bounded cusp parameter, the cusp spin
has polynomial cost in both directions (`Cert.spin` without `Scale.Good`). -/
theorem spin_cost (h : X₀.Good d₀) :
    ∀ᵂ M, ∀ [IndexWorld M] {k : ★ℝ} [Giant k] (p : ★(EmbeddingReturn X₀.B.D)) (τ : ★ℂ),
      Holds (Poly k) τ → Both (Poly k) (asGL ℂ (Fin m) ✧(spinN X₀ ⬡p ⬡τ ⬡(ixOf (Fin m)))) := by
  eventually M =>
  intro _ k _ p τ t
  have hm := ‡(natCast_star m)
  have hd := ‡(natCast_star d₀)
  obtain ⟨B, e⟩ := ‡price_mat (Fin m) (Fin m) ✧(nilN X₀ ⬡(ixOf (Fin m)))
    (standard_natCast d₀) (by
      have hN := ‡(ixOf_fin_star m)
      lin_transfer [hN, hm, hd]
      intros
      simp only [Nat.cast_id] at *
      subst_vars
      simp only [nilN, atIx_self]
      exact HeightBound.extend h.cuspEstimate.light le_rfl h.K_le)
  let A : iMat ℂ (Fin m) (Fin m) := ✧(⬡τ • (nilN X₀ ⬡(ixOf (Fin m))).map (algebraMap ℚ ℂ))
  have eq : asMat ℂ (Fin m) (Fin m) A = τ • B.map (Rat.castHom (★ℂ)) := by
    have cast : Rat.castHom (★ℂ) = (algebraMap (★ℚ) (★ℂ)).comp (Rat.castHom _) :=
      Subsingleton.elim ..
    rw [cast, RingHom.coe_comp, ← Matrix.map_map, ← e]
    lin_transfer +zeta
    rfl
  have g := ‡nilExp_cost (p := Poly k) (Fin m) A
    (by transfer +zeta; exact nilN_nil _ _) (by rw [eq]; exact (max_rat (p := Poly k) _).smul t)
  convert g using 1
  apply congrArg (asGL ℂ _)
  transfer +zeta
  exact spinN_eq _ _ _

end Costs

section LegFlag
variable [Tangent.Current]

/-- The internal flag of #3076's leg frame (`AnalyticFrame.of_legFrame_flag` with the identity
numbering) is the leg flag `legFlagN` at the internal index `ixOf (Fin m)`. -/
theorem legFlag_star {m : ℕ} (X₀ : Availability.HodgeEstimate (Fin m)) (dir : X₀.ι → ℂ) :
    ∀ᵂ M, ∀ [IndexWorld M] (p : ★(EmbeddingReturn X₀.B.D)) (z : ★ℂ),
      asFlt ℂ (Fin m) ✧(FlagInterpolation.push
          (⬡(famGerm (fun y s => (legFrame X₀ y dir s).submatrix (Equiv.refl (Fin m)).symm
            (Equiv.refl (Fin m)).symm) ☆((⬡p).y)) z)
          (FlagInterpolation.std fun i => natDegrees (X₀.e ∘ (Equiv.refl (Fin m)).symm)
            (Fin.val i))) =
        asFlt ℂ (Fin m) ✧(legFlagN X₀ (⬡p).y dir ⬡z ⬡(ixOf (Fin m))) := by
  eventually M =>
  intro _ p z
  congr 1
  have hm := ‡(natCast_star m)
  unfold famGerm
  show _ = ☆(legFlagN X₀ (⬡p).y dir ⬡z ⬡(Ix.number (m : ★ℕ)))
  unfold Ix.number
  lin_transfer [hm]
  intros
  simp only [Nat.cast_id] at *
  subst_vars
  simp only [legFlagN, atIx_self, Equiv.refl_symm]
  congr 1
  · exact of_natEntries (fun y s => legFrame X₀ y dir s) _ _
  · funext i
    simp [natDegrees]

/-- The internal flag of the leg frame of `AnalyticFrame.of_legFrame_flag_family` (#3721) at the
pair `(p.y, dir)`, for an internal direction, is the leg flag `legFlagN` at the internal index. -/
theorem legFlag_pair_star {m : ℕ} (X₀ : Availability.HodgeEstimate (Fin m)) :
    ∀ᵂ M, ∀ [IndexWorld M] (p : ★(EmbeddingReturn X₀.B.D)) (dir : ★(X₀.ι → ℂ)) (z : ★ℂ),
      asFlt ℂ (Fin m) ✧(FlagInterpolation.push
          (⬡(famGerm (fun x s => (legFrame X₀ (Prod.fst x) (Prod.snd x) s).submatrix
            (Equiv.refl (Fin m)).symm (Equiv.refl (Fin m)).symm) ☆(((⬡p).y, ⬡dir))) z)
          (FlagInterpolation.std fun i => natDegrees (X₀.e ∘ (Equiv.refl (Fin m)).symm)
            (Fin.val i))) =
        asFlt ℂ (Fin m) ✧(legFlagN X₀ (⬡p).y ⬡dir ⬡z ⬡(ixOf (Fin m))) := by
  eventually M =>
  intro _ p dir z
  congr 1
  have hm := ‡(natCast_star m)
  unfold famGerm
  show _ = ☆(legFlagN X₀ (⬡p).y ⬡dir ⬡z ⬡(Ix.number (m : ★ℕ)))
  unfold Ix.number
  lin_transfer [hm]
  intros
  simp only [Nat.cast_id] at *
  subst_vars
  simp only [legFlagN, atIx_self, Equiv.refl_symm]
  congr 1
  · exact of_natEntries (fun x s => legFrame X₀ (Prod.fst x) (Prod.snd x) s) _ _
  · funext i
    simp [natDegrees]

end LegFlag

section Assembly
variable [Tangent.Current]
open Scale

omit [Tangent.Current] in
/-- The cusp parameter of an issued phase is polynomially bounded in `k`. -/
theorem tau_poly : ∀ᵂ M, ∀ {k : ★ℝ}, Huge k → ∀ {C : ★ℝ}, Limited C → 0 ≤ C → ∀ τ : ★ℂ,
    ☆(‖Puiseux.q ⬡τ‖ = Real.exp (-⬡(C * k))) → ☆(|(⬡τ).re| ≤ 1) → Holds (Poly k) τ := by
  eventually M =>
  intro k hk C hC hC0 τ hq hz
  have h0 : 0 ≤ C * k := mul_nonneg hC0 hk.nonneg
  have hb : ☆‖⬡τ‖ ≤ 1 + C * k := by
    transfer [hq, hz, h0]
    exact tau_norm ‹_› ‹_› ‹_›
  obtain ⟨n, hn⟩ := hC
  have hCn : C ≤ n := (abs_le.mp hn).2
  have hk1 : (n : ★ℝ) + 1 ≤ k := by exact_mod_cast (hk (n + 1)).le
  have hk0 : 0 ≤ k := hk.nonneg
  unfold Holds Nonstandard.Poly
  refine ⟨2, ?_⟩
  change ☆‖⬡τ‖ ≤ k ^ 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hk0, mul_nonneg (sub_nonneg.mpr hCn) hk0]

/-- The internal tensor of two seed states (the form of `Surface.tensor`). -/
abbrev tensSeed [M : World] [Arith M] [IndexWorld M] {i j : Type} [Fintype i] [DecidableEq i]
    [FrameIx i] [Fintype j] [DecidableEq j] [FrameIx j] (x : Sm (ixOf i)) (y : Sm (ixOf j)) :
    Sm (ixOf (i × j)) :=
  ✧(Smooth.tensor x y)

/-- The internal dual of a seed state (the form of `Surface.dual`). -/
abbrev dualSeed [M : World] [Arith M] {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    (y : Sm (ixOf i)) : Sm (ixOf i) :=
  ✧(Smooth.dual y)

/-- Regularity of an internal seed state (the form of `local_seed`). -/
abbrev SeedRegular [M : World] [Arith M] {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    (x : Sm (ixOf i)) : Prop :=
  ☆x.Regular

/-- The paired seed state `x ⊗ dual y`. -/
abbrev pairSeed [M : World] [Arith M] [IndexWorld M] {i : Type} [Fintype i] [DecidableEq i]
    [FrameIx i] (x y : Sm (ixOf i)) : Sm (ixOf (i × i)) :=
  tensSeed x (dualSeed y)

/-- **The leaf comparison over all families of lifts** (tensor form, oai-miner #380224,
#380920), for two analytic frames `A₁`, `A₂` of the leaf at the centre `p.y` in the directions
`dir₁`, `dir₂`, and cusp depth `C k`. For every family of lifts `l` (points `z l` in the closed
disc of the circle radius, cusp phases `τ l` with `|q (τ l)| = exp(-C k)` and `|Re τ l| ≤ 1`,
turns `j l`): the spin `s l = (X₀.shot p).spin (τ l)` has polynomial cost, the seed state
`x l = note(dir₁) ⊗ dual note(dir₂)` is regular, its move is the actual move of turn `j l`,
and its readout represents the measured case `Y l` of the tensor frame rotated by
`glTens (s l, glDual (s l))` against the common gauge `D` at `p.y`, untwisted by that move
(each `l` directly, and as `Reads`). -/
def LeafComparison [M : World] [Arith M] [BandRules M] [IndexWorld M] {m : ℕ}
    (X₀ : Availability.HodgeEstimate (Fin m)) (P : ℕ) {S : Transport.Scale} {β : ★ℝ}
    {a : ★ Arena} {c : ℕ} (o : OrientationData S.k β a c) (p : ★(EmbeddingReturn X₀.B.D))
    (dir₁ dir₂ : ★(X₀.ι → ℂ)) (C : ★ℝ) (A₁ A₂ : AnalyticFrame (Poly S.k) (Fin m)) : Prop :=
  ∀ {L : Type} (z : L → ★ℂ) (τ : L → ★ℂ) (j : L → ★ℤ) {K : Band} {t : Temp}
    (width : rig.width = t.width),
    (∀ l, cnorm (z l) ≤ S.rs β) →
    (∀ l, ☆(‖Puiseux.q ⬡(τ l)‖ = Real.exp (-⬡(C * S.k)))) →
    (∀ l, ☆(|(⬡(τ l)).re| ≤ 1)) →
    t.lo = 0 → OrientationData.ComesFromEngine a →
    Wide S.k (OrientationData.margin P) K →
    let G := asGL ℝ (Fin m) ✧(gaugeN X₀ (⬡p).y ⬡(C * S.k) ⬡(ixOf (Fin m)))
    let D := glTens (G, glDual G)
    let F w := (A₁.F w).tensor (FlagGeneration.dualF (A₂.F w))
    let s l := asGL ℂ (Fin m) ✧(spinN X₀ ⬡p ⬡(τ l) ⬡(ixOf (Fin m)))
    let mv l := asGL ℚ_[2] (Fin m) ✧(moveN X₀ ⬡p ⬡(j l) ⬡(ixOf (Fin m)))
    let x₁ l : Sm (ixOf (Fin m)) :=
      ☆(noteAt X₀ ⬡p ⬡dir₁ ⬡(z l) ⬡(τ l) ⬡(j l) ⬡(ixOf (Fin m)))
    let x₂ l : Sm (ixOf (Fin m)) :=
      ☆(noteAt X₀ ⬡p ⬡dir₂ ⬡(z l) ⬡(τ l) ⬡(j l) ⬡(ixOf (Fin m)))
    let x l := pairSeed (x₁ l) (x₂ l)
    let Y l := CircleSeed.rotated (glTens (s l, glDual (s l))) D (F (z l)) (F 0)
    (∀ l, Both (Poly S.k) (s l)) ∧ (∀ l, SeedRegular (x l)) ∧
    (∀ l, sailMove (x l) = glTens (mv l, glDual (mv l))) ∧
    (∀ l, (Y l).Costs S.k P) ∧ (∀ l, Both Limited (sailMove (x l))) ∧
    (∀ l, (o.toRegisterModel.recast t width).Rep (CircleSeed.readout o.W K (x l))
      (untwist (sailMove (x l)) (o.meter.run K (Y l)))) ∧
    CircleSeed.Reads (o.toRegisterModel.recast t width)
      (fun l => CircleSeed.readout o.W K (x l))
      (fun l => untwist (sailMove (x l)) (o.meter.run K (Y l)))

/-- **Doubt 3, the leaf comparison at a displaced centre, for pinned frames.** Standard data: a
leaf with a Hodge estimate `X₀`, a compact window `W` of common depth `u`, and one bound
`P ≥ 2 d₀` chosen first. Then at every internal centre `p.y` of the window (no height or
algebraicity), for internal directions of norm at most `exp u` with explicit hit hypotheses,
cusp exponent `C ≥ 2(c+3)`, and any two analytic frames pinned to the leg flags along the marked
walk, the `LeafComparison` holds. -/
theorem disc_leaf_pinned {m : ℕ}
    {X₀ : Availability.HodgeEstimate (Fin m)} {d₀ : ℕ}
    (h : X₀.Good d₀) {W : Set X₀.B.D.Mark} {u : ℝ} (hr : ∀ y ∈ W, X₀.Ready y u)
    {P : ℕ} (hP : d₀ + d₀ ≤ P) :
    ∀ᵂ M, ∀ [BandRules M] [IndexWorld M] {S : Transport.Scale} {β : ★ℝ} {a : ★ Arena} {c : ℕ}
      (o : OrientationData S.k β a c) (p : ★(EmbeddingReturn X₀.B.D))
      (dir₁ dir₂ : ★(X₀.ι → ℂ)) {C : ★ℝ},
      ☆(‖⬡dir₁‖ ≤ Real.exp u) → ☆(‖⬡dir₂‖ ≤ Real.exp u) →
      ☆((⬡p).y ∈ W) → ☆(∃ a₀, (⬡p).φ ∘ a₀ = ⬡dir₁) → ☆(∃ a₀, (⬡p).φ ∘ a₀ = ⬡dir₂) →
      Limited C → 2 * ((c + 3 : ℕ) : ★ℝ) ≤ C →
      ∀ A₁ A₂ : AnalyticFrame (Poly S.k) (Fin m),
        (∀ z, InSmallDisc (Poly S.k) z →
          A₁.F z = asFlt ℂ (Fin m) ✧(legFlagN X₀ (⬡p).y ⬡dir₁ ⬡z ⬡(ixOf (Fin m)))) →
        (∀ z, InSmallDisc (Poly S.k) z →
          A₂.F z = asFlt ℂ (Fin m) ✧(legFlagN X₀ (⬡p).y ⬡dir₂ ⬡z ⬡(ixOf (Fin m)))) →
        LeafComparison X₀ P o p dir₁ dir₂ C A₁ A₂ := by
  eventually M =>
  intro _ _ S β a c o p dir₁ dir₂ C ha₁ ha₂ hp h₁ h₂ hC hC6 A₁ A₂ pin₁ pin₂
  unfold LeafComparison
  intro L z τ j K t width hz hq hre lo warm wide G D F s mv x₁ x₂ x Y
  have := o.giant
  have := o.giant'
  have hk : Huge S.k := Giant.huge
  have hC1 : (1 : ★ℝ) ≤ C := by
    refine le_trans ?_ hC6
    have : (0 : ★ℝ) ≤ (c : ★ℝ) := Nat.cast_nonneg c
    push_cast
    linarith
  have sub : BoundLE (Poly S.k) (Subpower (swell S.k β)) := o.jump.lift
  have hG : Both (Cost S.k d₀) G := ‡(gauge_cost h hr) hC hC1 _ hp
  have hD : Both (Cost S.k P) D :=
    (hG.tens hG.dual).relax (BoundLE.cost (by exact_mod_cast hP))
  have : Giant (sExp S.k) := ⟨hk.exp⟩
  have hCk : Huge (C * S.k) := fun n => (hk n).trans_le (le_mul_of_one_le_left hk.nonneg hC1)
  obtain ⟨n, hn⟩ := ‡(limited_fixed ((X₀.K : ℝ) * u))
  have ht' : ☆((X₀.K : ℝ) * u) ≤ C * S.k := (le_abs_self _).trans (hn.trans (hCk n).le)
  have ht : ☆((X₀.K : ℝ) * u ≤ ⬡(C * S.k)) := by transfer [ht']; exact ht'
  have : MulTo (vague S.k β 1) (Poly S.k) (vague S.k β 1) := sub.mul_right
  have cost (l) : Holds (vague S.k β 1) (z l) := by
    have c0 : Cost (swell S.k β) (-1) (S.rs β) := by
      rw [Scale.rs, RealAPI.exp_neg]
      exact Transport.Scale.Good.inv_price o.meter.gap.upper
    exact c0.of_le (hz l)
  have wet (l) : InSmallDisc (Poly S.k) (z l) :=
    ((BoundLE.drop o.meter.gap.upper (by norm_num : (-1 : ℝ) < 0)).trans sub.mist)
      (ComplexAPI.cnorm_nonneg _) (cost l)
  have hs (l) : ☆(‖⬡(z l)‖ < Real.exp (-(X₀.K * u))) := by
    have ti : Tiny (cnorm (z l)) :=
      (cost l).tiny (by norm_num) (ComplexAPI.cnorm_nonneg _) o.giant'.huge
    have pos := ‡(SafeBill.fixed (Real.exp (-(X₀.K * u))) (Real.exp_pos _).le)
    have ne : ☆(Real.exp (-(X₀.K * u))) ≠ 0 := by transfer; exact (Real.exp_pos _).ne'
    have lt : cnorm (z l) < ☆(Real.exp (-(X₀.K * u))) :=
      ti.lt_of_not_tiny (pos.not_tiny ne) (by transfer; exact (Real.exp_pos _).le)
    change ☆‖⬡(z l)‖ < _ at lt
    transfer [lt]
    exact lt
  have ph₁ (l) := ‡(phase_star (d₀ := d₀) h hr) dir₁ p (z l) (τ l) (j l) (C * S.k) ha₁ hp
    (hs l) ht (hq l) (hre l) h₁
  have ph₂ (l) := ‡(phase_star (d₀ := d₀) h hr) dir₂ p (z l) (τ l) (j l) (C * S.k) ha₂ hp
    (hs l) ht (hq l) (hre l) h₂
  have su (l) := ‡Surface.tensor
    (‡(surface_of_phase X₀ d₀) S dir₁ p (C * S.k) (z l) (τ l) (j l) (ph₁ l))
    (‡Surface.dual (‡(surface_of_phase X₀ d₀) S dir₂ p (C * S.k) (z l) (τ l) (j l) (ph₂ l)))
  have polar (l) : S.PolarizedFrame (x l) 0 D := by
    have e := (su l).gloss
    rwa [add_neg_cancel] at e
  have height (l) : pairHeight (x l) ≤ P := (su l).bound.trans (Nat.cast_le.mpr hP)
  have reg (l) : SeedRegular (x l) := by
    have r₁ := ph₁ l
    have r₂ := ph₂ l
    dsimp only [SeedRegular, x, x₁, x₂, pairSeed, tensSeed, dualSeed]
    transfer [r₁, r₂]
    exact r₁.regular.tensor r₂.regular.dual
  have sp (l) : Both (Poly S.k) (s l) := ‡(spin_cost h) p (τ l)
    (‡tau_poly hk hC (zero_le_one.trans hC1) (τ l) (hq l) (hre l))
  have usp (l) : Both (Poly S.k) (glTens (s l, glDual (s l))) := (sp l).tens (sp l).dual
  have near (l) : NearFlags (vague S.k β 1) (F (z l)) (F 0) :=
    (A₁.view_near (wet l) (cost l)).tens (A₂.view_near (wet l) (cost l)).dual
      (BoundLE.nonpos (by norm_num))
  have act (l) : NearFlags (sharp S.k (c + 3)) (push (glTens (s l, glDual (s l))).val (F (z l)))
      (sailFlag (x l)) := by
    have n₁ := ‡(near_of_phase X₀ d₀) c dir₁ p (z l) (τ l) (j l) (ph₁ l) hC6
    have n₂ := ‡(near_of_phase X₀ d₀) c dir₂ p (z l) (τ l) (j l) (ph₂ l) hC6
    rw [← pin₁ _ (wet l)] at n₁
    rw [← pin₂ _ (wet l)] at n₂
    have n := n₁.tens n₂.dual (BoundLE.nonpos (neg_nonpos.mpr (by positivity)))
    rw [← push_dual, ← push_tens, (su l).flag] at n
    exact n
  have mv₁ (l) : sailMove (x₁ l) = mv l := by
    have r := ph₁ l
    apply congrArg (asGL ℚ_[2] (Fin m))
    dsimp only [x₁]
    transfer [r]
    exact r.move
  have mv₂ (l) : sailMove (x₂ l) = mv l := by
    have r := ph₂ l
    apply congrArg (asGL ℚ_[2] (Fin m))
    dsimp only [x₂]
    transfer [r]
    exact r.move
  have mvq (l) : sailMove (x l) = glTens (mv l, glDual (mv l)) :=
    calc sailMove (x l) = glTens (sailMove (x₁ l), glDual (sailMove (x₂ l))) := (su l).move.symm
      _ = glTens (mv l, glDual (mv l)) := by rw [mv₁, mv₂]
  have ls (l) := ‡CircleSeed.local_seed o width lo warm (reg l) (polar l) (height l) hD wide sub
    (usp l) (near l) (act l) rfl
  exact ⟨sp, reg, mvq, fun l => (ls l).1, fun l => (ls l).2.1, fun l => (ls l).2.2,
    CircleSeed.Reads.single fun l => (ls l).2.2⟩

/-- **Doubt 3, the leaf comparison at a displaced centre** (oai-miner #380224, #380920,
#383551). Standard data: a leaf with a Hodge estimate `X₀`, a compact window `W` of common depth
`u`, and one bound `P ≥ 2 d₀` chosen first. Then at every internal centre `p.y` of the window
(not necessarily algebraic or of small height), for internal directions of norm at most `exp u`
(fixed before the circle family, with explicit hit hypotheses) and cusp exponent `C ≥ 2(c+3)`:
the cost class `Poly k` is between `Limited` and `Subpower (swell k β)` and controls `k`, the
common gauge `D` at `p.y` and depth `C k` has cost `k ^ P`, and there are analytic frames,
chosen once and pinned to the leg flags along the marked walk, for which the `LeafComparison`
holds for every family of lifts. -/
theorem disc_leaf_displaced {m : ℕ}
    {X₀ : Availability.HodgeEstimate (Fin m)} {d₀ : ℕ}
    (h : X₀.Good d₀) {W : Set X₀.B.D.Mark} {u : ℝ} (hr : ∀ y ∈ W, X₀.Ready y u)
    {P : ℕ} (hP : d₀ + d₀ ≤ P) :
    ∀ᵂ M, ∀ [BandRules M] [IndexWorld M] {S : Transport.Scale} {β : ★ℝ} {a : ★ Arena} {c : ℕ}
      (o : OrientationData S.k β a c) (p : ★(EmbeddingReturn X₀.B.D))
      (dir₁ dir₂ : ★(X₀.ι → ℂ)) {C : ★ℝ},
      ☆(‖⬡dir₁‖ ≤ Real.exp u) → ☆(‖⬡dir₂‖ ≤ Real.exp u) →
      ☆((⬡p).y ∈ W) → ☆(∃ a₀, (⬡p).φ ∘ a₀ = ⬡dir₁) → ☆(∃ a₀, (⬡p).φ ∘ a₀ = ⬡dir₂) →
      Limited C → 2 * ((c + 3 : ℕ) : ★ℝ) ≤ C →
      BoundLE Limited (Poly S.k) ∧ Holds (Poly S.k) S.k ∧
      BoundLE (Poly S.k) (Subpower (swell S.k β)) ∧
      Both (Cost S.k P)
        (glTens (asGL ℝ (Fin m) ✧(gaugeN X₀ (⬡p).y ⬡(C * S.k) ⬡(ixOf (Fin m))),
          glDual (asGL ℝ (Fin m) ✧(gaugeN X₀ (⬡p).y ⬡(C * S.k) ⬡(ixOf (Fin m)))))) ∧
      ∃ A₁ A₂ : AnalyticFrame (Poly S.k) (Fin m),
        (∀ z, InSmallDisc (Poly S.k) z →
          A₁.F z = asFlt ℂ (Fin m) ✧(legFlagN X₀ (⬡p).y ⬡dir₁ ⬡z ⬡(ixOf (Fin m)))) ∧
        (∀ z, InSmallDisc (Poly S.k) z →
          A₂.F z = asFlt ℂ (Fin m) ✧(legFlagN X₀ (⬡p).y ⬡dir₂ ⬡z ⬡(ixOf (Fin m)))) ∧
        LeafComparison X₀ P o p dir₁ dir₂ C A₁ A₂ := by
  eventually M =>
  intro _ _ S β a c o p dir₁ dir₂ C ha₁ ha₂ hp h₁ h₂ hC hC6
  have := o.giant
  have hk : Huge S.k := Giant.huge
  have hC1 : (1 : ★ℝ) ≤ C := by
    refine le_trans ?_ hC6
    have : (0 : ★ℝ) ≤ (c : ★ℝ) := Nat.cast_nonneg c
    push_cast
    linarith
  have low : BoundLE Limited (Poly S.k) := BoundLE.subpower.trans BoundLE.poly
  have hkk : Holds (Poly S.k) S.k := ⟨1, by
    change |S.k| ≤ S.k ^ 1
    rw [pow_one, abs_of_nonneg hk.nonneg]⟩
  have hG := ‡(gauge_cost h hr) (k := S.k) hC hC1 _ hp
  have frame (dir : ★(X₀.ι → ℂ)) (ha : ☆(‖⬡dir‖ ≤ Real.exp u)) :
      ∃ A : AnalyticFrame (Poly S.k) (Fin m), ∀ z, InSmallDisc (Poly S.k) z →
        A.F z = asFlt ℂ (Fin m) ✧(legFlagN X₀ (⬡p).y ⬡dir ⬡z ⬡(ixOf (Fin m))) := by
    obtain ⟨A, -, hA⟩ := ‡(AnalyticFrame.of_legFrame_flag_family h
      (W := {x : X₀.B.D.Mark × (X₀.ι → ℂ) | x.1 ∈ W ∧ ‖x.2‖ ≤ Real.exp u}) Prod.fst Prod.snd
      (fun x hx => hr x.1 hx.1) (fun x hx => hx.2) (Equiv.refl (Fin m))) low
      ☆(((⬡p).y, ⬡dir)) (by transfer [hp, ha]; exact ⟨hp, ha⟩)
    exact ⟨A, fun z hz => (hA z hz).trans (‡(legFlag_pair_star X₀) p dir z)⟩
  obtain ⟨A₁, pin₁⟩ := frame dir₁ ha₁
  obtain ⟨A₂, pin₂⟩ := frame dir₂ ha₂
  exact ⟨low, hkk, o.jump.lift, (hG.tens hG.dual).relax (BoundLE.cost (by exact_mod_cast hP)),
    A₁, A₂, pin₁, pin₂,
    ‡(disc_leaf_pinned h hr hP) o p dir₁ dir₂ ha₁ ha₂ hp h₁ h₂ hC hC6 A₁ A₂ pin₁ pin₂⟩

end Assembly

end SectionConjecture.LogBound.SeedEstimates.Displaced
