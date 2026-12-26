import SectionConjecture.LogBound.JointPlan.Centres.ProbeState
import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Circle
import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Distance

/-!
# The centre of the moving disk

Step 5 of the roadmap for the moving disk (#2721, `moving_disk_at_zero`): the internal field
that represents the measurements of the moving cases on a closed disk takes, at the centre, a
value that is near the band of the probe on the same grid. The probe is the one of
`ProbeState.rep_probe`, with the flags of the specialized moving flags and the same markers.

* `DiskRep.centre`, `DiskRep.near_centre`: specialize a disk representative to the centre and
  compare it with any other representative of the central object (`Rep.near`).
* `near_centre_of_nearCases`: the central case may be replaced by a case near it
  (`Measure.stable`, trrank 165–198). No comparison of kernels after a rank jump is involved.
* `gaugeClose_of_markers`, `nearCases_of_markers`: two diagonal gauges with the same markers differ
  by ratios of level zero, which are `Subpower`, so only the flags remain to be compared.
* `near_probe_centre`, `near_probe_centre_exact`: the comparison with the band of the probe.

The field stays the one of the disk, so the same field serves every later test at the centre.
-/

namespace SectionConjecture.LogBound.JointPlan.DiskCentre

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open Nonstandard Grid Availability PadCalculus
open FlagInterpolation (Fits)
open Active (Markers measure)
open ProbeState (probeAt rep_probe)
open Matrix

section Generic

variable [M : World] [Arith M] [DistanceKit M] {ρ : ★ ℝ} {a : ★ Arena} {t : Temp}
  {A : Wire} {b : RegisterModel ρ a t} {R : ★ ℝ} {X : ★ ℂ → b.Obj A}

/-- A disk representative, specialized to the centre. The field is kept. -/
theorem DiskRep.centre (hR : 0 ≤ R) (hd : b.DiskRep R X) :
    ∃ x : A.Field a, x.WireDisk R ∧ (∀ z, cnorm z ≤ R → b.Rep (x z) (X z)) ∧
      b.Rep (x 0) (X 0) := by
  obtain ⟨x, hx, hr⟩ := hd
  exact ⟨x, hx, hr, hr 0 (by rw [ComplexAPI.cnorm_zero]; exact hR)⟩

/-- The centre of a disk representative is near every representative of the central
object. -/
theorem DiskRep.near_centre (hR : 0 ≤ R) (hd : b.DiskRep R X) {p : A.Register a}
    (hp : b.Rep p (X 0)) :
    ∃ x : A.Field a, x.WireDisk R ∧ (∀ z, cnorm z ≤ R → b.Rep (x z) (X z)) ∧
      Near ρ (x 0) p := by
  obtain ⟨x, hx, hr, h0⟩ := DiskRep.centre hR hd
  exact ⟨x, hx, hr, h0.near hp⟩

end Generic

section Measured

variable [M : World] [Arith M] [BandRules M] {k β : ★ ℝ} {v : ℕ} {N : ℕ → ℕ}
  {a : ★ Arena} {t : Temp} {b : RegisterModel (sLog k) a t}
  {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]

/-- The centre of the disk of measurements is near every representative of the measurement of
a good case near the central case. -/
theorem near_centre_of_nearCases (μ : Measure k β v N b.toValuedLattice) {J : Band} {R : ★ ℝ}
    {X : ★ ℂ → Case I} {Y : Case I} {p : (J.line I).Register a} (hR : 0 ≤ R)
    (hd : b.DiskRep R fun z => μ.run J (X z)) (hJ : Valid k J) (hX : (X 0).Good k)
    (hY : Y.Good k) (hn : (X 0).NearCases k β v Y) (hp : b.Rep p (μ.run J Y)) :
    ∃ x : (J.line I).Field a, x.WireDisk R ∧
      (∀ z, cnorm z ≤ R → b.Rep (x z) (μ.run J (X z))) ∧ Near (sLog k) (x 0) p := by
  refine DiskRep.near_centre hR hd ?_
  rw [μ.stable hJ hX hY hn]
  exact hp

end Measured

section Gauge

variable [M : World] [Arith M] [BandRules M] {k β : ★ ℝ} {v : ℕ}
  {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Two cases with the same markers have gauges whose ratio has level zero in every entry,
hence `Subpower` (`level_lg`, `lg_subpower`). -/
theorem gaugeClose_of_markers (hk : Huge k) {w : ι → ℝ} {X Y : Case ι}
    (hX : Markers k X w) (hY : Markers k Y w) : GaugeClose (Subpower k) X.D Y.D := by
  have : Giant k := ⟨hk⟩
  obtain ⟨n, hn, hl⟩ := hX
  obtain ⟨n', hn', hl'⟩ := hY
  have hD : X.D = Active.dyadic n := Units.ext hn
  have hE : Y.D = Active.dyadic n' := Units.ext hn'
  have hlg (j : ι) : lg k (twoRaised (n j)).val = lg k (twoRaised (n' j)).val := by
    rw [← level_lg, ← level_lg, hl, hl']
  rw [hD, hE]
  constructor
  · change MaxEntry _ ((diagonal fun j => (twoRaised (n j))⁻¹.val) *
      diagonal fun j => (twoRaised (n' j)).val)
    rw [diagonal_mul_diagonal]
    refine MaxEntry.diagonal fun j => (lg_subpower hk ?_).2 ?_
    · exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    · rw [lg_mul (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val, lg_inv, hlg]
      simp
  · rw [_root_.mul_inv_rev, inv_inv]
    change MaxEntry _ ((diagonal fun j => (twoRaised (n' j))⁻¹.val) *
      diagonal fun j => (twoRaised (n j)).val)
    rw [diagonal_mul_diagonal]
    refine MaxEntry.diagonal fun j => (lg_subpower hk ?_).2 ?_
    · exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    · rw [lg_mul (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val, lg_inv, hlg]
      simp

/-- With the same markers, nearness of cases is nearness of the two flags. -/
theorem nearCases_of_markers (hk : Huge k) {w : ι → ℝ} {X Y : Case ι}
    (ha : NearFlags (sharp k v) X.F Y.F) (hd : ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) X.G Y.G)
    (hX : Markers k X w) (hY : Markers k Y w) : X.NearCases k β v Y :=
  ⟨ha, hd, gaugeClose_of_markers hk hX hY⟩

end Gauge

/-- Roadmap step 5 (#2721): on a grid system for whose nodes the cells of `W` are sound up to
radius `P`, the centre of a disk representing the measurements of the moving cases is near the
band of the probe, provided the central case is near a case with the flags and markers of the
probe. The field is the one of the disk. -/
theorem near_probe_centre (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I]
    [DecidableEq I] [Fintype I] {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
    (h : m.Generic β) (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I) (J : Band) {R : ★ ℝ}
    {X : ★ ℂ → Case I} {Y : Case I} {Q : ℕ},
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
    Y.F = asFlt ℂ I F → Y.G = asFlt ℂ I G → Markers k Y (fun j => st (asVec ℝ I w j)) →
    Y.Costs k Q → 0 ≤ R → m.toRegisterModel.DiskRep R (fun z => (measure m h).run J (X z)) →
    Valid k J → (X 0).Good k → (X 0).NearCases k β (c + 3) Y →
    ∃ x : (J.line I).Field a, x.WireDisk R ∧
      (∀ z, cnorm z ≤ R → m.toRegisterModel.Rep (x z) ((measure m h).run J (X z))) ∧
      Near (sLog k) (x 0) ((probeAt W P k β F G w).band J) := by
  eventually M =>
  intro _ _ I _ _ _ k β a c m h W F G w J R X Y Q sound hF hG hw hYF hYG hm hc hR hd hJ hX hn
  exact near_centre_of_nearCases (measure m h) hR hd hJ hX ⟨Q, hc⟩ hn
    (‡(rep_probe P) I m h W F G w J sound hF hG hw hYF hYG hm (fun _ => rfl) hc)

/-- Roadmap step 5 for exact data: the central case itself has the flags and markers of the
probe. -/
theorem near_probe_centre_exact (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type)
    [FrameIx I] [DecidableEq I] [Fintype I] {k β : ★ ℝ} {a : ★ Arena} {c : ℕ}
    (m : GridSystem k a c) (h : m.Generic β) (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I)
    (J : Band) {R : ★ ℝ} {X : ★ ℂ → Case I} {Q : ℕ},
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
    (X 0).F = asFlt ℂ I F → (X 0).G = asFlt ℂ I G →
    Markers k (X 0) (fun j => st (asVec ℝ I w j)) → (X 0).Costs k Q → 0 ≤ R →
    m.toRegisterModel.DiskRep R (fun z => (measure m h).run J (X z)) →
    ∃ x : (J.line I).Field a, x.WireDisk R ∧
      (∀ z, cnorm z ≤ R → m.toRegisterModel.Rep (x z) ((measure m h).run J (X z))) ∧
      Near (sLog k) (x 0) ((probeAt W P k β F G w).band J) := by
  eventually M =>
  intro _ _ I _ _ _ k β a c m h W F G w J R X Q sound hF hG hw hXF hXG hm hc hR hd
  exact DiskRep.near_centre hR hd
    (‡(rep_probe P) I m h W F G w J sound hF hG hw hXF hXG hm (fun _ => rfl) hc)

end

end SectionConjecture.LogBound.JointPlan.DiskCentre
