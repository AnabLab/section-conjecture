import SectionConjecture.LogBound.SeedEstimates.CircleLocal
import SectionConjecture.LogBound.SeedEstimates.OutputDisk
import SectionConjecture.LogBound.JointPlan.Centres.OriginalMatch

/-!
# The common Tate shift of the moving root

Section 14, trperiod 1243–1251, and addendum D2, M4. Coordinates are the ordered
Betti coordinates of the original moving block. We assume the comparison with
the unshifted gauge and the readings on the preimage band.

The shift is rounded inside the world, so its level and the change of markers
both use the standard part of the transferred twist. Finite transfer gives
each fixed rational bound on a real twist separately.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds Wire MarkedWires ValuedLattice
open scoped Alphabet

variable {B J : Type} [Finite J] (Ib : B → Type) (Rb : B → ℕ → Type)
    (W : J → Type) [∀ j, Finite (W j)]

/-- The stage uses the square of the raw wire label. The moving display has already
added the twist to its markers. `E` witnesses the unshifted marker levels. `D` is the
actual root gauge in these coordinates. If it is `E.D` itself, the actual shifted
case has literal markers. Otherwise the gauge comparison suffices.

The input `Reads` is on the preimage band in a single fixed marking. The pattern
precedes the choice of sample, including arguments and marking resets. -/
def IssuedRootShift (b₀ : CentralBand) : Prop :=
  ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a d}
    (o : OrientationData k β a d) {t : Temp} (width : rig.width = t.width)
    {U : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block Ib Rb (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ U.X))
    (w : ★ℕ) {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
    {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I)
    (G : Tape (★ℂ) I) (D : GL I (★ℝ)) (g : GL I (★ℚ_[2]))
    (μ : I → ℝ) (E Y : Case I) (F₀ G₀ : iFlt ℂ I) (ω : iVec ℝ I)
    (P : ℕ) {L : Type} (z : L → ★ℂ) (song : L → ★(BlockStates Ib Rb a)),
    let b : ★CentralBand := ☆b₀
    let n : ★ℤ := ☆(-b.move (w ^ 2))
    let X : Case I := ⟨A.F 0, G, D⟩
    let C := X.shift n
    let ν := fun i => st (asVec ℝ I ω i)
    k = ☆((w ^ 2 : ℕ) : ℝ) →
    Valid k ☆(b.band w) →
    JointPlan.DiskCentre.CentralDisplay k Y F₀ G₀ ω → Y.Costs k P →
    BoundLE (Cost k P) p →
    NearFlags (sharp k (d + 3)) (A.F 0) (asFlt ℂ I F₀) →
    (∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) G (asFlt ℂ I G₀)) →
    (∀ i, ν i = μ i + st (☆(b₀.twist) : ★ℝ)) →
    Active.Markers k E μ → GaugeClose (Subpower k) D E.D →
    (∀ j, Case.Good k {X with F := A.F (z j)}) →
    Reads (o.toRegisterModel.recast t width) (fun j => inputs v e t.width (song j))
      (fun j => untwist g (o.meter.run ☆(b.preimage w) {X with F := A.F (z j)})) →
    level (sLog k) n = realEmbed (-st (☆(b₀.twist) : ★ℝ)) ∧ Limited (level (sLog k) n) ∧
    Active.Markers k (E.shift n) ν ∧
    (D = E.D → Active.Markers k C ν) ∧
    C.Costs k P ∧ Both p C.rack ∧ C.NearCases k β (d + 3) Y ∧
    ∃ f : Grid.Pattern U (before b w (ixOf I)),
      let page j := displayed v e t.width b w (ixOf I) f (song j)
      let val s := untwist g (o.meter.run ☆(b.band w) {C with F := A.F s})
      (∀ j, (o.toRegisterModel.recast t width).Rep (page j) (val (z j))) ∧
      ∀ {Θ : Type} (sample : ★ℂ → Θ → (after b w (ixOf I)).Register a),
        (∀ s, cnorm s = sExp (-(k ^ β)) → ∀ θ,
          ∃ j, z j = s ∧ Near (sLog k) (page j) (sample s θ)) →
        ∀ s, cnorm s = sExp (-(k ^ β)) → ∀ θ, ∃ y,
          (o.toRegisterModel.recast t width).Rep y (val s) ∧ Near (sLog k) y (sample s θ)

section

local instance : Digit := ⟨2, Nat.prime_two⟩

private theorem rounding (b : CentralBand) (r : ℕ) :
    let δ := ((-b.move r : ℤ) : ℝ) * Real.log 2 - -b.twist * Real.log (r : ℝ)
    0 ≤ δ ∧ δ ≤ 2 := by
  have h₀ : (b.move r : ℝ) * Real.log 2 ≤ b.twist * Real.log (r : ℝ) :=
    Digit.index_lower _
  have h₁ : b.twist * Real.log (r : ℝ) < (b.move r : ℝ) * Real.log 2 + Real.log 2 :=
    Digit.index_upper _
  simp only [Int.cast_neg, neg_mul]
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end

/-- In units of log k, rounding contributes zero. The resulting level is given
by the standard part of the internal value of the twist. -/
theorem level_move (b₀ : CentralBand) :
    ∀ᵂ M, ∀ [BandRules M] {k : ★ℝ} (w : ★ℕ),
    let b : ★CentralBand := ☆b₀
    let n : ★ℤ := ☆(-b.move (w ^ 2))
    k = ☆((w ^ 2 : ℕ) : ℝ) → Huge k →
    level (sLog k) n = realEmbed (-st (☆(b₀.twist) : ★ℝ)) := by
  eventually M =>
  intro _ k w b n eq hk
  have err : let δ := digitCost n - -(☆(b₀.twist) : ★ℝ) * sLog k
             0 ≤ δ ∧ δ ≤ 2 := by
    rw [eq]
    dsimp only [digitCost, n, b, sLog]
    transfer +merge
    simpa only [Nat.cast_ofNat] using rounding b₀ (w ^ 2)
  have h := zoom_small hk.log ((Limited.ofNat 2).of_le err.1 err.2)
  have ht : Limited (☆(b₀.twist) : ★ℝ) := ‡(limited_fixed b₀.twist)
  rw [map_sub, sub_eq_zero, zoom_apply _ (-_ * _), mul_div_cancel_right₀ _ hk.log.pos.ne',
    trim_of_limited ht.neg, st_neg] at h
  exact h

section

variable [M : World] [Arith M] {I : Type} [DecidableEq I] [Fintype I]

private theorem gaugeClose_shift {k : ★ℝ} {X E : Case I}
    (close : GaugeClose (Subpower k) X.D E.D) (n : ★ℤ) :
    GaugeClose (Subpower k) (X.shift n).D (E.shift n).D := by
  have h : (dilate (twoRaised n) X.D)⁻¹ * dilate (twoRaised n) E.D = X.D⁻¹ * E.D := by
    apply Units.ext
    rw [dilate_inv, Units.val_mul, Units.val_mul, dilate_val, dilate_val,
      Matrix.smul_mul, Matrix.mul_smul, ← mul_smul, Units.inv_mul, one_smul]
  unfold GaugeClose Case.shift
  rw [h]
  exact close

private theorem markers_shift [BandRules M] {k : ★ℝ} {X : Case I} {μ ν : I → ℝ}
    {n : ★ℤ} {τ : ℝ} (hn : level (sLog k) n = realEmbed (-τ))
    (hν : ∀ i, ν i = μ i + τ) (hm : Active.Markers k X μ) :
    Active.Markers k (X.shift n) ν := by
  obtain ⟨m, eq, hm⟩ := hm
  refine ⟨fun i => n + m i, ?_, ?_⟩
  · change (dilate (twoRaised n) X.D).val = _
    rw [dilate_val, eq, ← diagonal_smul]
    congr 1
    funext i
    change (2 : ★ℝ) ^ n * 2 ^ (m i) = 2 ^ (n + m i)
    simp only [← RealAPI.rpow_zcast, coeZR, map_add, RealAPI.rpow_add (by norm_num : (0 : ★ℝ) < 2)]
  · intro i
    rw [map_add, hn, hm, ← map_add, hν, neg_add_rev]

end

/-- Shift the centre before using the readings on either a prescribed
page or a page chosen by the measurement. -/
theorem issuedShiftCentre (b₀ : CentralBand) :
  ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ} {a d}
    (_o : OrientationData k β a d)
    (w : ★ℕ) {I : Type} [DecidableEq I] [Fintype I] [FrameIx I]
    {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I)
    (G : Tape (★ℂ) I) (D : GL I (★ℝ))
    (μ : I → ℝ) (E Y : Case I) (F₀ G₀ : iFlt ℂ I) (ω : iVec ℝ I)
    (P : ℕ),
    let b : ★CentralBand := ☆b₀
    let n : ★ℤ := ☆(-b.move (w ^ 2))
    let X : Case I := ⟨A.F 0, G, D⟩
    let C := X.shift n
    let ν := fun i => st (asVec ℝ I ω i)
    k = ☆((w ^ 2 : ℕ) : ℝ) →
    JointPlan.DiskCentre.CentralDisplay k Y F₀ G₀ ω → Y.Costs k P →
    BoundLE (Cost k P) p →
    NearFlags (sharp k (d + 3)) (A.F 0) (asFlt ℂ I F₀) →
    (∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) G (asFlt ℂ I G₀)) →
    (∀ i, ν i = μ i + st (☆(b₀.twist) : ★ℝ)) →
    Active.Markers k E μ → GaugeClose (Subpower k) D E.D →
    level (sLog k) n = realEmbed (-st (☆(b₀.twist) : ★ℝ)) ∧ Limited (level (sLog k) n) ∧
    Active.Markers k (E.shift n) ν ∧
    (D = E.D → Active.Markers k C ν) ∧
    C.Costs k P ∧ Both p C.rack ∧ C.NearCases k β (d + 3) Y := by
  eventually M =>
  intro _ k β a d o w I _ _ _ p _ A G D μ E Y F₀ G₀ ω P b n X C ν eq display cost
    bound active dormant twist markers gauge
  have := o.giant
  have := o.giant'
  have hn := ‡(level_move b₀) w eq o.huge_k
  have limited : Limited (level (sLog k) n) := by
    rw [hn]
    exact Limited.map_real realEmbed _
  have shifted := markers_shift hn twist markers
  have close : GaugeClose (Subpower k) C.D Y.D :=
    (gaugeClose_shift (X := X) (E := E) gauge n).trans
      (JointPlan.DiskCentre.gaugeClose_of_markers o.huge_k shifted display.markers)
  rw [← display.active] at active
  rw [← display.dormant] at dormant
  have cmp : C.NearCases k β (d + 3) Y := ⟨active, dormant, close⟩
  obtain ⟨ε, pos, near⟩ := dormant
  have back : Y.NearCases k β (d + 3) C :=
    ⟨active.symm, ⟨ε, pos, near.symm⟩, close.symm⟩
  have budget := cost.of_haze back
  refine ⟨hn, limited, shifted, ?_, budget, budget.gauge.cx.relax bound, cmp⟩
  intro same
  have hm : Active.Markers k X μ := by
    obtain ⟨m, he, hm⟩ := markers
    exact ⟨m, (congrArg Units.val same).trans he, hm⟩
  exact markers_shift hn twist hm

/-- Shift the gauge of the moving root and recover all readings on the displayed band. -/
theorem issuedRootShift (b₀ : CentralBand) : IssuedRootShift Ib Rb W b₀ := by
  unfold IssuedRootShift
  eventually M =>
  intro _ k β a d o t width U K v e w I _ _ _ p _ A G D g μ E Y F₀ G₀ ω P L z song
    b n X C ν eq valid display cost bound active dormant twist markers gauge good reads
  obtain ⟨hn, limited, shifted, same, budget, rack, near⟩ :=
    ‡(issuedShiftCentre b₀) o w A G D μ E Y F₀ G₀ ω P eq display cost bound active dormant
      twist markers gauge
  refine ⟨hn, limited, shifted, same, budget, rack, near, ?_⟩
  exact ‡(local_circle (I := Ib) (R := Rb) (W := W)) o width v e b w z song g X A.F
      valid limited good reads

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
