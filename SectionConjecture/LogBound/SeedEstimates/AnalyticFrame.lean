import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.ArcBounds

/-!
# Analytic frames: the realization of the moving flag at a complex centre

Addendum, the moving system (D2, M3–M4), Proposition `prop:disks` and Remark `rem:beyond`
(addendum 616–618). On the arc the centre need not be algebraic. Then no field containing all
the evaluated coordinates needs to map into the soft scale, so `SmallDisc` and the field form of
`DiagramRealization` need not exist (#2721). Following the second way of #2721 (comment
8094473603, item 4), we start after `DescendsToFractionField.showcase`, with an analytic adapted
frame of the moving flag on the small disc, and replay the rest of `OrientationData.window`
(`brace`, `retime`, `calm`, `disk`) and the rescaling of `OrientationData.interpolate`.

* `AnalyticFrame`: the moving flag `F`, an adapted frame `G` with degrees `d`, and an analytic
  germ `f` reading `G`, with the bounds a small disc supplies (`SmallDisc.readGL`, `read_both`,
  `read_near`, `show_GL`, `OrientationData.walk`), but without a field of coefficients.
* `AnalyticFrame.view_near`: the moving flag stays near its centre value (as
  `SmallDisc.view_near`).
* `AnalyticFrame.window`, `AnalyticFrame.interpolate`: `OrientationData.window` and
  `OrientationData.interpolate` for an analytic frame.
* `AnalyticFrame.exists_of_smallDisc`: a small disc with a descended, Griffiths-transversal flag
  and a bounded frame gives an analytic frame with the same moving flag. So the algebraic case
  of `DiagramRealization` and `MovingInput` is a special case.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
open Transport OrientationData

section
variable [M : World] [Arith M]

/-- An analytic adapted frame of a moving flag on the small disc of `p` (addendum, D2 and
`prop:disks`, at a centre in a compact subchart, algebraic or not). These are the properties a
small disc supplies (`SmallDisc.readGL`, `read_both`, `read_near`, `show_GL`,
`OrientationData.walk`), without a field of coefficients. -/
structure AnalyticFrame (p : ★ℝ → Prop) (I : Type) [FrameIx I] [Fintype I] [DecidableEq I] where
  /-- The degrees of the adapted frame. -/
  d : I → ℤ
  /-- The analytic germ reading the frame. -/
  f : GermSequence I
  /-- The adapted frame at each point of the disc. -/
  G : ★ℂ → GL I (★ℂ)
  /-- The moving flag. -/
  F : ★ℂ → ModuleFlag (★ℂ) I
  /-- The germ is analytic on the disc. -/
  walks {z} : InSmallDisc p z → Walks f z
  /-- The germ reads the frame. -/
  strolls {z} : InSmallDisc p z → stroll f z = (G z).val
  /-- Griffiths transversality: the logarithmic derivative lowers the degree by at most one. -/
  lowers {z} : InSmallDisc p z → ShiftGE d d (-1) (tempo f z)
  /-- The logarithmic derivative is bounded at the soft scale. -/
  slow {z} : InSmallDisc p z → MaxEntry p (tempo f z)
  /-- The frame shows the moving flag with the degrees `d`. -/
  shows {z} : InSmallDisc p z → Shows (F z) d (G z).val
  /-- The frame and its inverse are bounded at the soft scale. -/
  both {z} : InSmallDisc p z → Both p (G z)
  /-- The frame moves by at most the size of the displacement, for every finer cost class. -/
  near {q : ★ℝ → Prop} [AddCut q] [MulTo q p q] {z} : InSmallDisc p z → Holds q z →
    MaxEntry q ((G z).val - (G 0).val)

variable {p : ★ℝ → Prop} [Alcove p] {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]

/-- The moving flag stays near its centre value (as `SmallDisc.view_near`). -/
theorem AnalyticFrame.view_near (A : AnalyticFrame p I) {q : ★ℝ → Prop} [AddCut q]
    [MulTo q p q] {z} (h : InSmallDisc p z) (b : Holds q z) :
    NearFlags q (A.F z) (A.F 0) := by
  rw [← (A.shows h).2, ← (A.shows (wet_zero p)).2]
  exact NearFlags.framed (q := p) A.d (A.near h b) (A.both h) (A.both (wet_zero p))

end

/-- `OrientationData.window` for an analytic frame, on the disc of radius `‖s‖` (addendum,
`prop:disks`, M3). -/
theorem AnalyticFrame.window : ∀ᵂ M, ∀ [BandRules M] {k β a c} (e : OrientationData k β a c)
    {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B}, ComesFromEngine a → 1 ≤ c → X.Costs k P →
    Wide k (OrientationData.margin P) B →
    ∀ {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I),
      BoundLE Limited p → Holds p k → Both p X.rack → X.F = A.F 0 →
    ∀ {s}, InSmallDisc p s →
    e.DiskRep (1/2) (fun z => e.meter.run B {X with F := A.F (s*z)}) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B warm cb hb w p _ A low sk sd cen s hw
  have wet z (hz : cnorm z ≤ 1) : InSmallDisc p (s*z) :=
    hw.mul (Holds.of_le (p := p) OneCut.one hz)
  have s0 : Shows X.F A.d (A.G 0).val := cen ▸ A.shows (wet_zero p)
  obtain ⟨d', v, sv, t, r, j, N⟩ := brace X.F s0 hb.active (A.both (wet_zero p)) sd low
  obtain ⟨y, yb⟩ := ‡retime I A.f s 1 v
  have path z (hz : cnorm z ≤ 1) : stroll y z = (A.G (s*z) * v).val := by
    rw [(yb z (A.walks (wet z hz))).1, A.strolls (wet z hz)]
    simp
  have := e.giant
  have H : ∃ q, Codes I d' q ∧ Enough k y q := by
    apply ‡calm I e.huge_k sk
    intro z hz
    obtain ⟨_, a', c'⟩ := yb z (A.walks (wet z hz))
    refine ⟨a', by rw [path z hz]; exact GeneralLinearGroup.det_ne_zero _, ?_, ?_⟩
    · rw [c']
      exact ((j.zero_mul (A.lowers (wet z hz))).mul_zero r).smul s
    · rw [c']
      exact MaxEntry.smul hw ((sv.back.mul (q := p) (A.slow (wet z hz))).mul sv.val)
  obtain ⟨_, q, h⟩ := H
  refine ‡disk e warm cb hb w t q h ?_
  intro z hz
  have pert : Pert (Mist p) (A.G (s*z) * (A.G 0)⁻¹) :=
    Pert.rel (A.near (wet z hz) (wet z hz)) (A.both (wet z hz)) (A.both (wet_zero p))
  obtain ⟨m, n⟩ := N _ _ (A.shows (wet z hz)) pert
  exact ⟨_, (path z hz).symm, m, n.both.relax .subpower⟩

/-- `OrientationData.interpolate` for an analytic frame (addendum, `prop:disks`, M4): the
measured registers of the moving flag form a disk representation of any radius `r` in the
small disc, after untwisting by a bounded dyadic matrix. -/
theorem AnalyticFrame.interpolate : ∀ᵂ M, ∀ [BandRules M] {k β a c}
    (e : OrientationData k β a c) {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]
    {X : Case I} {P B}, ComesFromEngine a → 1 ≤ c → X.Costs k P →
    Wide k (OrientationData.margin P) B →
    ∀ {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p I),
      BoundLE Limited p → Holds p k → Both p X.rack → X.F = A.F 0 →
    ∀ {r}, Mist p r → ∀ {g}, Both Limited g →
    e.DiskRep r (fun z => untwist g (e.meter.run B {X with F := A.F z})) := by
  eventually M =>
  intro _ k β a c e I _ _ _ X P B warm cb hb w p _ A low sk sd cen r hw g bg
  simp only [untwist_push bg]
  refine Grid.RegisterModel.DiskRep.push_iso ?_ (twist_kernel e.toValuedLattice bg.inv)
  rcases le_or_gt r 0 with n|n
  · exact Grid.RegisterModel.diskRep_nonpos n
  let s : ★ℂ := ((r+r : ★ℝ) : ★ℂ)
  have se : cnorm s = r+r := by
    unfold s
    transfer [n]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos n n)]
  have sn : s ≠ 0 := by
    intro h
    rw [h,ComplexAPI.cnorm_zero] at se
    linarith
  have wet : InSmallDisc p s := by
    change Mist p (cnorm s)
    rw [se]; exact AddCut.add n.le n.le hw hw
  have price : cnorm (s⁻¹) * r ≤ 1/2 := by
    rw [ComplexAPI.cnorm_inv,se,inv_mul_le_iff₀ (add_pos n n)]; linarith
  simpa only [mul_inv_cancel_left₀ sn] using
    (‡AnalyticFrame.window e warm cb hb w A low sk sd cen wet).rescale _ price

open scoped LaurentSeries in
/-- A small disc with a descended, Griffiths-transversal flag and a bounded frame gives an
analytic frame with the same moving flag: the algebraic case is a special case. -/
theorem AnalyticFrame.exists_of_smallDisc : ∀ᵂ M, ∀ {I : Type} [FrameIx I] [Fintype I]
    [DecidableEq I] {K : Type} [Field K] [CharZero K] {p : ★ℝ → Prop} [Alcove p]
    {σ : K →+* ★ℂ} (l : SmallDisc p σ) {Y : ModuleFlag K⸨X⸩ I} {u : GL I (★ℂ)},
    Y.Good → l.d.DescendsToFractionField Y → Y.Griff (cov dsLaurent 0) → Both p u →
    ∃ A : AnalyticFrame p I, ∀ z (h : InSmallDisc p z), A.F z = push u.val (l.view Y h) := by
  eventually M =>
  intro I _ _ _ K _ _ p _ σ l Y u yg yr yh su
  classical
  obtain ⟨d, R, sc⟩ := yr.showcase yg
  let T := sc.unit.unit
  have sc : l.d.FrameExists Y d T.val := sc
  obtain ⟨f, o⟩ := ‡walk I l T
  obtain ⟨y, yb⟩ := ‡retime I f 1 u 1
  let G : ★ℂ → GL I (★ℂ) := fun z => if h : InSmallDisc p z then u * l.readGL T h else 1
  have hG {z} (h : InSmallDisc p z) : G z = u * l.readGL T h := dite_eq_left h
  let F : ★ℂ → ModuleFlag (★ℂ) I := fun z => framed (G z).val d
  have sh {z} (h : InSmallDisc p z) : Shows (push u.val (l.view Y h)) d (G z).val := by
    rw [hG h]
    exact (⟨Units.isUnit _, (l.show_GL sc h).symm⟩ :
      Shows (l.view Y h) d (l.readGL T h).val).push u.isUnit
  refine ⟨⟨d, y, G, F, fun {z} h => ?_, fun {z} h => ?_, fun {z} h => ?_, fun {z} h => ?_,
    fun {z} h => ⟨Units.isUnit _, rfl⟩, fun {z} h => ?_, fun {q} _ _ {z} h b => ?_⟩, ?_⟩
  · exact (yb z (by simpa using (o z h).2.1)).2.1
  · rw [(yb z (by simpa using (o z h).2.1)).1, one_mul, (o z h).1, hG h]
    simp
  · rw [(yb z (by simpa using (o z h).2.1)).2.2, one_mul, (o z h).2.2]
    simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, one_smul]
    have t : ShiftGE d d (-1) (T.val⁻¹ * T.val.map l.d.D) :=
      fun _ _ h => sc.horizontal.mp yh _ _ (by omega)
    exact t.map' _ (map_zero _)
  · rw [(yb z (by simpa using (o z h).2.1)).2.2, one_mul, (o z h).2.2]
    simp only [inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one, one_smul]
    exact fun _ _ => l.soft h _
  · rw [hG h]; exact su.mul (l.read_both T h)
  · rw [hG h, hG (wet_zero p), Units.val_mul, Units.val_mul, ← Matrix.mul_sub]
    exact su.val.mul' (l.read_near T h b)
  · exact fun z h => (sh h).2

end
end SectionConjecture.LogBound.SeedEstimates
