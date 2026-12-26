import SectionConjecture.LogBound.SeedEstimates.CentralPages
import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Relabeling
import OAI.AlgebraicGeometry.ZilberPink.Availability.Induction.Resolution
import OAI.AlgebraicGeometry.ZilberPink.Availability.Sector
import OAI.AlgebraicGeometry.ZilberPink.Transport.RegularSamples

/-!
# One emitted seed on the moving circle

Addendum Proposition “The moving system”, D2 and M4. The emission
uses the marked raw song on this band, with its lower cap translated
to zero. The sector acts on both flags and the turn acts on the
dyadic marking. These are taken at the same phase. The proof of
`close` adapts OAI, Availability/Induction/AllRealizations.lean,
`LinkedMeasurements.spun`, to a visitor outside a protocol.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries Alphabet

/-- The ideal recentered emission represents the measured case, even
when the chosen dormant flag differs by the allowed error. -/
theorem seed : ∀ᵂ M, ∀ [BandRules M] {S : Transport.Scale} {β a c}
    (e : OrientationData S.k β a c) {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]
    {x : Transport.Scale.Sm (ixOf I)} {D : GL I (★ℝ)} {P : ℕ}
    {Y : Case I} {g : GL I (★ℚ_[2])} {K : Band} {t : Temp}
    (width : rig.width = t.width),
    t.lo = 0 → OrientationData.ComesFromEngine a → ☆x.Regular →
    S.PolarizedFrame x 0 D → Transport.Scale.pairHeight x ≤ P →
    Both (Cost S.k P) D → Wide S.k (OrientationData.margin P) K →
    Y.Good S.k → Y.NearCases S.k β (c+3) (OrientationData.sample x D) →
    g = Transport.Scale.sailMove x →
    (e.toRegisterModel.recast t width).Rep
      ((OrientationData.chime e.W K x).shift (-rig.lo))
      (untwist g (e.meter.run K Y)) := by
  eventually M =>
  intro _ S β a c e I _ _ _ x D P Y g K t width lo warm reg polar ht cost wide good close mark
  have := e.giant
  have := e.giant'
  have h := (‡OrientationData.smooth (I := I) e warm reg polar ht cost K wide.2).1
  have h' := h.recast width
  rw [lo, zero_sub] at h'
  rw [mark, e.meter.stable wide.1 good (good.of_haze close) close]
  exact h'

section Phase

variable [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I}
    {D : S.Pick → GL I (★ℝ)} {x : S.PhaseSection (ixOf I)}

/-- The active flag uses the current specialization. Only the
dormant flag is frozen. The sector change acts on both. -/
def sectorCase (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I)
    (D : S.Pick → GL I (★ℝ)) (h : S.Good) (q : S.Visitor) (l : S.Pool q.p) : Case I :=
  ⟨S.focusHead X F q l (q.wet h),
    push (X.spin q.p q.phase.sector).val (quiescent (X.H q.p)), D q.p⟩

/-- The estimates of `LinkedMeasurements.spun` for a prescribed
visitor. No protocol, broadcast or choice of sample is involved. -/
theorem close (h : S.Good) (q : S.Visitor) (l : S.Pool q.p)
    (normal : q.phase.Normal) (s : S.Symbol X F D 0 x)
    {v : ℕ} (depth : 8 * v ≤ S.C) :
    (sectorCase X F D h q l).NearCases S.k q.β v
      (OrientationData.sample (x q) (D q.p)) := by
  have := h.giant
  have := h.breeze_giant
  have gap := h.puff_gap q.window
  have : Giant (swell S.k q.β) := ⟨gap.upper⟩
  let p := vague S.k q.β 1
  have : MulTo p S.Soft p := gap.lift.mul_right
  have hp : BoundLE p S.Soft :=
    (gap.drop (by norm_num : (-1 : ℝ) < 0)).trans Mist.cheaper
  have b := s.blur q l (q.wet h)
  refine ⟨b.relax (h.sharpens depth), ⟨1, zero_lt_one, ?_⟩, .refl _⟩
  have c := l.view_near (s.reel ..) s.good (q.wet h) (h.vagueOne q.window q.phase)
  rw [SmallDisc.view_origin] at c
  have g := s.sound.spin q.p q.phase.sector (normal.cost.relax .costPoly)
  have z := (c.act (s.sound.P q.p)).act (g.relax h.soft)
  erw [(s.painted q.p).eq] at z
  exact z.symm.trans (b.relax (h.pales q.window)) hp

/-- One polynomial budget for the whole section, chosen before the
visitor, measurement, band and pool. -/
theorem budget (h : S.Good) (s : S.Symbol X F D 0 x) :
    ∃ P : ℕ, (∀ q, Transport.Scale.pairHeight (x q) ≤ P) ∧
      (∀ p, Both (Cost S.k P) (D p)) ∧
      ∀ q l, (sectorCase X F D h q l).Costs S.k P := by
  obtain ⟨j, height⟩ := s.bound
  obtain ⟨n, gauge⟩ := s.admissible
  obtain ⟨m, active⟩ := fits_of_good s.good
  obtain ⟨r, dormant⟩ := s.sound.casts
  let P := max (max j n) (max m r)
  have hn : n ≤ P := by unfold P; omega
  have c (p) : Both (Cost S.k P) (D p) :=
    (gauge p).relax (.cost (Nat.cast_le.mpr hn))
  refine ⟨P, fun q => (height q).trans (Nat.cast_le.mpr (by unfold P; omega)), c, ?_⟩
  intro q l
  have u := SmallDisc.view_fits l (s.reel ..) active (q.wet h)
  exact ⟨((u.mono (by unfold P; omega)).push (Units.isUnit _)).push (Units.isUnit _),
    ((dormant _).fits.mono (by unfold P; omega)).push (Units.isUnit _), c _⟩

end Phase

/-- The phase assignment on the selected wire, with the actual
marked smooth flag. -/
def readout [M : World] {a : ★ Arena} {n : Ix} (W : Sheet a)
    (K : Band) (x : Transport.Scale.Sm n) : (K.wire n).Register a :=
  ☆(HodgeState.recenter x (fun i => W (i, -i)) K)

/-- The ordinary recentering in the sampled input is exactly the
translation in the recast register. -/
theorem recentered : ∀ᵂ M, ∀ [BandRules M] {a : ★ Arena} (W : Sheet a)
    (K : Band) {n : Ix} (x : Transport.Scale.Sm n),
    readout W K x =
      (OrientationData.chime W K x).shift (-rig.lo) := by
  eventually M =>
  intro _ a W K n x
  unfold readout OrientationData.chime
  transfer +merge
  rfl

/-- Uniform comparison for an arbitrary visitor of the very same
powered symbol, on the recentered input itself. -/
theorem phases [Tangent.Current] : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {S : Transport.Scale} (h : S.Good) {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I}
    {D : S.Pick → GL I (★ℝ)} {x : S.PhaseSection (ixOf I)},
    S.Symbol X F D 0 x → S.Powered x →
    ∃ P : ℕ, ∀ (q : S.Visitor) (l : S.Pool q.p) {a c}
      (e : OrientationData S.k q.β a c) {K : Band} {t : Temp}
      (width : rig.width = t.width),
      t.lo = 0 → OrientationData.ComesFromEngine a → 8 * (c+3 : ℕ) ≤ S.C →
      Wide S.k (OrientationData.margin P) K →
      (e.toRegisterModel.recast t width).Rep (readout e.W K (x q))
        (untwist (X.move q.p q.phase.turn) (e.meter.run K (sectorCase X F D h q l))) := by
  eventually M =>
  intro _ _ S h I _ _ _ X F D x s pow
  obtain ⟨P, height, gauge, costs⟩ := budget h s
  refine ⟨P, ?_⟩
  intro q l a c e K t width lo warm depth wide
  rw [‡recentered]
  exact ‡seed e width lo warm (‡Transport.Scale.regular_powered pow q)
    (s.gloss q) (height q) (gauge _) wide (costs q l).good
    (close h q l (‡Transport.Scale.Phase.normal h _) s depth) (s.move q)

/-- Once cusp monodromy cancels, the dyadic marking, frozen flag
and gauge are independent of both the moving point and its lift.
The lift may still enter the actual emitted sample. -/
theorem circle [Tangent.Current] : ∀ᵂ M, ∀ [BandRules M] [AutWorld M]
    {S : Transport.Scale}, S.Good → ∀ {I : Type} [FrameIx I] [DecidableEq I] [Fintype I]
    {X : ComparisonFamily S.diagram I} {F : ModuleFlag S.K⸨X⸩ I}
    {D : S.Pick → GL I (★ℝ)} {x : S.PhaseSection (ixOf I)},
    S.Symbol X F D 0 x → S.Powered x → X.Still →
    ∃ P : ℕ, ∀ (p : S.Pick) (l : S.Pool p) {β} (window : β ∈ Set.Icc S.b₀ S.b₁)
      {a c} (e : OrientationData S.k β a c) {K : Band} {t : Temp}
      (width : rig.width = t.width) {Θ : Type} (sample : ★ℂ → Θ → (K.line I).Register a)
      (A : ★ℂ → ModuleFlag (★ℂ) I),
      t.lo = 0 → OrientationData.ComesFromEngine a → 8 * (c+3 : ℕ) ≤ S.C →
      Wide S.k (OrientationData.margin P) K →
      (∀ z (hz : InSmallDisc S.Soft z), A z = push (X.P p).val (l.view F hz)) →
      (∀ z, cnorm z = S.rs β → ∀ θ, ∃ u : S.Phase β, u.s = z ∧
        Near (sLog S.k) (readout e.W K (x ⟨p, β, window, u⟩)) (sample z θ)) →
      ∀ z, cnorm z = S.rs β → ∀ θ, ∃ v, (e.toRegisterModel.recast t width).Rep v
        (untwist (X.move p 0) (e.meter.run K ⟨A z, quiescent (X.H p), D p⟩)) ∧
        Near (sLog S.k) v (sample z θ) := by
  eventually M =>
  intro _ _ S h I _ _ _ X F D x s pow still
  obtain ⟨P, cmp⟩ := ‡phases h s pow
  refine ⟨P, ?_⟩
  intro p l β window a c e K t width Θ sample A lo warm depth wide view emit z hz θ
  obtain ⟨u, rfl, near⟩ := emit z hz θ
  let q : S.Visitor := ⟨p, β, window, u⟩
  have eq : sectorCase X F D h q l = ⟨A u.s, quiescent (X.H p), D p⟩ := by
    rw [view u.s (q.wet h)]
    simp only [sectorCase, Transport.Scale.focusHead, still.spin, Units.val_one, push_one]
    rfl
  have b := cmp q l e width lo warm depth wide
  rw [eq, still.move _ _ 0] at b
  exact ⟨_, b, near⟩

open Schanuel Circuit HodgeBounds

section

variable {B : Type} {I : B → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {R : B → ℕ → Type} {a : Arena} (W : LocalScale a) (r : Region)
    (b : B) (g : R b r.len) (T : ℝ)

/-- The selected block uses the very same weights, marker and grade
as its phase assignment. -/
theorem emitted (x : HodgeState.Flags I R) :
    let z : SamplePages.Block I R (I b) r := .seed b g (.refl _)
    z.feed.emit T (HodgeState.states (fun i => W (i, -i)) x) =
      a.shift ((x b r g).rawSong (fun i => W (i, -i)) r) (-ScaleCap.l) :=
  run_id _

/-- Control only the chosen input in a measured assignment. The
label change on that input is an isometry. -/
theorem dist_emitted {C : Type} [Finite C] (e : panel (I b) r ≃+ panel C r)
    (y : Smooth (I b)) (song : BlockStates I R a) :
    let z : SamplePages.Block I R C r := .seed b g e
    dist (run e.toEquiv (HodgeState.recenter y (fun i => W (i, -i)) r))
      (z.feed.emit T song) =
    dist (HodgeState.recenter y (fun i => W (i, -i)) r) (song b r g) :=
  dist_run _ _ _

end

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
