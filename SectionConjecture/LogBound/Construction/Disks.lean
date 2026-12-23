import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.RecoveryProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TransportLeakageProofs
import SectionConjecture.LogBound.Construction.Analytic
import SectionConjecture.LogBound.Construction.Arrays

/-!
# Recovery in an individual complex window

Equation (21.4) (`eq:mean5`) and [M], Proposition K4innovation, lines 8627–8650.
The window estimate is the pinned Lean theorem `Recovery.of_prerequisites`.
The thresholds depend only on strip width, inner depth and tolerance.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds.FourierGates SurfaceEnergy.JetCost
open Schanuel Presentation Circuit ShiftedLattice CAT
open scoped OAI.Analysis.Harmonic
open Flags Flags.PhaseTests

/-- The two-circle estimate with the OAI proof of its side conditions. -/
theorem recovery : Recovery :=
  @Recovery.of_prerequisites Whole.Sidecar.holds

local instance : InterpolationSystem := recovery.sky

/-- The preparation parameters fixed before the choice of scales.
The exponent upper bound may be taken from (12.2). -/
structure Regime where
  L : ℝ
  C : ℝ
  ε : ℝ
  βmax : ℝ
  span : 0 < L
  depth : 0 < C
  pos : 0 < ε
  upper : βmax < 1

namespace Regime

variable (r : Regime)

/-- Admissibility thresholds for the two window parameters. -/
theorem thresholds :
    ∃ H₀ θ₀ : ℝ, 0 < H₀ ∧ 0 < θ₀ ∧
      ∀ᶠ k in atTop, Recovers r.L r.C r.ε r.βmax k H₀ θ₀ := by
  obtain ⟨h, t, hh, ht, e⟩ := recovery.estimate _ _ _ r.span r.depth r.pos
  exact ⟨h, t, hh, ht, e r.βmax r.upper⟩

/-- Lower cutoff for the window length. -/
def lo := r.thresholds.choose

/-- Upper cutoff for the small width. -/
def hi := r.thresholds.choose_spec.choose

/-- The uniform estimate at this scale. -/
def Ready (k : ℝ) := Recovers r.L r.C r.ε r.βmax k r.lo r.hi

/-- Use one pair of cutoffs for all large scales. -/
theorem eventually_ready : ∀ᶠ k in atTop, r.Ready k :=
  r.thresholds.choose_spec.choose_spec.2.2

end Regime


/-- One sample of the disk on the translated array in Lemma 21.3.
Only the normalized mean square is identified. The two metrics
can be presented in different universes. -/
structure DiskSample (r : Regime) (k o y : ℝ) where
  H : ℝ
  θ : ℝ
  β : ℝ
  S : ℝ
  R : ℝ
  large : r.lo ≤ H
  positive : 0 < θ
  narrow : θ ≤ r.hi
  exponent : β ≤ r.βmax
  power : S = k ^ β
  signal : 0 < R
  ι : Type
  F : Pod ι
  c : Pitch F
  [full : Mask.Full c.m]
  axes : HasAxes c.l.Radius
  s : c.Stock
  X : Safe F.C.mood
  G : ℂ → s.P X
  D : s.P X
  disk : DiskInput S r.L R G D
  w : Board ι
  fits : w.Fits k S R H θ F.b.U F.b.t
  τ : ι → Circle
  Y : s.P (w.Belt F ◇ X)
  captures : w.Captures G S τ Y
  identifies : y = (∑ p, (dist (w.I p Y) (s.copies _ (G 0)) / (R / √2)) ^ 2) / w.P
  inner : √(∫ z, (dist (sliceAt G (r.C * k) z) (G 0) / (R / √2)) ^ 2
    ∂OAI.Analysis.Harmonic.circleMeasure) + r.ε ≤ o

variable {r : Regime} {k o y b a : ℝ} {d n : ℕ}
attribute [local instance] DiskSample.full

/-- The normalization in [M] is by the signal divided by √2. -/
theorem DiskSample.bound (z : DiskSample r k o y) (h : r.Ready k) : y ≤ o ^ 2 := by
  have hr := (h _ _ _ _ _ z.large z.positive z.narrow z.exponent z.power z.signal).2.2
    z.axes z.s z.X z.G z.D z.disk z.w z.fits
  have he := ((hr.2.2.2 z.τ).2 z.Y z.captures).trans z.inner
  rw [z.identifies]
  exact (Real.sqrt_le_iff.mp he).2

/-- The prepared expression on the same board and the same phase
as the disk. The distance is taken in signal units, after any
common Fourier isometry. -/
structure Boundary (z : DiskSample r k o y) (x e : ℝ) where
  f : Circle → z.s.P z.X
  continuous : Continuous f
  A : z.s.P (z.w.Belt z.F ◇ z.X)
  many : Tendsto z.w.N z.F.b.U atTop
  captures : ArrayOf (z.w.Belt z.F)
    (pick z.F.b.U z.w.all (fun i j => z.τ i * Window.sample j) f) A
  identifies : x = dist A z.Y / (z.R / √2)
  energy : e = ∫ u, (dist (f u) (sliceAt z.G z.S u) / (z.R / √2)) ^ 2
    ∂OAI.Analysis.Harmonic.circleMeasure

/-- Addendum Proposition `prop:array`. Recover exactly the
boundary mean square in (21.1) from the array distance. -/
theorem Boundary.sq {z : DiskSample r k o y} {x e : ℝ}
    (c : Boundary z x e) (h : r.Ready k) : x ^ 2 = e := by
  have hr := (h _ _ _ _ _ z.large z.positive z.narrow z.exponent z.power z.signal).2.2
    z.axes z.s z.X z.G z.D z.disk z.w z.fits
  have he := sampled hr.1 c.many c.continuous hr.2.1 c.captures z.captures
  refine (congrArg (fun x : ℝ => x ^ 2) c.identifies).trans (Eq.trans ?_ c.energy.symm)
  simp only [div_pow, integral_div, he]

/-- The outer boundary and centre estimates of (21.1), with
the inner error given on the small circle of an actual disk. -/
structure Circles (r : Regime) (k : ℝ) (W : Windows d n) (b o a : ℝ) (j : Fin W.rows) :
    Prop where
  samples : ∃ e : UnitAddTorus (Fin d) → ℝ,
    (∫ w, e w ∂law d) ≤ b ^ 2 ∧
    ∀ w, ∃ z : DiskSample r k o (meanSq (W.inner j w)),
      Nonempty (Boundary z (W.boundary w j) (e w))
  centre : ∀ i, dist (W.centre j i) (W.target j i) ≤ a

/-- Apply recovery at each phase before integrating in (21.4). -/
theorem Circles.prepared {W : Windows d n} {j : Fin W.rows} (h : Circles r k W b o a j)
    (hr : r.Ready k) : Prepared W b o a j := by
  obtain ⟨e, he, hs⟩ := h.samples
  refine ⟨?_, ?_, h.centre⟩
  · have hb : (fun w => W.boundary w j ^ 2) = e :=
      funext fun w => (hs w).choose_spec.some.sq hr
    rwa [hb]
  have hle : ∀ w, meanSq (W.inner j w) ≤ o ^ 2 := fun w =>
    (hs w).choose.bound hr
  simpa using integral_mono_of_nonneg (μ := law d)
    (Eventually.of_forall fun w => meanSq_nonneg (W.inner j w))
    (integrable_const (o ^ 2)) (Eventually.of_forall hle)


/-- The combined list can use the same recovery parameters with
different boards, disks and lifts. -/
def ComplexList.Disks (C : ComplexList d) (r : Regime) (k : ℝ) (x : C.Label) : Prop :=
  Circles r k (C.windows x.1) (C.b x.1) (C.o x.1) (C.a x.1) x.2

/-- One strict open set for all the recovered windows. -/
theorem ComplexList.recover (C : ComplexList d) (hr : r.Ready k) (h : ∀ x, C.Disks r k x) :
    ∃ B : PhaseTests.Batch d, ∀ w, B.Good w ↔ C.Good w :=
  C.batch fun x => Circles.prepared (h x) hr


end
end SectionConjecture.LogBound.Construction
