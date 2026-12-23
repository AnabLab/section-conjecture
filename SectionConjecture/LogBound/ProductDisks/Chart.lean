import SectionConjecture.LogBound.ProductDisks.Spin

/-!
# Sampling the prepared factors on the same board

Lemma 21.3 (`lem:sampled`), (21.1) and addendum
Propositions 15–16. Construct the geometric array and its
windows from one moving disk. The fixed scalar factor can
depend on the phase on the arithmetic side.
-/

namespace SectionConjecture.LogBound.ProductDisks

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests

local instance : InterpolationSystem := recovery.sky

variable {P d n m : ℕ}

open Schanuel.Window VolumeComparison
variable {r : Regime} {k o ε a b : ℝ}

/-- One moving realization with its arithmetic expression, a
scalar realization on the disjoint register, and the fixed targets.
The starting angle can translate by a function of the common
private phases. No sampled target or mean error is supplied. -/
structure Chart (r : Regime) (k : ℝ) (P d : ℕ) where
  ready : r.Ready k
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
  many : Tendsto w.N F.b.U atTop
  window : Fin P ≃ Fin w.P
  τ : ι → Circle
  α : UnitAddTorus (Fin d) → Circle
  turn : Continuous α
  f : UnitAddTorus (Fin d) → Circle → s.P X
  cont : Continuous (Function.uncurry f)
  A : UnitAddTorus (Fin d) → s.P (w.Belt F ◇ X)
  expression (z) : Built s X w (fun i => α z * τ i) (f z) (A z)
  target : s.P X
  v : c.Stock
  u : c.Stock
  join : Couple s v u
  Y : Safe F.C.mood
  scalar : UnitAddTorus (Fin d) → v.P Y
  varies : Continuous scalar
  split : v.P Y

attribute [local instance] Chart.full

namespace Chart

variable (a : Chart r k P d)

/-- Sampling phases at this point of the common root cover. -/
def angles (z : UnitAddTorus (Fin d)) (i : a.ι) := a.α z * a.τ i

/-- Existence of all the arrays follows from the same two-circle
input as the inner estimate. -/
theorem samples :
    Batch.Cheap a.F.W.toPace a.w.all ∧ Continuous (sliceAt a.G a.S) ∧
      ∀ z, ∃ y, a.w.Captures a.G a.S (a.angles z) y := by
  have hr := (a.ready _ _ _ _ _ a.large a.positive a.narrow a.exponent a.power a.signal).2.2
    a.axes a.s a.X a.G a.D a.disk a.w a.fits
  exact ⟨hr.1, hr.2.1, fun z => (hr.2.2.2 (a.angles z)).1⟩

/-- The realized moving array on the geometric side. -/
def array (z : UnitAddTorus (Fin d)) :=
  (a.samples.2.2 z).choose

/-- Capture uses the same rotation as the corresponding arithmetic
expression. -/
theorem captures (z : UnitAddTorus (Fin d)) :
    a.w.Captures a.G a.S (a.angles z) (a.array z) :=
  (a.samples.2.2 z).choose_spec

/-- Continuity of angular sampling for the actual chosen arrays. -/
theorem geometric : Continuous a.array :=
  continuous_array (τ := a.τ) (f := fun _ => sliceAt a.G a.S) a.samples.1 a.turn
    (a.samples.2.1.comp continuous_snd) a.captures

/-- The arithmetic array sampled by the gates is continuous in
the common private phases. -/
theorem arithmetic : Continuous a.A :=
  continuous_array (τ := a.τ) (f := a.f) a.samples.1 a.turn a.cont
    (fun z => ((a.expression z).captures a.samples.1 a.many).2)

/-- Both target coordinates and all the inner windows are now
on the combined register of the two realizations. -/
def panel : Panel P d where
  ι := a.ι
  F := a.F
  c := a.c
  s := a.u
  X := a.X ◇ a.Y
  w := a.w
  window := a.window
  R := a.R / √2
  pos := div_pos a.signal (by positivity)
  actual z := a.join.attach (a.A z) (a.scalar z)
  disk z := a.join.attach (a.array z) a.split
  centre := a.join.tensor (a.G 0) a.split
  target := a.join.tensor a.target a.split
  arithmetic := continuous_attach a.join a.arithmetic a.varies
  geometric := continuous_attach a.join a.geometric continuous_const

/-- The boundary error is continuous on the full common sample. -/
theorem joint :
    Continuous (fun z : UnitAddTorus (Fin d) × Circle =>
      dist (a.join.tensor (a.f z.1 z.2) (a.scalar z.1))
        (a.join.tensor (sliceAt a.G a.S z.2) a.split) / (a.R / √2)) :=
  continuous_total (f := Function.uncurry a.f) a.join a.split _ a.cont
    (a.samples.2.1.comp continuous_snd) (a.varies.comp continuous_fst)

end Chart

namespace Chart

variable (a : Chart r k P d)

/-- The inner error averaged on the circle of radius exp(−Ck). -/
def inner := √(∫ z, (dist (sliceAt a.G (r.C * k) z) (a.G 0) / (a.R / √2)) ^ 2
  ∂circleMeasure)

/-- Input (P1) on the smaller disk pays for this whole circle. -/
theorem inner_le {e : ℝ} (he : 0 ≤ e)
    (h : ∀ q : ℂ, ‖q‖ ≤ Real.exp (-(r.C * k)) →
      dist (a.G q) (a.G 0) / (a.R / √2) ≤ e) : a.inner ≤ e := by
  apply (Real.sqrt_le_iff.mpr ⟨he, ?_⟩)
  have hi : (∫ _ : Circle, e ^ 2 ∂circleMeasure) = e ^ 2 := by simp
  apply le_trans _ hi.le
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const _) (.of_forall fun z => ?_)
  have hp : 0 < a.R / √2 := div_pos a.signal (by positivity)
  exact pow_le_pow_left₀ (div_nonneg dist_nonneg hp.le)
    (h _ (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Circle.norm_coe, mul_one])) _

/-- Pull the mean of the actual windows back through the fixed
tensor factor. The window count is unchanged. -/
theorem identify (z : UnitAddTorus (Fin d)) :
    (∑ i, (dist (a.panel.w.I i (a.panel.disk z)) (a.panel.s.copies _ a.panel.centre)
      / a.panel.R) ^ 2) / a.panel.w.P =
    (∑ i, (dist (a.w.I i (a.array z)) (a.s.copies _ (a.G 0)) / (a.R / √2)) ^ 2) / a.w.P := by
  dsimp only [panel]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [a.w.attach_I, a.join.copies_tensor]
  exact congrArg (fun q : ℝ => (q / (a.R / √2)) ^ 2)
    ((a.join.iso_attach_right a.split).dist_eq (a.w.I p (a.array z)) (a.s.copies _ (a.G 0)))

/-- One trial from the prepared chart, at the prescribed private
angles. Use the mean in the combined output for the disk sample. -/
def trial (z : UnitAddTorus (Fin d)) {y : ℝ}
    (hy : y = (∑ i, (dist (a.panel.w.I i (a.panel.disk z))
      (a.panel.s.copies _ a.panel.centre) / a.panel.R) ^ 2) / a.panel.w.P)
    (ho : a.inner + r.ε ≤ o) : Trial r k o y where
  s := {
    H := a.H
    θ := a.θ
    β := a.β
    S := a.S
    R := a.R
    large := a.large
    positive := a.positive
    narrow := a.narrow
    exponent := a.exponent
    power := a.power
    signal := a.signal
    ι := a.ι
    F := a.F
    c := a.c
    axes := a.axes
    s := a.s
    X := a.X
    G := a.G
    D := a.D
    disk := a.disk
    w := a.w
    fits := a.fits
    τ := a.angles z
    Y := a.array z
    captures := a.captures z
    identifies := hy.trans (a.identify z)
    inner := ho
  }
  v := a.v
  u := a.u
  join := a.join
  Y := a.Y
  f := a.f z
  A := a.A z
  many := a.many
  expression := a.expression z
  target := a.target
  scalar := a.scalar z
  split := a.split

end Chart

end
end SectionConjecture.LogBound.ProductDisks
