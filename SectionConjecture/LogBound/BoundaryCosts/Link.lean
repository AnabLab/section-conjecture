import SectionConjecture.LogBound.BoundaryCosts.PhysicalCalibration
import SectionConjecture.LogBound.JointPlan.Centres.Readings
import SectionConjecture.LogBound.SeedEstimates.SampledFlags

/-!
# A full reading at one marked pair of seeds

First undo the active register identification on the nominated
pair and restore the common shift. This puts the comparison on
the same register as the original product. Pay the two preparation
errors separately. The split scalar is used for the initial cap
and the final scalar is used for the distance to the reference.

See trcal 114–189 and trwindow 118–133.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

section
variable {k : ℝ} {c : GateScale k} [c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
  {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
  {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]

/-- A comparison with the full product at this lift, for one marking.
The split scalar on the initial disk remains `s.y'`. -/
structure Link (s : Seeds I M w α) (x : c.fuel.A Z) (η : ℝ) where
  e : Z ≃+ (s.Y × s.Y')
  v : c.fuel.A s.Y'
  pos : 0 ≤ s.J
  moving : Arena.Caps 0 ScaleCap.width (s.y 0)
  split : Arena.Caps 0 ScaleCap.width s.y'
  transported : Arena.Caps 0 ScaleCap.width v
  pair : dist (s.y 0 ⊠ v) (run e.toEquiv (c.fuel.A.shift x (-ScaleCap.l))) /
    (ScaleCap.width * √(Real.log k)) ≤ η / 128

/-- Translate both operands by the same amount before installing
the reference expression in the paired register. -/
def Link.test {s : Seeds I M w α} {x r : c.fuel.A Z} {η : ℝ}
    (l : Link s x η) {n t : ℕ} (hr : ProbeReadings.AtDepth n t r) :
    Physical.CentreTest s η (dist x r / (ScaleCap.width * √(Real.log k))) := by
  let q := hr.choose
  have hq : q.ray c.fuel.A ScaleCap.l (t * ScaleCap.width) = r := hr.choose_spec.2
  have hs : 0 ≤ (t : ℝ) * ScaleCap.width := by rw [rig_width]; positivity
  have hJ : 0 ≤ 0 + s.J := by simpa using l.pos
  have hu := q.caps_ray I.G 0 hs
  have hx := q.eval_thaw I.G hJ hs
  rw [← c.fuel.A.dist_shift_shift x r (-ScaleCap.l)]
  have he : c.fuel.A.shift r (-ScaleCap.l) = q.ray c.fuel.A 0 (t * ScaleCap.width) := by
    rw [← hq, FlagMetric.RayCharts.shift_ray, add_neg_cancel]
  rw [he]
  exact Physical.CentreTest.of_reading l.e _ _ l.v _ hx hJ l.moving l.transported
    hu.choose_spec l.pair

namespace Link

section Band

variable {A : Arena} {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

/-- Put the nominated pair back on the original band. This is
the register used by the ordinary product and its transfer. -/
def restore (e : D ≃+ E × F) (u : A E) (v : A F) : A D :=
  A.shift (run e.symm.toEquiv (u ⊠ v)) ScaleCap.l

theorem dist_restore (e : D ≃+ E × F) (u : A E) (v : A F) (x : A D) :
    dist (restore e u v) x =
      dist (u ⊠ v) (run e.toEquiv (A.shift x (-ScaleCap.l))) := by
  rw [restore, ← A.dist_shift_shift _ x (-ScaleCap.l), A.shift_shift, add_neg_cancel,
    A.shift_zero, ← dist_run e.toEquiv]
  exact congrArg (fun y => dist y _) (run_inv' e.toEquiv (u ⊠ v))

/-- The two costs on the marked pages can be paid separately.
The final error is on the full band and is independent of any ray. -/
theorem dist_pair (e : D ≃+ E × F) (u y : A E) (v z : A F) (x : A D) :
    dist (y ⊠ z) (run e.toEquiv (A.shift x (-ScaleCap.l))) ≤
      dist y u + dist z v + dist (restore e u v) x := by
  rw [dist_restore]
  exact (dist_triangle _ (u ⊠ v) _).trans (add_le_add (dist_pack_le ..) le_rfl)

end Band

variable {s : Seeds I M w α} {η : ℝ} {x : c.fuel.A Z}

/-- Use the centre cap of the issued disk and the split cap
of the constant seed. A separate estimate compares the centre at
zero with the nominated specialized state. -/
def of_disk {S C ε T T' : ℝ} {a : ℂ → ℝ → c.fuel.A s.Y} {sector : Set ℝ}
    (e : Z ≃+ (s.Y × s.Y')) (v : c.fuel.A s.Y') (pos : 0 ≤ s.J)
    (disk : SpecAt T k S C ε a s.y sector) (hT : T ≤ ScaleCap.width)
    (split : Arena.Caps 0 T' s.y') (hT' : T' ≤ ScaleCap.width)
    (final : Arena.Caps 0 ScaleCap.width v) (u : c.fuel.A s.Y) (v₀ : c.fuel.A s.Y')
    (room : dist (s.y 0) u + dist v v₀ + dist (restore e u v₀) x ≤
      η / 128 * (ScaleCap.width * √(Real.log k))) : Link s x η where
  e := e
  v := v
  pos := pos
  moving := (disk.caps 0 (specDom_zero S)).mono le_rfl hT
  split := split.mono le_rfl hT'
  transported := final
  pair := by
    have hk := Real.log_pos (show 1 < k by linarith [c.large])
    have h : 0 < ScaleCap.width * √(Real.log k) := by rw [rig_width]; positivity
    exact (div_le_iff₀ h).mpr ((dist_pair e u _ v₀ _ x).trans room)

/-- Four equal allowances for the moving centre, the Taylor target,
the active register identification and the measured product. An exact
identification costs zero. All four comparisons use the supplied
witnesses, including the final scalar point. -/
def of_blocks {S C ε T T' : ℝ} {a : ℂ → ℝ → c.fuel.A s.Y} {sector : Set ℝ}
    (e : Z ≃+ (s.Y × s.Y')) (v : c.fuel.A s.Y') (pos : 0 ≤ s.J)
    (disk : SpecAt T k S C ε a s.y sector) (hT : T ≤ ScaleCap.width)
    (split : Arena.Caps 0 T' s.y') (hT' : T' ≤ ScaleCap.width)
    (final : Arena.Caps 0 ScaleCap.width v) (u : c.fuel.A s.Y) (v₀ : c.fuel.A s.Y')
    (p : c.fuel.A Z)
    (move : dist (s.y 0) u ≤ η / 512 * (ScaleCap.width * √(Real.log k)))
    (endpoint : dist v v₀ ≤ η / 512 * (ScaleCap.width * √(Real.log k)))
    (place : dist (u ⊠ v₀) (run e.toEquiv (c.fuel.A.shift p (-ScaleCap.l))) ≤
      η / 512 * (ScaleCap.width * √(Real.log k)))
    (product : dist p x ≤ η / 512 * (ScaleCap.width * √(Real.log k))) : Link s x η := by
  refine of_disk e v pos disk hT split hT' final u v₀ ?_
  have hx := dist_triangle (restore e u v₀) p x
  rw [dist_restore e u v₀ p] at hx
  linarith

section Sampled

open OAI.AlgebraicGeometry.ZilberPink LimitStates
open Transport SectionConjecture.LogBound.SeedEstimates

local instance : FullBandLaws := FullBandLaws.holds

variable {B : Type} {ι : B → Type} {R : B → ℕ → Type}
    [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]

/-- Pass from the final marked flags to the actual projected scalar.
The feed error is paid before restricting and taking the subquotient.
The split assignment is unchanged. -/
def of_sample {S C ε T T' : ℝ} {a : ℂ → ℝ → c.fuel.A s.Y} {sector : Set ℝ}
    (e : Z ≃+ (s.Y × s.Y')) (pos : 0 ≤ s.J)
    (disk : SpecAt T k S C ε a s.y sector) (hT : T ≤ ScaleCap.width)
    (split : Arena.Caps 0 T' s.y') (hT' : T' ≤ ScaleCap.width)
    (u : c.fuel.A s.Y) (v₀ : c.fuel.A s.Y')
    {t : Therm} (ht : t.width ≤ ScaleCap.width)
    (ω : ℤ → ComplexState c.fuel.A t Unit) (m : SampleProduct ι R s.Y')
    (f g : HodgeState.Flags ι R) {δ : ℝ} (hd : 0 ≤ δ)
    (mark : ∀ b r j, (f b r j).m = (g b r j).m)
    (close : ∀ b r j, dist ((f b r j).roll ω) ((g b r j).roll ω) ≤ δ)
    (room : dist (s.y 0) u + (√(Nat.card m.src.J : ℝ) * δ +
        dist (m.sample t.width (HodgeState.states ω g)) v₀) + dist (restore e u v₀) x ≤
      η / 128 * (ScaleCap.width * √(Real.log k))) : Link s x η :=
  of_disk e (m.sample t.width (HodgeState.states ω f)) pos disk hT split hT'
    ((HodgeState.cap_sample ω m f).mono le_rfl ht) u v₀
    ((add_le_add (add_le_add le_rfl ((dist_triangle _ _ _).trans
      (add_le_add (HodgeState.sample_flags ω m hd mark close) le_rfl))) le_rfl).trans room)

end Sampled

end Link

end

end SectionConjecture.LogBound

end
