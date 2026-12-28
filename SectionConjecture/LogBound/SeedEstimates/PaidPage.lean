import SectionConjecture.LogBound.SeedEstimates.SweepDistance
import SectionConjecture.LogBound.SeedEstimates.SampledFlags
import SectionConjecture.LogBound.SeedEstimates.MarkedLoops
import SectionConjecture.LogBound.SeedEstimates.PlacedGrade

/-!
# The comparison allowance on a marked page

Fxgrid 31–47 and trcal 87–102, 114–189. The rate u is below
the actual cusp exponent c. The disk exponent controlling the
comparison with the central value is independent of both.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open HodgeState Schanuel Circuit Filter Real
open scoped Alphabet Topology

variable {O : VariationTuple} {φ : Transit.Move} {s τ : ℂ}
    {f : O.RayLift φ s τ} {H : Correction O} {r : ℝ}
    {L : TensorBand} {k c u : ℝ} {a : ThermalData k} {t : Therm}
    {W : GridW a t} {e : ℝ} {N : ℕ}

/-- A single event works even if the clean radius or cusp depth
varies on the issued table. -/
theorem clearance_cost (hk : 0 ≤ k) (hc : 1 ≤ c) (speed : u ≤ c)
    (hr : exp (-k/4) ≤ r) {w : ℝ} (hw : w = exp (-c * k)) :
    w / r ≤ exp (-k/4) ∧ halfStep k u * (4 * (w / r)) ≤ 4 * exp (-k/4) := by
  have price : w / r ≤ exp (-c * k + k/4) := by
    rw [hw, show -c * k + k/4 = -c * k - (-k/4) by ring, Real.exp_sub]
    exact div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) hr
  constructor
  · exact price.trans (Real.exp_le_exp.mpr (by nlinarith))
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left price (by norm_num))
      (exp_pos ((u-1/2)*k)).le).trans ?_
    change exp ((u-1/2)*k) * (4 * exp (-c*k + k/4)) ≤ 4 * exp (-k/4)
    rw [mul_left_comm, ← exp_add]
    gcongr
    nlinarith

theorem End.recenter_cost [Current] (V : TensorPresentation O L.n)
    (grid : PairingBounds L V.B W u e N)
    (h : Clear f H r) (hk : 0 ≤ k) (small : exp (-k/4) ≤ 1/8)
    (hc : 1 ≤ c) (speed : u ≤ c) (hr : exp (-k/4) ≤ r)
    (hw : ‖Puiseux.q τ‖ = exp (-c * k)) (p : End f H (Puiseux.q τ)) :
    dist (recenter (V.value f) W L.R) (recenter (p.paid V) W L.R) ≤ 4 * exp (-k/4) := by
  obtain ⟨ratio, price⟩ := clearance_cost hk hc speed hr hw
  rw [recenter, recenter, Arena.dist_shift_shift, dist_comm]
  exact (raw_comparison V grid h ((exp_pos _).trans_le hr) (ratio.trans small) p).trans price

/-- The size of a single fixed page enters this bound. No factor
counting later requests or embeddings is used. -/
theorem eventually_afford (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, 0 ≤ k ∧ exp (-k/4) ≤ 1/8 ∧
      √(J : ℝ) * (4 * exp (-k/4)) ≤ ε/32 * √(log k) := by
  have down : Tendsto (fun k : ℝ => exp (-k/4)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4)))
  have cost := (down.const_mul 4).const_mul √(J : ℝ)
  rw [mul_zero, mul_zero] at cost
  filter_upwards [eventually_ge_atTop (0:ℝ), down.eventually_le_const (by norm_num : 0 < (1:ℝ)/8),
    cost.eventually_le_const (show 0 < ε/32 by positivity),
    tendsto_log_atTop.eventually_ge_atTop 1] with k hk hs paid high
  refine ⟨hk, hs, paid.trans (le_mul_of_one_le_right (by positivity) ?_)⟩
  simpa using sqrt_le_sqrt high

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y]

/-- At a matched pair it suffices to compare the markings before the
two projections of the ordered sample. This includes empty pages. -/
theorem compare_sample [Arena.Facts] (m : SampleProduct ι R Y)
    (direct paid : Flags ι R) {ε : ℝ}
    (bound : √(Nat.card m.src.J : ℝ) * (4 * exp (-k/4)) ≤ ε/32 * √(log k))
    (cost : ∀ b r g, dist (recenter (direct b r g) W r) (recenter (paid b r g) W r) ≤
      4 * exp (-k/4)) :
    dist (m.sample t.width (states W direct)) (m.sample t.width (states W paid)) ≤
      ε/32 * √(log k) :=
  (HodgeState.dist_sample m (by positivity : 0 ≤ 4 * exp (-k/4)) cost).trans bound

open HodgeBounds.DiagramBounds HodgeBounds.FourierGates VolumeComparison

/-- The angle used at a root retains the turn, even when the two
circle factors are projected to different coordinates. -/
theorem matched_injective (S : ℝ) (d : ℕ+) :
    Function.Injective (fun θ : Spin =>
      (swirl S θ, (d : ℕ) * Complex.arg (θ false))) := by
  intro x y h
  have eq := Prod.mk.inj h
  funext j
  cases j
  · apply Subtype.ext
    exact Complex.ext_norm_arg (by simp) (mul_left_cancel₀ (by positivity : ((d : ℕ) : ℝ) ≠ 0)
      eq.2)
  · apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast (exp_pos (-S)).ne' : (exp (-S) : ℂ) ≠ 0) eq.1

/-- The paid values are prescribed on the matched pairs. On the rest
of the parameter set the direct family suffices. The holomorphic
field and the centre are unchanged. -/
theorem on_matched [Arena.Facts] {S C ε : ℝ} (he : 0 < ε) (m : SampleProduct ι R Y)
    (direct : ℂ → ℝ → Flags ι R) (paid : Spin → Flags ι R) (arg : Spin → ℝ)
    (hinj : Function.Injective (fun θ => (swirl S θ, arg θ)))
    {sector : Set ℝ} (y : ℂ → a.c.fuel.A Y)
    (h : SpecAt t.width k S C (ε/32)
      (fun z α => m.sample t.width (states W (direct z α))) y sector)
    (cost : ∀ θ, dist (m.sample t.width (states W (direct (swirl S θ) (arg θ))))
        (m.sample t.width (states W (paid θ))) ≤ ε/32 * √(log k)) :
    ∃ notes : ℂ → ℝ → Flags ι R, (∀ θ, notes (swirl S θ) (arg θ) = paid θ) ∧
      SpecAt t.width k S C (ε/16)
        (fun z α => m.sample t.width (states W (notes z α))) y sector := by
  let loc (θ : Spin) := (swirl S θ, arg θ)
  let source := Function.extend loc paid (Function.uncurry direct)
  have hits (θ : Spin) : source (loc θ) = paid θ := hinj.extend_apply _ _ _
  have larger := h.weaken (C'' := C) (ε' := ε/16) le_rfl (by linarith) (Set.Subset.refl _)
  refine ⟨Function.curry source, hits, larger.holo, larger.caps, ?_, larger.center⟩
  intro z hz α ha
  change dist _ (m.sample t.width (states W (source (z, α)))) ≤ _
  by_cases used : ∃ θ, loc θ = (z, α)
  · obtain ⟨θ, hθ⟩ := used
    rw [← hθ, hits]
    have d := cost θ
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hθ
    rw [h₁, h₂] at d
    exact (dist_triangle _ _ _).trans ((add_le_add (h.circle _ hz _ ha) d).trans_eq (by ring))
  · rw [show source (z, α) = direct z α from Function.extend_apply' _ _ _ used]
    exact larger.circle _ hz _ ha

open ArchSlice.Wire.Letters

/-- The change from the issued frame to the nominated frame cancels
from both sides. It can depend on the grade but does not have to be
chosen again at the tip. -/
theorem placed_dist {I : Type} [Fintype I] [DecidableEq I] (d : GL I ℤ_[2])
    (x y : Smooth I) (K : Region) :
    dist (recenter (placed d x) W K) (recenter (placed d y) W K) =
    dist (recenter x W K) (recenter y W K) := by
  let e := AddEquiv.refl (DigitWindows.CTag I K)
  rw [← dist_run ((renameP K d).trans e).toEquiv, placed_emit, placed_emit, dist_run]

/-- Simultaneous substitution on every occurrence of the moving page.
Use the same fixed change for all angles of each grade. -/
theorem on_issued [Arena.Facts] {S C ε : ℝ} (he : 0 < ε) (m : SampleProduct ι R Y)
    (d : ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2])
    (direct : ℂ → ℝ → Flags ι R) (paid : Spin → Flags ι R) (arg : Spin → ℝ)
    (hinj : Function.Injective (fun θ => (swirl S θ, arg θ)))
    {sector : Set ℝ} (y : ℂ → a.c.fuel.A Y)
    (h : SpecAt t.width k S C (ε/32)
      (fun z α => m.sample t.width
        (states W fun b K q => placed (d b K q) (direct z α b K q))) y sector)
    (bound : √(Nat.card m.src.J : ℝ) * (4 * exp (-k/4)) ≤ ε/32 * √(log k))
    (cost : ∀ θ b K q, dist (recenter (direct (swirl S θ) (arg θ) b K q) W K)
      (recenter (paid θ b K q) W K) ≤ 4 * exp (-k/4)) :
    ∃ notes : ℂ → ℝ → Flags ι R,
      (∀ θ b K q, notes (swirl S θ) (arg θ) b K q = placed (d b K q) (paid θ b K q)) ∧
      SpecAt t.width k S C (ε/16)
        (fun z α => m.sample t.width (states W (notes z α))) y sector := by
  let place (z : Flags ι R) : Flags ι R := fun b K q => placed (d b K q) (z b K q)
  have charge (θ : Spin) (b : B) (K : Region) (q : R b K.len) :=
    (placed_dist (W := W) (d b K q) (direct (swirl S θ) (arg θ) b K q)
      (paid θ b K q) K).trans_le (cost θ b K q)
  obtain ⟨notes, hits, disk⟩ := on_matched he m (fun z α => place (direct z α))
    (fun θ => place (paid θ)) arg hinj y h (fun θ => compare_sample m _ _ bound (charge θ))
  exact ⟨notes, fun θ b K q => by rw [hits], disk⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
