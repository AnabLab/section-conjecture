import SectionConjecture.LogBound.SeedEstimates.PairedLoops
import SectionConjecture.LogBound.SeedEstimates.MarkedBlocks
import SectionConjecture.LogBound.CalibratedSides.Mode
import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.Criterion

/-!
# Endpoints of the two traversals on a marked Hodge block

Use the marking of the selected grade, the scalar grid at weight
zero, and the two endpoint distance tests in units of √(log k).
These inputs precede translation by the common shift.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates Transport.PeriodCalibration
open scoped Grid Alphabet

namespace HodgeState

variable {k : ℝ} {a : ThermalData k} {t : Therm} {J e H r : ℝ}

/-- Choose a common strictly positive distance tolerance before
the scale, the band or the phase. -/
theorem distance_rate (t : Therm) (H : ℝ) (he : 0 < e) :
    ∃ r > 0, t.width * (2 * H + t.width) * (2 * √H * r) ≤ (e/2)^2 := by
  let C := t.width * (2 * H + t.width) * (2 * √H)
  let r := (e/2)^2 / (|C| + 1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, ?_⟩
  rw [← mul_assoc]
  calc
    C * r ≤ (|C| + 1) * r :=
      mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hr.le
    _ = _ := mul_div_cancel₀ _ (by positivity)

/-- Spend half the allowance on the marker error. The remaining
half eventually covers all carries, uniformly over bands of
bounded rank, including all phases and all permitted shifts. -/
theorem bank_at_top (t : Therm) (H : ℝ) (N : ℕ) (he : 0 < e) :
    ∀ᶠ k : ℝ in atTop, ∀ {a : ThermalData k} (b : TensorBand) (W : GridW a t),
      b.rank ≤ N → ∀ J ≤ H,
      Protocol.markerError b.I W b.R ≤ e/10 * √(Real.log k) →
        bank b W J ≤ e/5 * √(Real.log k) := by
  have large := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
    (show 0 < e/10 by positivity)
  filter_upwards [large.eventually_ge_atTop
    (2 * (|H| + t.width) * √((N : ℝ) * Real.log 2))] with k hk a b W h J hj hm
  have ht := t.width_nonneg
  have hb : 2 * (J + t.width) * √(b.rank * Real.log 2) ≤ e/10 * √(Real.log k) := by
    apply le_trans _ hk
    have hj' := hj.trans (le_abs_self H)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    gcongr
  unfold bank
  linarith only [hm, hb]

/-- Carried along the actual single-block partition. The first
summand of the bank is the distance of the weight-zero marker. -/
theorem near_marker (b : TensorBand) (W : GridW a t) (hJ : 0 ≤ J)
    (banked : bank b W J ≤ e/5 * √(Real.log k)) :
    dist (witness b W) (run b.cut.symm (a.c.fuel.A.anchor _ t.l ⊠
      a.c.fuel.A.anchor _ t.u)) + carryCost b.cut (J + t.width) ≤
      e/5 * √(Real.log k) := by
  have := CyclicCoordinates.Claims.holds
  have h := b.rack.echo_step_chop a.c.fuel.A t 0
  rw [TensorBand.rack, duetRack, ArithmeticLayout.solo_echo] at h
  refine (add_le_add ?_ (CalibratedSides.bytes (I := b.n) b.R
    (add_nonneg hJ t.width_nonneg))).trans banked
  exact le_of_eq (congrArg (dist (witness b W)) h.symm)

section Scale

variable {A : Arena} {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]

/-- A normalized error on distances gives a common cost for the
two squared deficits. This argument allows zero width and zero
temperature difference. -/
theorem normalized {x : A X} {lo hi : ℝ} (hc : Caps t.l t.u x)
    (hk : 1 < k) (hj : J ≤ H) (hw : width X ≤ H * Real.log k)
    (hl : 0 ≤ lo) (hh : 0 ≤ hi) (split : width X = lo + hi)
    (hr : 0 ≤ r) (small : t.width * (2 * H + t.width) * (2 * √H * r) ≤ (e/2)^2)
    (low : t.width * √hi ≤ dist x (A.anchor _ t.l) + t.width * (r * √(Real.log k)))
    (high : t.width * √lo ≤ dist x (A.anchor _ t.u) + t.width * (r * √(Real.log k))) :
    ∃ cost : ℝ,
      t.width ^ 2 * (hi - cost) ≤ dist x (A.anchor _ t.l) ^ 2 ∧
      t.width ^ 2 * (lo - cost) ≤ dist x (A.anchor _ t.u) ^ 2 ∧
      t.width * (2 * J + t.width) * cost ≤ (e/2)^2 * Real.log k := by
  have hlog := (Real.log_pos hk).le
  have bound := Real.sqrt_le_sqrt hw
  rw [Real.sqrt_mul' _ hlog] at bound
  have key : width X - hi = lo := by rw [split, add_sub_cancel_right]
  have pay := Payout.of_dist hc hh (by rw [split]; exact le_add_of_nonneg_left hl)
    bound (mul_nonneg hr (Real.sqrt_nonneg _)) low (by rw [key]; exact high)
  refine ⟨_, pay.lower, by simpa only [key] using pay.upper, ?_⟩
  have ht := t.width_nonneg
  calc
    _ ≤ t.width * (2 * H + t.width) *
          (2 * (√H * √(Real.log k)) * (r * √(Real.log k))) := by gcongr
    _ = t.width * (2 * H + t.width) * (2 * √H * r) * Real.log k := by
      linear_combination t.width * (2 * H + t.width) * (2 * √H * r) * Real.sq_sqrt hlog
    _ ≤ _ := mul_le_mul_of_nonneg_right small hlog

end Scale

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Home labels for the principal Hodge reading. -/
def home (W : GridW a t) (v : Smooth V) (K : Region) : a.c.fuel.A (V × Bool → Word K) :=
  (v.roll W).restrict (K.all _)

/-- The column marking acts on the arithmetic labels in the
opposite direction to the renaming in the block. -/
def labels (v : Smooth V) (K : Region) :
    (V × Bool → Word K) ≃+ (V × Bool → Word K) :=
  (renameP K (v.moveZ)⁻¹).symm

theorem home_eq (W : GridW a t) (v : Smooth V) (K : Region) :
    recenter v W K =
      run (labels v K).symm.toEquiv (a.c.fuel.A.shift (home W v K) (-t.l)) := by
  rw [recenter, Smooth.rawSong, a.c.fuel.A.run_shift]
  rfl

variable {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] [NumberField K] {ℓ : PrescribedBranch K}
    {σ : qbar →+* ℂ} {φ : K →+* qbar} {T η D δ : ℝ} {L : ℕ}
    {P : Pool} {o : Extras} {d M : ℕ}
    {paths : ∀ z, MarkedPath.Family P o d (band ι p z)} {z : B × Fin N}

variable (ι R) in
/-- The same choice of smooth data as in `HodgeState.blocks`,
at a single scale. -/
abbrev Marks := Spin → ∀ b (K : Region), R b K.len → Smooth (ι b)

/-- Evaluate all grades. The plan decides which one to read. -/
def songs (W : GridW a t) (v : Marks ι R) (θ : Spin) : BlockStates ι R a.c.fuel.A :=
  fun b K g => recenter (v θ b K g) W K

/-- Work at the grade selected on this wire. -/
abbrev selected (p : Plan R N) (v : Marks ι R) (z : B × Fin N) (θ : Spin) :=
  v θ z.1 (p.bin z).r (p.bin z).g

local notation "span" => Transport.TensorBand.span
local notation "freq" => Transport.TensorBand.tone k η

/-- The two endpoint inequalities before squaring, together with
the actual paths starting at the unrenamed grid state. -/
structure Traversal (W : GridW a t) (v : Marks ι R) (r η : ℝ) (L : ℕ) (D δ : ℝ)
    (z : B × Fin N) (path : MarkedPath.Family P o d (band ι p z)) {S : Bool → ℝ}
    (hr : MarkedPath.Converges path σ S) (θ : Spin) where
  low : t.width * √(width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.high 0))) ≤
    dist (home W (selected p v z θ) (p.bin z).r) (a.c.fuel.A.anchor _ t.l) +
      t.width * (r * √(Real.log k))
  high : t.width * √(width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.low 0))) ≤
    dist (home W (selected p v z θ) (p.bin z).r) (a.c.fuel.A.anchor _ t.u) +
      t.width * (r * √(Real.log k))
  route : CircuitPath a.c.fuel η t D (δ*η) L
    (home W (selected p v z θ) (p.bin z).r) (witness (band ι p z) W)
  marked (n : ℕ) : ∀ᶠ (i : ℕ) in a.c.pod.b.U,
    route.Matches (labels (selected p v z θ) (p.bin z).r).toEquiv n i
      (path (span n) i) σ (evalMarkings σ (P.tint S θ) (hr θ (span n) i))

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

variable [OriginalSpaceLaws] [Arena.Facts] {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {W : GridW a t} {v : Marks ι R}

/-- Paired loops for the Hodge blocks on the actual plan.
The two cuts share the selected marking, and the same marker
bank covers all angles. -/
theorem marked_loops {cost : ℝ} {w : (band ι p z).Signal}
    (h : P.TestedData o d k η σ φ ℓ M)
    (hr : MarkedPath.Converges (paths z) σ ℓ.S)
    (hw : SignalAt a ℓ (σ.comp φ) ((pathMesh paths).gates φ k η) z w cost)
    (hJ : 0 ≤ J) (hj : J ≤ H) (hT : T = t.width) (size : width (p.M ι z) ≤ H * Real.log k)
    (banked : bank (band ι p z) W J ≤ e/5 * √(Real.log k))
    (rate : 0 ≤ r) (small : t.width * (2 * H + t.width) * (2 * √H * r) ≤ (e/2)^2)
    (walk : ∀ θ, Nonempty (Traversal W v r η L D δ z (paths z) hr θ)) :
    ∀ θ, ∃ u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z),
      Nonempty (CalibratedSides.Pair (register ℓ (σ.comp φ)
        ((pathMesh paths).gates φ k η) I (songs W v) J T z) θ t L D e δ u) ∧
      ∀ n, ∀ᶠ i in a.c.pod.b.U, w θ (span n) i (freq n i) = (u n i).val := by
  apply paired_loops h hr hw hJ hT
  intro θ
  obtain ⟨q⟩ := walk θ
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) a.c.large
  obtain ⟨cost, low, high, energy⟩ := normalized q.route.caps.1 hk hj size
    (width_nonneg _) (width_nonneg _) (band ι p z).rack.width_low_high rate small q.low q.high
  exact ⟨⟨_, _, labels (selected p v z θ) (p.bin z).r, home_eq W (selected p v z θ) (p.bin z).r,
    cost, low, high, energy, near_marker _ W hJ banked, q.route, q.marked⟩⟩

end HodgeState

end
end SectionConjecture.LogBound.SeedEstimates
