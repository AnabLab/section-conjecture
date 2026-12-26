import SectionConjecture.LogBound.BoundaryCosts.SeedSampling
import SectionConjecture.LogBound.BoundaryCosts.TreeSamples
import SectionConjecture.LogBound.PassiveWindows.JointCast
import SectionConjecture.LogBound.PassiveWindows.SpoolCosts

/-!
# Calibration of the paid physical charts

Use the same cast at the moving seed, split scalar, transported scalar
and joint reference. The installation in the two stocks is precisely
that of the sampled chart. We retain the full reading on every lift
before comparing with ranks (trcal 153–189).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts.Physical

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks PriceBounds Schanuel.ThermalPrice
open PassiveWindows FinitePanels

local instance : InterpolationSystem := recovery.sky

open HodgeBounds
open scoped Alphabet
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {k ε η D : ℝ} {w : Regime} {m n P : ℕ}

/-- A comparison on the two base registers of one physical marking.
The single reference can mix them. The same distance estimate works
on every old tray used in the choice of finite representatives. -/
structure Installed (v : ProductDisks.Chart w k P n) (m : ℕ) (ε D : ℝ) where
  x : AuxiliaryCompletion v.F.C v.c.m v.X
  y : AuxiliaryCompletion v.F.C v.c.m v.Y
  z : AuxiliaryCompletion v.F.C v.c.m v.Y
  ref : Hall v.F.C (v.X ◇ v.Y)
  target : v.target = (table v.F.C v.c.l).base v.s.I x
  split : v.split = (table v.F.C v.c.l).base v.v.I z
  joint : ∀ T : Safe v.F.C.mood,
    |dist ((x ⊠ y) ⊠ AuxiliaryCompletion.o v.F.C v.c.m T)
      (AuxiliaryCompletion.put v.c.m (ref ⊠ hallO v.F.C T)) - D * signal k m| ≤
      ε / 64 * signal k m

section Cast

variable [Digit] [OriginalSpaceLaws] {c : GateScale k} [c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
  {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ}

open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)

/-- The joint macroscopic test on a pair of issued seeds. The scalar
centre after transport is `y`. Here the comparison is with the prescribed
full reading. The split centre is used before the moving gate. -/
structure CentreTest (s : Seeds I M w η) (ε D : ℝ) where
  y : c.fuel.A s.Y'
  ray : c.fuel.A (s.Y × s.Y')
  expr : SeedExpr (s.Y × s.Y')
  l : ℝ
  u : ℝ
  nonneg : 0 ≤ l + s.J
  moving : Arena.Caps l u (s.y 0)
  scalar : Arena.Caps l u y
  ray_cap : Arena.Caps l u ray
  value : expr.eval I.G = thaw I.G s.J ray
  reading : |dist (s.y 0 ⊠ y) ray / (ScaleCap.width * √(Real.log k)) - D| ≤ ε / 128

variable {s : Seeds I M w η}

/-- Use a reading from the original common or arc register. Only
the identification of that register with the paired pages is
additive. Internal restriction charts in the expression can be
nonlinear. The wider ray cap need not be uniform in the level. -/
def CentreTest.of_reading {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]
    (i : Z ≃+ (s.Y × s.Y')) (p r : c.fuel.A Z) (y : c.fuel.A s.Y')
    (b : SeedExpr Z) (h : b.eval I.G = thaw I.G s.J r)
    {l u v : ℝ} (hJ : 0 ≤ l + s.J)
    (hx : Arena.Caps l u (s.y 0)) (hy : Arena.Caps l u y)
    (hr : Arena.Caps l v r)
    (hp : dist (s.y 0 ⊠ y) (run i.toEquiv p) / (ScaleCap.width * √(Real.log k)) ≤ ε / 128) :
    CentreTest s ε (dist p r / (ScaleCap.width * √(Real.log k))) where
  y := y
  ray := run i.toEquiv r
  expr := .perm i.toEquiv b
  l := l
  u := max u v
  nonneg := hJ
  moving := hx.mono le_rfl (le_max_left _ _)
  scalar := hy.mono le_rfl (le_max_left _ _)
  ray_cap := (hr.run i).mono le_rfl (le_max_right _ _)
  value := by
    rw [SeedExpr.eval, h, thaw, thaw, ← Arena.run_shift,
      I.G.record_run ((hr.shift s.J).mono hJ le_rfl) i]
  reading := by
    have hl := Real.log_pos (show 1 < k by linarith [c.large])
    have hu : 0 < ScaleCap.width * √(Real.log k) := by
      rw [OAI.AlgebraicGeometry.ZilberPink.Grid.rig_width]
      positivity
    rw [← sub_div, abs_div, abs_of_pos hu, ← dist_run i.toEquiv p r]
    exact (div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) hu.le).trans hp

/-- One event before selecting the finite boards or the passive trays. -/
theorem CentreTest.eventually (t : CentreTest s ε D) (hε : 0 < ε) :
    ∀ᶠ b : (fest I M).Cast in I.season.L, ∀ r, b.n = r + 3 →
      ∀ T : Safe c.fuel.C.mood,
        |dist (JointCast.outputs (fest I M) (fest I s.M') s.d s.d' s.J (s.y 0) t.y b ⊠
          AuxiliaryCompletion.o c.fuel.C c.fuel.Bin T)
          (AuxiliaryCompletion.put c.fuel.Bin
            (JointCast.warm (fest I M) (fest I s.M') s.d s.d' b.n t.expr ⊠
              hallO c.fuel.C T)) - D * signal k r| ≤ ε / 64 * signal k r := by
  have hk : 1 < c.fuel.k := lt_of_lt_of_le (by norm_num) c.large
  have ev := JointCast.padded_comparison (fest I M) (fest I s.M') s.d s.d'
    (heated I M) (heated I s.M') hk (show 0 < ε / 128 by positivity)
    t.nonneg t.moving t.scalar t.ray_cap
    t.expr t.value
  filter_upwards [ev] with b hb r hr
  intro T
  have hR := signal_pos (show 1 < k by linarith [c.large]) r
  refine (abs_sub_le _ _ _).trans ((add_le_add (hb r hr T).le ?_).trans
    (show ε / 128 * signal k r + ε / 128 * signal k r ≤ _ from le_of_eq (by ring)))
  rw [show c.fuel.k = k from rfl, ← sub_mul, abs_mul, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right t.reading hR.le

end Cast

namespace Installed

variable {Γ : Type} {g : Grouped w k n} (lift : Fin g.m → Γ) (X : Γ → ℝ)
  (a : ∀ j, Installed (g.v j) m ε (X (lift j)))

/-- Pad the prescribed joint reference by origins on the chosen
old trays. No approximation depends on their size. -/
def padded {v : ProductDisks.Chart w k P n} (b : Installed v m ε D)
    (t : v.s.Tray) (q : v.v.Tray) :
    Hall v.F.C ((v.X ◇ v.Y) ◇ (v.join.tray t q).reg) :=
  b.ref ⊠ hallO v.F.C (v.join.tray t q).reg

/-- Choose the finite moving and final scalar endpoints together.
For this approximation only, the scalar point to approximate is the
final one. The paid chart and its initial split point stay unchanged. -/
theorem reference {v : ProductDisks.Chart w k P n} (b : Installed v m ε D)
    (t₀ : v.s.Tray) (q₀ : v.v.Tray) (hε : 0 < ε) (hs : 0 < signal k m) :
    ∃ W : SourceReference v,
      (t₀ ≤ W.t ∧ q₀ ≤ W.q ∧ ∃ h : v.join.tray t₀ q₀ ≤ v.join.tray W.t W.q,
        W.w = thru h (b.padded t₀ q₀)) ∧
      dist v.target (v.s.place W.t W.y) ≤ ε / 128 * signal k m ∧
      dist ((table v.F.C v.c.l).base v.v.I b.y) (v.v.place W.q W.b) ≤
        ε / 128 * signal k m ∧
      |W.reading - D * signal k m| ≤ ε / 32 * signal k m := by
  let v' := {v with split := (table v.F.C v.c.l).base v.v.I b.y}
  obtain ⟨t, q, x, y, h, ht, hq, hx, hy, hw⟩ :=
    SourceReference.exists_centres (v := v') b.x b.y b.y b.target rfl t₀ q₀
      (show 0 < ε / 128 * signal k m by positivity)
  let W : SourceReference v := ⟨t, q, x, y, thru h (b.padded t₀ q₀)⟩
  rw [dist_self, zero_add] at hy
  refine ⟨W, ⟨ht, hq, h, rfl⟩, hx.le, hy.le, ?_⟩
  refine (abs_sub_le _ (SourceReference.baseReading (v := v) b.x b.y t₀ q₀ (b.padded t₀ q₀))
    _).trans ?_
  exact (add_le_add (hw (b.padded t₀ q₀)).le
    (b.joint (v.join.tray t₀ q₀).reg)).trans_eq (by ring)

open Schanuel.Pairing WindowErrors SourceReference
attribute [local instance] Arch.nonzero

section Terminal

variable [NeZero P] {v : ProductDisks.Chart w k P n} {p : Factors v} {α : Type}
  {u u' : Term α} (A : Terms u u' p)

/-- Compare the moving gate on the initial product with the reference
gate on the final product. This is the applied transport of trwindow
314–355. In particular there is no smallness requirement on the
distance from the initial scalar point to the final one. -/
def applied (y : Hall v.F.C (v.Y ◇ p.q.reg)) : ℝ :=
  dist (run (restore A.program A.j) (centre v.join p.t p.q p.y p.b).toCell)
    (run A.terminal (centre v.join p.t p.q p.y y).toCell)

/-- The initial scalar point can be used without modification in
the geometric test. Transport the two operands before comparing. -/
theorem geometric_applied (W : SourceReference v) (ht : W.t ≤ p.t) (hq : W.q ≤ p.q)
    (hy : p.y = thru ht W.y) :
    |A.geometric p.b - W.reading| ≤ applied A (thru hq W.b) +
      dist (run A.j (A.y ⊠ A.s)) (W.extend (p := p) ht hq).toCell := by
  let z := (centre v.join p.t p.q p.y (thru hq W.b)).toCell
  let u := run A.j (A.y ⊠ A.s)
  let w := (W.extend (p := p) ht hq).toCell
  have hw : W.reading = dist (run A.terminal z) (run A.terminal w) := by
    unfold z w
    rw [dist_run, Zone.isometry_toCell.dist_eq, hy, W.reading_extend ht hq]
  rw [hw, Terms.geometric, ← A.terminal_active A.y]
  refine (abs_sub_le _ (dist (run A.terminal z) (run A.terminal u)) _).trans
    (add_le_add (abs_dist_sub_le _ _ _) ?_)
  rw [dist_run, dist_run, dist_comm z, dist_comm z]
  exact abs_dist_sub_le _ _ _

/-- Put a scalar cell beside the moving representative with the
same interleaving as in the geometric test. -/
def beside (p : Factors v) (x : Cell v.F.W (v.Y ◇ p.q.reg).post) :
    Cell v.F.W ((v.X ◇ v.Y) ◇ (v.join.tray p.t p.q).reg).post :=
  run (AdmissibleGate.toDoor (weaveG :
    ((v.X ◇ p.t.reg) ◇ (v.Y ◇ p.q.reg)) ⇝ ((v.X ◇ v.Y) ◇ (v.join.tray p.t p.q).reg)))
      (p.y.toCell ⊠ x)

omit [NeZero P] in
theorem beside_hall (y : Hall v.F.C (v.Y ◇ p.q.reg)) :
    beside p y.toCell = (centre v.join p.t p.q p.y y).toCell := by
  rw [centre, Zone.toCell_run, Zone.toCell_pack]
  rfl

/-- Once the two layouts have been aligned on the chosen point, only
the scalar displacement remains. The moving point can be arbitrary. -/
theorem applied_eq (y : Hall v.F.C (v.Y ◇ p.q.reg))
    (x : Cell v.F.W (v.Y ◇ p.q.reg).post)
    (align : run (restore A.program A.j) (beside p p.b.toCell) =
      run A.terminal (beside p x)) :
    applied A y = dist x y.toCell := by
  rw [applied, ← beside_hall, ← beside_hall, align, dist_run, beside, beside,
    dist_run, dist_pack_left]

/-- The shared transport and the two Taylor steps of trcal 449–478.
Both junctions are on the ambient scalar register, and all errors
use the very same split endpoint as the disk comparison. -/
theorem applied_taylor (y : Hall v.F.C (v.Y ◇ p.q.reg))
    (J D₁ D₂ : (v.Y ◇ p.q.reg).post ⇝ (v.Y ◇ p.q.reg).post)
    (x₁ x₂ : Cell v.F.W (v.Y ◇ p.q.reg).post)
    (align : run (restore A.program A.j) (beside p p.b.toCell) =
      run A.terminal (beside p (run (J ⨟ D₁ ⨟ D₂) p.b.toCell))) :
    applied A y ≤ dist (run J p.b.toCell) x₁ + dist (run D₁ x₁) x₂ +
      dist (run D₂ x₂) y.toCell := by
  rw [applied_eq A y _ align, run_seq, run_seq]
  refine (dist_triangle _ (run D₂ x₂) _).trans (add_le_add ?_ le_rfl)
  rw [dist_run]
  exact (dist_triangle _ (run D₁ x₁) _).trans_eq (by rw [dist_run])

end Terminal

variable (t₀ : ∀ j, (g.v j).s.Tray) (q₀ : ∀ j, (g.v j).v.Tray)

/-- Account for the three geometric comparisons in RMS at the original
markings. The final distance error is uniform on these markings. -/
theorem geometric_sum [NeZero g.P] {α : Type} {u v : Term α}
    (W : ∀ j, SourceReference (g.v j)) (f : ∀ j, Factors (g.v j))
    (ht : ∀ j, (W j).t ≤ (f j).t) (hq : ∀ j, (W j).q ≤ (f j).q)
    (hy : ∀ j, (f j).y = thru (ht j) (W j).y)
    (A : ∀ j, Terms u v (f j))
    (hw : ∀ j, |(W j).reading - X (lift j) * signal k m| ≤ ε / 32 * signal k m)
    (ha : Flags.rms (fun j => applied (A j) (thru (hq j) (W j).b)) +
        Flags.rms (fun j => dist (run (A j).j ((A j).y ⊠ (A j).s))
          ((W j).extend (p := f j) (ht j) (hq j)).toCell) ≤
          (3 * ε / 32) * signal k m) :
    ∑ j, ((A j).geometric (f j).b - X (lift j) * signal k m) ^ 2 ≤
      g.m * (ε / 8 * signal k m) ^ 2 := by
  let e j := applied (A j) (thru (hq j) (W j).b)
  let b j := dist (run (A j).j ((A j).y ⊠ (A j).s))
    ((W j).extend (p := f j) (ht j) (hq j)).toCell
  let w j := |(W j).reading - X (lift j) * signal k m|
  let x j := (A j).geometric (f j).b - X (lift j) * signal k m
  have he : Flags.rms x ≤ Flags.rms (e + b + w) := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply sq_le_sq.mpr
    exact (abs_sub_le _ (W j).reading _).trans
      ((add_le_add (geometric_applied (A j) (W j) (ht j) (hq j) (hy j)) le_rfl).trans
        (le_abs_self _))
  have h := (Flags.rms_add (e + b) w).trans (add_le_add ((Flags.rms_add e b).trans ha)
    (rms_le_uniform g.pos (fun _ => abs_nonneg _) hw))
  have h₁ : Flags.rms x ≤ ε / 8 * signal k m := he.trans (h.trans_eq (by ring))
  have h₂ : Flags.rms x ^ 2 ≤ (ε / 8 * signal k m) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2
  rwa [Flags.rms_sq, Flags.meanSq, ← Finset.mul_sum, inv_mul_le_iff₀ (Nat.cast_pos.mpr g.pos)] at h₂

/-- At the selected phase take the actual sampled tree for the moving
array. Keep the initial split point in both scalar fields of the
marked source. Only the comparison after the gate uses the final
scalar representative, including at the lifts lost by rank cutoff. -/
theorem template_costs [NeZero g.P] (hε : 0 < ε) (hs : 0 < signal k m) :
    ∃ (W : ∀ j, SourceReference (g.v j)) (s : ∀ j, ScalarInputs (W j) (ε / 32 * signal k m)),
      (∀ j, t₀ j ≤ (W j).t ∧ q₀ j ≤ (W j).q ∧
        ∃ h : (g.v j).join.tray (t₀ j) (q₀ j) ≤ (g.v j).join.tray (W j).t (W j).q,
          (W j).w = thru h ((a j).padded (t₀ j) (q₀ j))) ∧
      (∀ j, dist (g.v j).target ((g.v j).s.place (W j).t (W j).y) ≤
        ε / 128 * signal k m) ∧
      (∀ j, dist ((table (g.v j).F.C (g.v j).c.l).base (g.v j).v.I (a j).y)
        ((g.v j).v.place (W j).q (W j).b) ≤ ε / 128 * signal k m) ∧
      ∀ (t : ∀ j, (g.v j).s.Tray) (q : ∀ j, (g.v j).v.Tray)
        (ht : ∀ j, (W j).t ≤ t j) (hq : ∀ j, (s j).q ≤ q j)
        (z : UnitAddTorus (Fin n))
        (x : ∀ j, Hall (g.v j).F.C ((g.v j).w.Belt (g.v j).F ◇ (g.v j).X ◇ (t j).reg)),
        let f j := spool (s j) (ht j) (hq j) z (x j)
        let h j := (s j).le.trans (hq j)
        let b j := thru (h j) (W j).b
        let w j := (W j).extend (p := f j) (ht j) (h j)
        ∀ {γ : Type} (E : SignalTerms.Tree γ)
          (y y₀ : ∀ j, γ → Circle → (g.v j).s.P (g.v j).X),
          (∀ j, (f j).TreeSamples z E (y j)) →
          (∀ j θ, E.value (fun l => y₀ j l θ) = (g.v j).f z θ) →
          (∀ j l θ, dist (y j l θ) (y₀ j l θ) ≤ ε / 32 * signal k m) →
          (∑ j, ((f j).program.cost z) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2) ∧
          (∑ j, dist (f j).b (f j).b ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2) ∧
          ∀ {α : Type} {u v : Term α} (A : ∀ j, Terms u v (f j)),
            Flags.rms (fun j => applied (A j) (b j)) +
              Flags.rms (fun j => dist (run (A j).j ((A j).y ⊠ (A j).s)) (w j).toCell) ≤
                (3 * ε / 32) * signal k m →
            ∑ j, ((A j).geometric (f j).b - X (lift j) * signal k m) ^ 2 ≤
              g.m * (ε / 8 * signal k m) ^ 2 := by
  choose W hW ht' hb' hw using fun j => (a j).reference (t₀ j) (q₀ j) hε hs
  let s j := ((W j).scalar_inputs (show 0 < ε / 32 * signal k m by positivity)).some
  refine ⟨W, s, hW, ht', hb', ?_⟩
  intro t q ht hq z x f h b w γ E y y₀ samples target close
  refine ⟨phase_cost_of_realization f z hs (δ₁ := ε / 32) (δ₂ := ε / 32) (δ₃ := ε / 128)
    (δ₄ := ε / 32) ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · exact fun j => (samples j).moving_of_leaves (target j) (close j)
  · intro j
    dsimp [f, spool]
    rw [place_thru]
    exact (s j).scalar_le z
  · intro j
    dsimp [f, spool]
    rw [place_thru]
    exact ht' j
  · intro j
    dsimp [f, spool]
    rw [place_thru]
    exact (s j).split_le
  · linarith
  · simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity
  · exact fun A => geometric_sum lift X W f ht h (fun _ => rfl) A hw

end Installed

section Sampling

variable [Digit] [OriginalSpaceLaws] {e : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
  {s : Seeds I M w η}

/-- The sampling hypotheses of `realize` for a marking, before the
calendar, phase and replica have been selected. -/
structure SamplingData (s : Seeds I M w η) (e : ℝ) where
  power : s.ℓ.S true = k ^ e
  move : ScaledContinuity a.c s.ℓ s.σ s.g s.d s.q s.J s.t
  fixed : ScaledContinuity a.c s.ℓ' s.σ' s.g' s.d' s.q' s.J' s.t'
  priv : ∀ m, ∀ x x' : Torus, x false = x' false →
    ∀ z, act s.ℓ' s.σ' s.g' I x m z = act s.ℓ' s.σ' s.g' I x' m z

/-- Sample both issued seeds, with the specified rotations and roots. -/
def SamplingData.sample (p : SamplingData s e) (v : WindowCalendar w k e)
    (r : ℕ) (b : (fest I M).Cast) (hb : b.n = r + 3) (φ : Phases n) :
    s.Realized b (a.priceBoard v r).board.P n :=
  realize a s v r b hb φ p.power p.move p.fixed (p.priv b.n)

set_option maxHeartbeats 500000 in
/-- On one event the paid disk works with every physical board and
the comparison holds on exactly that board. The group can therefore
be formed before choosing the sample phases. -/
theorem CentreTest.paid (t : CentreTest s ε D) (p : SamplingData s e) (hε : 0 < ε) :
    ∀ᶠ b : (fest I M).Cast in I.season.L,
      ∃ d : s.Disk b, ∀ (v : WindowCalendar w k e) (r : ℕ) (hb : b.n = r + 3)
        (n : ℕ) (φ : Phases n),
        let x := p.sample v r b hb φ
        (x.chart d).R = signal k (r + 3) ∧ Cost.Paid (x.chart d) η ∧
          ∃ h : Installed (x.chart d) r ε D,
            h.ref = JointCast.warm (fest I M) (fest I s.M') s.d s.d' b.n t.expr ∧
            h.x = (fest I M).target s.d s.J b (s.y 0) ∧
            h.y = (fest I s.M').target s.d' s.J b t.y ∧
            h.z = (fest I s.M').target s.d' s.J' b s.y' := by
  filter_upwards [eventually_paid s.moving s.fixed, t.eventually hε] with b hd hc
  obtain ⟨d, hd⟩ := hd
  refine ⟨d, ?_⟩
  intro v r hb n φ x
  have hp := hd r hb (a.priceBoard v r).board.P n x.m x.m' x.v x.put x.wmap x.C x.bills
    x.u x.j x.moves x.put' x.C' x.bills' x.u' x.j' x.θ x.split x.scalar x.private_eq
  have hw := hc r hb
  exact ⟨hp.1, hp.2, ⟨{
    x := (fest I M).target s.d s.J b (s.y 0)
    y := (fest I s.M').target s.d' s.J b t.y
    z := (fest I s.M').target s.d' s.J' b s.y'
    ref := JointCast.warm (fest I M) (fest I s.M') s.d s.d' b.n t.expr
    target := rfl
    split := rfl
    joint := hw
  }, rfl, rfl, rfl, rfl⟩⟩

/-- Intersect the paid tests for all requests and all markings
with any further requirements on the cast. The calendar, the
phase data and the ordering of the windows can still vary. -/
theorem paid_groups {A : Type} [Finite A] {m : A → ℕ} {e : A → ℝ}
    (pos : ∀ i, 0 < m i) (s : ∀ i, Fin (m i) → Seeds I M w η)
    (p : ∀ i j, SamplingData (s i j) (e i))
    (X : ∀ i, Fin (m i) → ℝ) (t : ∀ i j, CentreTest (s i j) ε (X i j)) (hε : 0 < ε)
    {extra : (fest I M).Cast → Prop} (he : ∀ᶠ b in I.season.L, extra b) :
    ∀ᶠ r : ℕ in atTop, ∃ (b : (fest I M).Cast) (hb : b.n = r + 3), extra b ∧
      ∃ d : ∀ i j, (s i j).Disk b,
        ∀ (v : ∀ i, WindowCalendar w k (e i)) (n : ℕ) (φ : ∀ i, Fin (m i) → Phases n)
          (N : A → ℕ) (order : ∀ i, Fin (N i) ≃ Fin (m i) × Fin (a.priceBoard (v i) r).board.P),
          let Q i := Seeds.grouped (fun j => (p i j).sample (v i) r b hb (φ i j))
            (d i) (pos i) (N i) (order i)
          ∀ i j, ((Q i).v j).R = signal k (r + 3) ∧ Cost.Paid ((Q i).v j) η ∧
            ∃ h : Installed ((Q i).v j) r ε (X i j),
              let u := s i j
              h.ref = JointCast.warm (fest I M) (fest I u.M') u.d u.d' b.n (t i j).expr ∧
              h.x = (fest I M).target u.d u.J b (u.y 0) ∧
              h.y = (fest I u.M').target u.d' u.J b (t i j).y ∧
              h.z = (fest I u.M').target u.d' u.J' b u.y' := by
  have h (i : Σ j, Fin (m j)) := (t i.1 i.2).paid (p i.1 i.2) hε
  have hh := he.and (eventually_all.mpr h)
  filter_upwards [(tendsto_add_atTop_nat 3).eventually (I.season.showtime hh)]
    with r ⟨b, hb, hex, hi⟩
  choose d hd using fun i j => hi ⟨i, j⟩
  refine ⟨b, hb, hex, d, ?_⟩
  intro v n φ N order Q i j
  exact hd i j (v i) r hb n (φ i j)

end Sampling
end
end SectionConjecture.LogBound.BoundaryCosts.Physical
