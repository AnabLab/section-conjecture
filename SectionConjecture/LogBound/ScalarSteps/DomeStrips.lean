import SectionConjecture.LogBound.PassiveWindows.JointCast
import SectionConjecture.LogBound.ScalarSteps.Scale

/-!
# Both strip estimates at the played scalar endpoints

The two depths in the scalar step of trcal 449–475 can be fixed in
the order of the leakage estimate. Apply the compact tail bound to
the recentered states, then charge the distance to the chosen plays.
This keeps the representatives fixed as in pojunction 187–201.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit CAT ShiftedLattice Leakage
open HodgeBounds RecoveryOrders
open PadicSchanuel Polylogarithm
open scoped Alphabet

attribute [local instance] clipTail

/-- A positive depth, fixed before choosing the scale or the cast. -/
def stripDepth (C ε : ℝ) : ℝ := 1 + (4 * C / ε) * C

/-- The extra unit keeps the depth positive even at zero cap. -/
theorem stripDepth_pos {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) : 0 < stripDepth C ε := by
  unfold stripDepth
  positivity

private theorem depth_bound {Y : Type*} [MetricSpace Y] [Space Y] [Tail Y] {x y : Y}
    {C ε R M : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (hm : 0 ≤ M) (hr : M ≤ R)
    (h : Rapid x y (C * M) (ε / 4 * M)) :
    tailNorm x y (R * stripDepth C ε) ≤ R * ε / 2 := by
  let t := 4 * C / ε
  have ht : 0 ≤ t := by unfold t; positivity
  have rate : C / (1 + t) ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have eq : t * ε = 4 * C := div_mul_cancel₀ _ he.ne'
    nlinarith
  have size : t * (C * M) ≤ R * stripDepth C ε := by
    calc
      _ = M * (t * C) := by ring
      _ ≤ R * (1 + t * C) := mul_le_mul hr (le_add_of_nonneg_left zero_le_one)
        (by positivity) (hm.trans hr)
  calc
    _ ≤ C * M / (1 + t) + ε / 4 * M := h.strike t ht size
    _ = (C / (1 + t) + ε / 4) * M := by ring
    _ ≤ (ε / 4 + ε / 4) * R := mul_le_mul (add_le_add_left rate _) hr hm (by positivity)
    _ = R * ε / 2 := by ring

section

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy]
  [Fact (FlagTests.FlagTemplateLaws F.C)] {A : Arena} [A.Fold] (p : F.SynchronizedShift A)
  {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
  {D H ε ρ ζ : ℝ}

/-- Transfer the tail bound to the selected play. Half the extra
allowance pays for the transfer, and half for the compact tail error. -/
theorem played_decay (hk : 1 < F.k) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hw : width X ≤ D * Real.log F.k) {x : p.G X} (hx : p.G.ShearControl x 0 H)
    {a : ∀ c : Visor.Window p, Dome F.C F.Bin (F.page c.n X)}
    (ha : p.season.Plays x a) (he : 0 < ε) :
    ∀ᶠ c : Visor.Window p in p.season.L, Rapid (a c).val (AuxiliaryCompletion.o F.C F.Bin _)
      (40 * H * √D * uMac F.k c.n) (ε * uMac F.k c.n) := by
  have hp := Real.log_pos hk
  filter_upwards [Visor.compactTail hk p hd hh hw (isCompact_singleton (x := x))
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hx) (half_pos he),
    ha.eventually (ε / 2 * √(Real.log F.k)) (by positivity)] with c h hnear
  have h' := h x (Set.mem_singleton x)
  rw [Visor.floorState, ThermalInput.sheet, F.flask_zero] at h'
  apply h'.perturb
  erw [dist_self, add_zero, mac]
  change dist (a c) (c.act x) + _ ≤ _
  exact (add_le_add_left ((div_le_iff₀ (F.unit_pos _)).mp hnear.le) _).trans_eq (by ring)

/-- The strip witness is the clipping of the played representative itself. -/
theorem played_strip (hk : 1 < F.k) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hw : width X ≤ D * Real.log F.k) {x : p.G X} (hx : p.G.ShearControl x 0 H)
    {a : ∀ c : Visor.Window p, Dome F.C F.Bin (F.page c.n X)}
    (ha : p.season.Plays x a) (he : 0 < ε) :
    ∀ᶠ c : Visor.Window p in p.season.L, ∃ z : Visor.Air F c.n X,
      Strip z (AuxiliaryCompletion.o F.C F.Bin _)
        (signal F.k c.n * stripDepth (40 * H * √D) ε) ∧
      dist (a c).val z ≤ signal F.k c.n * ε / 2 := by
  filter_upwards [played_decay p hk hd hh hw hx ha (show 0 < ε / 4 by positivity)] with c h
  have hc : 0 ≤ 40 * H * √D := by positivity
  have hR := signal_pos hk c.n
  have ht := stripDepth_pos hc he
  have hn := (mul_pos hR ht).le
  have le : uMac F.k c.n ≤ signal F.k c.n :=
    div_le_self hR.le (Real.one_le_sqrt.mpr (by norm_num))
  have b := depth_bound hc he (uMac_pos hk c.n).le le h
  rw [tailNorm_clip_def, max_eq_left hn] at b
  exact ⟨_, clip_strip _ _ hn, b⟩

variable {ι : Type} [Finite ι]

/-- Supply one family of auxiliary states, in the order of the arguments
to the scaled marked transport. The points can be indexed by all steps
of a finite calculation, including both endpoints of a single step. -/
def StripApprox (n : ℕ) (y : ι → Dome F.C F.Bin (F.page n X)) (t ε : ℝ) : Prop :=
  ∃ z : ι → Visor.Air F n X,
    (∀ i, Strip (z i) (AuxiliaryCompletion.o F.C F.Bin _) (signal F.k n * t)) ∧
    ∀ i, dist (y i).val (z i) ≤ signal F.k n * ε / 2

/-- All the clips at a fixed depth use the same cast. -/
theorem finite_strips (hk : 1 < F.k) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hw : width X ≤ D * Real.log F.k) {x : ι → p.G X}
    (hx : ∀ i, p.G.ShearControl (x i) 0 H)
    {a : ι → ∀ c : Visor.Window p, Dome F.C F.Bin (F.page c.n X)}
    (ha : ∀ i, p.season.Plays (x i) (a i)) (he : 0 < ε) :
    ∀ᶠ c : Visor.Window p in p.season.L, StripApprox c.n (fun i => a i c)
      (stripDepth (40 * H * √D) ε) ε := by
  filter_upwards [Filter.eventually_all.mpr fun i => played_strip p hk hd hh hw (hx i) (ha i) he]
    with c h
  choose z hz near using h
  exact ⟨z, hz, near⟩

/-- Recenter all the capped states with the prescribed shift before
applying either test. Both depths are independent of the replica level. -/
theorem thawed_strips (hk : 1 < F.k) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (hw : width X ≤ D * Real.log F.k) {J L : ℝ} (hJ : 0 ≤ J) (hL : L + J ≤ H)
    {x : ι → A X} (hx : ∀ i, Arena.Caps 0 L (x i))
    {a : ι → ∀ c : Visor.Window p, Dome F.C F.Bin (F.page c.n X)}
    (ha : ∀ i, p.season.Plays (thaw p.G J (x i)) (a i)) (hr : 0 < ρ) (hz : 0 < ζ) :
    ∀ᶠ c : Visor.Window p in p.season.L,
      StripApprox c.n (fun i => a i c) (stripDepth (40 * H * √D) ρ) ρ ∧
      StripApprox c.n (fun i => a i c) (stripDepth (40 * H * √D) ζ) ζ := by
  let := Arena.Facts.holds
  have hc (i) : Arena.Caps 0 H (A.shift (x i) J) :=
    (thaw_input hJ (hx i)).mono le_rfl hL
  have control (i) : p.G.ShearControl (thaw p.G J (x i)) 0 H :=
    ⟨p.G.record_lower le_rfl (hc i), p.G.record_upper (hc i)⟩
  exact (finite_strips p hk hd hh hw control ha hr).and (finite_strips p hk hd hh hw control ha hz)

end

/-- In source units, the fraction and menu exponent precede the width and
cap bounds. The first depth determines the allowance for the second strip.
Only then are the loop radius and disk tolerances used. On any eligible
input, the eventual comparison still ranges over every chosen play. -/
theorem strip_schedule {ε : ℝ} (s : Shape) (C : ℕ) (he : 0 < ε) :
    ∃ (ρ : ℝ) (K : ℕ), 0 < ρ ∧
      (∀ k : ℝ, 2 ≤ k → ∀ m : ℕ, 3 * 10^6 * (signal k (m + 3) * ρ) ≤ ε * signal k m) ∧
      ∀ D H : ℝ, 0 ≤ D → 0 ≤ H → ∃ ζ : ℝ, 0 < ζ ∧
      ∀ B : ℝ, 0 < B → ∃ τ : ℝ,
        ErrorBudget ρ (stripDepth (40 * H * √D) ρ) (stripDepth (40 * H * √D) ζ)
          (B * 2) ζ τ τ ∧
        ∀ᶠ k : ℝ in atTop, 2 ≤ k ∧ 100 ≤ 2 * ρ * k ^ 9 ∧
          DiskEstimates s C K τ (2 * ρ * k ^ 9) ∧
          ∀ [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy]
            [Fact (FlagTests.FlagTemplateLaws F.C)], F.k = k →
          ∀ {A : Arena} [A.Fold] (p : F.SynchronizedShift A)
            {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X],
            width X ≤ D * Real.log F.k → ∀ {J L : ℝ}, 0 ≤ J → L + J ≤ H →
          ∀ {ι : Type} [Finite ι] (x : ι → A X), (∀ i, Arena.Caps 0 L (x i)) →
          ∀ a : ι → ∀ c : Visor.Window p, Dome F.C F.Bin (F.page c.n X),
            (∀ i, p.season.Plays (thaw p.G J (x i)) (a i)) →
            ∀ᶠ c : Visor.Window p in p.season.L,
              StripApprox c.n (fun i => a i c) (stripDepth (40 * H * √D) ρ) ρ ∧
              StripApprox c.n (fun i => a i c) (stripDepth (40 * H * √D) ζ) ζ := by
  obtain ⟨ρ, hr, fee⟩ := exists_fraction he
  obtain ⟨K, choose⟩ := schedule s C hr
  refine ⟨ρ, K, hr, fee, fun D H hd hh => ?_⟩
  have hc : 0 ≤ 40 * H * √D := by positivity
  obtain ⟨ζ, hz, later⟩ := choose _ (stripDepth_pos hc hr)
  refine ⟨ζ, hz, fun B hb => ?_⟩
  obtain ⟨τ, q, disks⟩ := later _ (stripDepth_pos hc hz) B hb
  refine ⟨τ, q, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), disks] with k hk h
  refine ⟨hk, h.1, h.2, ?_⟩
  intro _ _ F _ _ eq A _ p X _ _ hw J L hJ hL ι _ x hx a ha
  exact thawed_strips p (by rw [eq]; linarith) hd hh hw hJ hL hx ha hr hz

end

end SectionConjecture.LogBound.ScalarSteps
