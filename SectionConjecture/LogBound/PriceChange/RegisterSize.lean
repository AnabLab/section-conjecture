import SectionConjecture.LogBound.MarkedCatalogue.BankDimension
import SectionConjecture.LogBound.PriceChange.BankHeat
import SectionConjecture.LogBound.PriceChange.SeedRate

/-!
# The physical bank at the retained cloud indices

Trmean 37–88 and Proof-TemplateProducts §5. Count the active register
and all amplifier copies by thermal rate. Charge the frequency belt
as one auxiliary factor after counting the whole string.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation Circuit Window VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates MarkedCatalogue
open scoped Topology

variable {k r : ℝ} {j D : ℕ}

/-- Round the real alphabet size up with at most one extra unit of rate. -/
theorem alphabet_bound (hk : 2 ≤ k) (D : ℕ) :
    ∃ A : ℕ, 0 < A ∧ D * Real.log k < Real.log A ∧
      Real.log A ≤ ((D : ℝ) + 1) * Real.log k := by
  have hk₁ : 1 ≤ k := one_le_two.trans hk
  have h : 1 ≤ k ^ D := one_le_pow₀ hk₁
  refine ⟨⌊k ^ D⌋₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [← Real.log_pow]
    apply Real.log_lt_log (zero_lt_one.trans_le h)
    push_cast
    exact Nat.lt_floor_add_one _
  · rw [← Nat.cast_succ, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    exact (add_le_add (Nat.floor_le (zero_le_one.trans h)) h).trans
      (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left hk (zero_le_one.trans h))

variable {s : ThermalScale ℕ} {X : ThermalReg s}

/-- All copies have the same thermal scale, including the active copy. -/
theorem amplified_rate (hx : X.HasRate r) (q : ℕ) :
    (X ◇ ampR X q).HasRate ((1 + (2 : ℝ) ^ q) * r) := by
  have ha : (ampR X q).HasRate ((2 : ℝ) ^ q * r) := by
    induction q with
    | zero => simpa [ampR] using hx
    | succ n ih =>
      rw [pow_succ, mul_right_comm, mul_two]
      exact ih.pair ih
  rw [add_mul, one_mul]
  exact hx.pair ha

private theorem card_of_rate (hk : 2 ≤ k) (he : s.eps = VolumeComparison.tick)
    (hx : X.HasRate r) (hr : r ≤ D * (signal k (j + 3) / k) ^ 2) :
    ∃ A : ℕ, Real.log A ≤ ((D : ℝ) + 1) * Real.log k ∧
      ∀ᶠ b in s.U, Fintype.card (X b) ≤ A ^ (2 ^ (j + 3) * b.succ) := by
  obtain ⟨A, hp, hlo, hhi⟩ := alphabet_bound hk D
  refine ⟨A, hhi, ?_⟩
  have hk₀ : 0 < k := by linarith
  have hlt : r < 2 ^ (j + 3) * Real.log A := by
    refine hr.trans_lt ?_
    rw [div_pow, signal_sq (one_le_two.trans hk)]
    convert mul_lt_mul_of_pos_left hlo (by positivity : (0 : ℝ) < 2 ^ (j + 3)) using 1
    field_simp
  filter_upwards [hx.eventually (ge_mem_nhds hlt)] with b hb
  change s.eps b ^ 2 * Real.log (Fintype.card (X b)) ≤ _ at hb
  rw [he, tick_sq, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < b.succ)] at hb
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)).mp
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact hb.trans_eq (by ring)

/-- A bound for every active thermal register with the specified rate.
The logarithmic allowance for the belt is independent of the copy depth. -/
theorem active_bankSize (hk : 2 ≤ k) (he : s.eps = VolumeComparison.tick)
    (hx : X.HasRate r) (hr : r ≤ D * (signal k (j + 3) / k) ^ 2)
    {P : ℕ} [NeZero P] {m : ℕ → ℕ} [∀ i, NeZero (m i)]
    (hm : ∀ᶠ b in s.U, Real.log (↑(P * m b : ℕ)) ≤ (b.succ : ℝ)) (q : ℕ) :
    ∀ᶠ b in s.U, BankSize k b j (((1 + 2 ^ q) * D : ℕ) + 1 : ℝ)
      ((beltP P m ◇ (X ◇ ampR X q)) b) := by
  obtain ⟨A, ha, hh⟩ := card_of_rate (D := (1 + 2 ^ q) * D) (j := j)
    hk he (amplified_rate hx q) (by
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr (by positivity))
  filter_upwards [hh, hm] with b hb hm'
  refine ⟨A, P * m b, ?_, ha, hm'⟩
  change Fintype.card (Fin (P * m b) × (X ◇ ampR X q) b) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hb

section Sample

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Construction BoundaryCosts Schanuel.ThermalPrice
open LeafLinks PriceBounds BoundaryCosts.Physical
open scoped Grid Alphabet

local instance sizeSky : InterpolationSystem := recovery.sky

variable {w : Regime} {e : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))} {a : ThermalSamples.Sample k U τ T}

/-- The same frequency board used to issue the physical terms is
cheap on the original clock. Restrict the size estimate to the
selected days only after applying the active rate bound. -/
theorem sample_bankSize (cal : WindowCalendar w k e) (m q : ℕ)
    (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {Z : ThermalReg a.c.pod.W.thermalScale} (hz : Z.HasRate r)
    (hr : r ≤ D * (signal k (m + 3) / k) ^ 2) :
    let B := (a.priceBoard cal m).board
    ∀ᶠ i in U, BankSize k (τ i) m (((1 + 2 ^ q) * D : ℕ) + 1 : ℝ)
      ((beltP B.P B.m ◇ (Z ◇ ampR Z q)) (τ i)) := by
  intro B
  have he : a.c.pod.b.eps = VolumeComparison.tick := hs.symm.trans a.c.step
  have hm : ∀ᶠ b in a.c.pod.b.U, Real.log (↑(B.P * B.m b : ℕ)) ≤ (b.succ : ℝ) := by
    filter_upwards [cheap a cal m 2 (by norm_num) 1 one_pos] with b hb
    change a.c.pod.b.eps b ^ (2 : ℝ) * Real.log (Fintype.card (Fin (B.P * B.m b))) ≤ 1 at hb
    rwa [Real.rpow_two, he, tick_sq, Fintype.card_fin,
      inv_mul_le_iff₀ (by positivity : (0 : ℝ) < b.succ), mul_one] at hb
  have h : ∀ᶠ b in a.c.pod.b.U, BankSize k b m (((1 + 2 ^ q) * D : ℕ) + 1 : ℝ)
      ((beltP B.P B.m ◇ (Z ◇ ampR Z q)) b) :=
    active_bankSize a.c.large he hz hr hm q
  rw [a.filter] at h
  exact ThermalSamples.days.mp h

variable [OriginalSpaceLaws] {η ε : ℝ} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {v : Seeds I (melodies k η) w ε}
    (p : SamplingData (a := a) v e) {m n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = m + 3)
    (φ : Phases n) (disk : v.Disk b)

local notation "chart₀" => Seeds.Realized.chart (SamplingData.sample p cal m b hb φ) disk
local notation "movingJob" => job v.ℓ v.g v.d v.q v.J v.t
local notation "scalarJob" => job v.ℓ' v.g' v.d' v.q' v.J' v.t'

/-- The size input for the banks of the two sampled tables with
their Taylor modes and all amplifier copies. Only zero rate is
needed from the intervening modes. -/
theorem seed_bankSize
    (hy : ((v.M' b.n).safe a.c.fuel.C.mood).post.Warm)
    (hyo : a.c.fuel.Bin.ok ((v.M' b.n).safe a.c.fuel.C.mood))
    (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {E : ℕ} (hD : ((movingJob) b.n).Form k b.n D) (hE : ((scalarJob) b.n).Form k b.n E)
    (M : ThermalReg a.c.pod.W.thermalScale) (hm : M.HasRate 0) (q : ℕ) :
    let B := (a.priceBoard cal m).board
    let Z : ThermalReg a.c.pod.W.thermalScale := (chart₀).X.post ◇ M ◇ (chart₀).Y.post
    ∀ᶠ i in U, BankSize k (τ i) m (((1 + 2 ^ q) * (D + E) : ℕ) + 1 : ℝ)
      ((beltP B.P B.m ◇ (Z ◇ ampR Z q)) (τ i)) := by
  intro B Z
  have hx := sample_warm p cal m b hb φ disk
  have hy' := (table_of_modes (c := a.c) I (L := v.M') (n := b.n) hy hyo
    (v.Y' × v.d'.W) v.d'.pile).1
  refine sample_bankSize (a := a) (Z := Z) (D := D + E) cal m q hs
    (hx.hasRate.pair (hm.pair hy'.hasRate)) ?_
  rw [zero_add, ← hb, Nat.cast_add, add_mul]
  exact add_le_add (form_table_rate (c := a.c) I hs hD hx)
    (form_table_rate (c := a.c) I hs hE hy')

open OAI.Analysis.Harmonic CAT
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks LeafPlacement LeafTemplates
open CostedLists PriceRows FinitePanels PeriodBounds.ExactCosts Arith

/-- Count the register of a column in the port coordinates of
the issued code, including the complete frequency board. -/
abbrev Columns.SizedAt {P n : ℕ} [NeZero P] {c : ProductDisks.Chart w k P n}
    {f : Factors c} {z : UnitAddTorus (Fin n)} {R : Type} {m₀ m₁ : Menu} {q : ℕ}
    (j : Columns f z m₀ m₁ R q) (i : c.ι) (b l : ℕ) (d : ℝ) : Prop :=
  BankSize k b l d ((beltP P c.w.m ◇ j.register) i)

attribute [local instance] mask_full Sampling.full

variable {f : Factors ((p.sample cal m b hb φ).chart disk)} {z : UnitAddTorus (Fin n)} {R : Type}
    {m₀ m₁ : Menu} {q : ℕ} {t C ζ : ℝ} {u : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m₀ m₁) u) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    {R₀ : Roof qbar Set.univ} {B : Envelope}

variable {j : Columns f z m₀ m₁ R q}

set_option maxHeartbeats 400000 in
private theorem columns_size (d : ThermalSamples.Companion R₀ a)
    (hm : j.M.HasRate 0) {η' : ℝ} (hη : v.M' b.n = melodies k η' b.n)
    {E : ℕ} (hD : ((movingJob) b.n).Form k b.n D) (hE : ((scalarJob) b.n).Form k b.n E) :
    ∀ᶠ i in U, let day : (chart₀).ι := τ i
      j.SizedAt day (τ i) m (((1 + 2 ^ q) * (D + E) : ℕ) + 1 : ℝ) := by
  have hy : ((v.M' b.n).safe a.c.fuel.C.mood).post.Warm := by
    rw [hη]
    exact melodies_warm a.c η' b.n
  have ho : a.c.fuel.Bin.ok ((v.M' b.n).safe a.c.fuel.C.mood) := by
    rw [hη]
    exact melodies_ok a.c η' b.n
  exact seed_bankSize (a := a) (v := v) p cal hb φ disk hy ho d.step hD hE j.M hm q

set_option maxHeartbeats 400000 in
/-- The bank of the actual digit charts on a common event of the
retained cloud. The companion supplies the day and step identifications,
and the scalar mode equality gives both membership and warmth. The
same physical index works for the clock, flags and port count. -/
theorem seed_bank_bounds (A : j.Charts fit F hc K hz)
    {S : ℝ} (hS : 0 < S) (d : ThermalSamples.Companion R₀ a)
    (hl : ((pairDesign fit F q hc K hz).pair.letters : ℝ) + 2 ≤ B.F)
    (ht : t ≤ k * B.F) (hm : j.M.HasRate 0)
    {η' : ℝ} (hη : v.M' b.n = melodies k η' b.n)
    {E : ℕ} (hD : ((movingJob) b.n).Form k b.n D) (hE : ((scalarJob) b.n).Form k b.n E) :
    ∀ᶠ i in U,
      let day : (chart₀).ι := τ i
      (chart₀).F.W.eps day ≤ VolumeComparison.tick (τ i) ∧
      ((A.code hS).bank day).Heated (units a.c.large (τ i) m) B.F ∧
      j.SizedAt day (τ i) m (((1 + 2 ^ q) * (D + E) : ℕ) + 1 : ℝ) := by
  have hX := columns_size (a := a) (v := v) (f := f) (j := j) p cal hb φ disk d hm hη hD hE
  exact hX.mono fun i hi =>
    ⟨(congrFun (d.step.symm.trans a.c.step) (τ i)).le,
      seed_heated (a := a) (I := I) (M := melodies k η) (s := v) (p := p)
        (cal := cal) (l := m) (b := b) (hb := hb) (φ := φ) (D := disk) (f := f)
        (j := j) (fit := fit) (F := F) (hc := hc) (K := K) (hz := hz)
        (E := B) A hS d hl ht (τ i), hi⟩

end Sample

end
end SectionConjecture.LogBound.PriceChange
