import SectionConjecture.LogBound.PriceChange.DepthAtBelts
import SectionConjecture.LogBound.TraceCharts.BeltAllowance
import SectionConjecture.LogBound.PriceChange.GateRate
import SectionConjecture.LogBound.PriceChange.ScheduledFare
import SectionConjecture.LogBound.PriceChange.SplitTerminal

/-!
# Raw pole allowance for a fixed ordered list

Trchoice 6–9, 61–107 and trwindow 209–221. Fix the fare of each
shot before setting the starting day. The two preparation piles count
with multiplicity, independently of the number of visits, markings
and windows. The full terminal allowance is added once.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Arith
open ScalarGates

/-- One ramp and a price for each time step on the same Taylor calendar.
Only the latter repeats. In particular the formula uses the actual time
depth even if it exceeds either of the two other depths. -/
theorem sharedFare_cap {Y K : Type} [Fintype Y] [DecidableEq Y] [Field K] [NumberField K]
    {e : Y → ℕ+} (extra : ℕ) (ramp regular : GrowthBudget K e) (x y t : Y)
    {κ : ℝ} {N b j : ℕ} (cal : PriceBounds.SharedOrders κ N)
    (hk : 2 ≤ κ) (hb : cal.start ≤ b) (W : Y → ℝ) (hW : 0 ≤ W)
    {p : Nat.Primes} {σ : K →+* completedAt (some p)} {n C : ℝ}
    (hn : 0 ≤ n) (hC : 0 ≤ C)
    (hr : ramp.m ≤ axes e x y (1 + 3 * ScalarSteps.Calendar.width cal j b))
    (hw : TimeCost σ t (ScalarSteps.Calendar.width cal j b) n C regular) :
    tick b * (5 * (sharedFare extra ramp regular).pit W) ≤
      signal κ j * (60 * (W x + W y + (extra * n) * W t) / κ ^ 9) := by
  have hm : TimeCost σ t (ScalarSteps.Calendar.width cal j b)
      (extra * n) (extra * C) (regular.dilate extra) := by
    refine ⟨fun z hz => ?_, hw.slope, ?_, ?_⟩
    · rw [GrowthBudget.dilate_m, hw.regular z hz, mul_zero]
    · rw [GrowthBudget.dilate_m, Int.cast_mul, Int.cast_natCast]
      exact (mul_le_mul_of_nonneg_left hw.pole (Nat.cast_nonneg extra)).trans_eq (by ring)
    · rw [GrowthBudget.dilate_b]
      exact (mul_le_mul_of_nonneg_left hw.offset (Nat.cast_nonneg extra)).trans_eq (by ring)
  have cap := splitLast_cap (fun _ : Unit => ramp) (fun _ => regular.dilate extra)
    x y cal hk hb W hW (mul_nonneg (Nat.cast_nonneg extra) hn)
    (mul_nonneg (Nat.cast_nonneg extra) hC) (fun _ => hr) (fun _ => hm)
  rw [splitLast, Finset.sup_const Finset.univ_nonempty,
    Finset.sup_const Finset.univ_nonempty] at cap
  exact cap

end SectionConjecture.LogBound.PriceChange.TerminalBudget

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates PriceChange
open scoped Grid Alphabet Classical Topology

local instance orderedPitSky : InterpolationSystem := recovery.sky

/-- Use the scalar program's own amplitude and multiplier. The installed
cutback can be smaller. The auxiliary depth need not be the one used
in calibration, since the pole is entirely at the scalar cusp. -/
theorem HRead.raw_seed_pit {k η J α : ℝ} (s : Program k η J α) (j : ℕ) {M : ℕ}
    (fit : ModeEstimates.Fit k η s.ℓ.S M) (rate : s.P.cutback s.d ≤ M)
    (charge : MarkedMesh.charge M η ≤ 1) :
    ∀ᶠ i in atTop, ∀ {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
      {v : Moving ι k J α} {A : Type} [Fintype A] (p : A → HRead v)
      {K Y : Type} [Field K] [NumberField K] [Fintype Y]
      (φ : K →+* qbar) (e : Y → ℕ+) (ξ : Bool ↪ Y) (W : Y → ℝ),
      0 ≤ W → e ∘ ξ = CompositeHeights.mesh s.P.e → W (ξ false) = s.ℓ.S false →
      VolumeComparison.tick i * (5 * (HRead.beltSeed p s ξ φ (j + 3) i e).pit W) ≤
        signal k j * (5 * gateAllowance s.prep.meal.menu) := by
  filter_upwards [CuspBudget.wire_signal s.φ s.P s.o s.d M fit charge (j := j) rfl] with i hi
  intro B _ ι _ v A _ p K Y _ _ _ φ e ξ W hW he hc
  let u := s.scalarBudget φ (j + 3) i (s.P.cutback s.d)
  have hsup : HRead.beltSeed p s ξ φ (j + 3) i e ≤ u.rename ξ e := by
    unfold HRead.beltSeed
    exact Finset.sup_le fun _ _ => le_rfl
  have hpit : (HRead.beltSeed p s ξ φ (j + 3) i e).pit W ≤ u.pit (W ∘ ξ) := by
    rw [← GroupBudget.pit_rename u ξ he (show W ∘ ξ = W ∘ ξ from rfl)]
    exact depth_mono_right e hW hsup.1
  have ht := (VolumeComparison.tick_pos i).le
  have hscaled : VolumeComparison.tick i * u.pit (W ∘ ξ) ≤
      (factors s.prep.pile : ℝ) * (2 * signal k j) := by
    dsimp only [u]
    rw [Program.scalarBudget, GrowthBudget.pit_dilate, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [CuspBudget.wire_pit, Function.comp_apply, hc]
    rw [CuspBudget.wire_pit] at hi
    refine le_trans ?_ hi
    have hξ : 0 ≤ s.ℓ.S false := (hW (ξ false)).trans_eq hc
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hξ) ht
    exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ rate) _)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hpit ht).trans hscaled) (by norm_num : (0 : ℝ) ≤ 5)).trans_eq ?_
  rw [gateAllowance_menu, factors_cast]
  ring

end SectionConjecture.LogBound.SeedEstimates.ArchSlice

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J] {b₀ : ℕ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

variable {h₀ : 1 ≤ b₀}
  {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {η : X₁ → Option I₁} {π : C.P.Cover B.ring →+* A₁}
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  {u₁ : Axes.Inputs d₁ E₁ I₁}

open SeedEstimates.ArchSlice
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {R paths frames levels} {ℓ : PrescribedBranch ℂ}
variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
    {Γ₁ Ω Y₁ : Type} [Fintype Γ₁] [Nonempty Γ₁] [Fintype Ω]
    {b₂ : Localization.Away C.P.d →+* k} {χ : k →+* qbar}
    {r₁ : MarkingOrder Γ₁ (fun x : Sol b₂ (C.P.Cover B.ring) => Sol x.toRingHom
      (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2))}
    (labels : Ω ≃ Fin r₁.marks)
    {p₁ : Γ₁ → A₁ →+* qbar} {lifts : ∀ g, Receiver.Lift k₁ (p₁ g) η}
    (e₁ : Y₁ → ℕ+) (W : Y₁ → ℝ)
    (ψ : J₁ ↪ Y₁) (ax : Bool ↪ Y₁)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (hs₁ : W (ψ d₁.sigma) = ℓ.S true) (hc₁ : W (ψ d₁.cusp) = ℓ.S false)

variable (prices : ∀ (x : Ω) (j : B₀ × Fin v.N),
    R.ShotPrice paths frames levels (orderedSheet b₂ χ r₁ (labels x))
      (f j).i h₀ (f j).hi (lifts (r₁.lift (labels x))) π u₁ (e₁ ∘ ψ) ℓ)

open CostedLists OperandSheets PriceChange LeafTemplates Groups
open ShearCalibration AnnularComparison
local instance orderedPointPitSky : InterpolationSystem := recovery.sky

variable [Fintype Y₁]

set_option maxHeartbeats 400000 in
/-- The fixed fare is read once at a reference phase. Neither the
phase nor the embedding enters the price of the pole of a shot.
In particular the arithmetic cap applies to unobserved labels too. -/
theorem orderedPoint_pit {η₀ G₀ : ℝ} (j : ℕ)
    (hk : 1 < κ) (he : 0 < η₀) (hG : 0 ≤ G₀)
    (price : ∀ z, ((30 * (f z).l * ((f z).jets + 1) : ℕ) : ℝ) * ℓ.S false ≤ G₀ * κ)
    (charge : Wire.charge G₀ η₀ ≤ 1) :
    ∀ᶠ i in atTop, ∀ {L₂ : Type} [Field L₂] [NumberField L₂]
      (φ : L₂ →+* qbar) (σ₂ : qbar →+* ℂ) (θ₂ : Y₁ → Circle),
      let p := fun x : Ω => beltRead v f (prices x) σ₂ (W ∘ ψ) hs₁ hc₁ (θ₂ ∘ ψ)
      let q := fun x : Ω => beltChart v f σ₂ e₁ W θ₂ ψ ax hψ (prices x) hs₁ hc₁
      VolumeComparison.tick i * (5 * (HRead.beltPoint p q η₀ φ (j + 3) i e₁).pit W) ≤
        PeriodBounds.signal κ j * (10 * gateAllowance v.prep.meal.menu) := by
  let fixed (y : Ω × (B₀ × Fin v.N)) :=
    ℓ.S false * (((f y.2).wire (prices y.1 y.2) qbar.subtype (W ∘ ψ) hs₁ hc₁
      (fun _ => 1)).gateFare.1 : ℝ)
  obtain ⟨M, hM⟩ := (Set.finite_range fixed).bddAbove
  have hcost := Wire.point_cap hk he charge j
  have hsig := PeriodBounds.signal_pos hk (j + 3)
  have hsize : 0 ≤ DiagramBounds.size v.prep.pile := by
    rw [← factors_cast]
    positivity
  filter_upwards [Wire.raw_pole hk he hG (j + 3) M] with i hi
  intro L₂ _ _ φ σ₂ θ₂ p q
  have hp : VolumeComparison.tick i * (HRead.beltPoint p q η₀ φ (j + 3) i e₁).pit W ≤
      DiagramBounds.size v.prep.pile * ((1 + 4 * G₀) * η₀ * PeriodBounds.signal κ (j + 3)) := by
    refine HRead.beltPoint_pit p q η₀ φ (j + 3) i e₁ W (ax false)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by positivity) ?_
    intro x z
    exact hi ((p x).r z) φ (price z) (hM (Set.mem_range_self (x, z)))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hcost hsize))
    (by norm_num : (0 : ℝ) ≤ 5)).trans_eq ?_
  rw [gateAllowance_menu]
  ring

set_option maxHeartbeats 400000 in
/-- The pit field of Banks.Fits for lastRows, before choosing the
coefficient field, phases, embedding, or last actions. Instantiate
once on each order. The terminal bound may use the actual time depth. -/
theorem orderedRows_pit {η₀ η' G₀ : ℝ} (j : ℕ) (s₀ : SeedEstimates.Program κ η' J₀ ε)
    (ξ : Bool ↪ Y₁) (hW : 0 ≤ W) (mesh : e₁ ∘ ξ = CompositeHeights.mesh s₀.P.e)
    (cusp : W (ξ false) = s₀.ℓ.S false)
    {C₀ : ℝ} (hC : 0 ≤ C₀) (hℓ : ℓ.S false ≤ C₀ * κ)
    {C₂₀ L₁ : ℕ} (size : ∀ z, (f z).l ≤ L₁ ∧ (f z).jets ≤ C₂₀)
    (hG : ((30 * L₁ * (C₂₀ + 1) : ℕ) : ℝ) * C₀ ≤ G₀)
    (he : 0 < η₀) (charge : Wire.charge G₀ η₀ ≤ 1)
    {m₀ : ℕ} (fit : ModeEstimates.Fit κ η' s₀.ℓ.S m₀) (rate : s₀.P.cutback s₀.d ≤ m₀)
    (seed : SeedEstimates.MarkedMesh.charge m₀ η' ≤ 1) :
    ∀ᶠ i in atTop, ∀ {L₂ : Type} [Field L₂] [NumberField L₂]
      (φ : L₂ →+* qbar) (σ₂ : qbar →+* ℂ) (θ₂ : Y₁ → Circle),
      let p := fun x : Ω => beltRead v f (prices x) σ₂ (W ∘ ψ) hs₁ hc₁ (θ₂ ∘ ψ)
      let q := fun x : Ω => beltChart v f σ₂ e₁ W θ₂ ψ ax hψ (prices x) hs₁ hc₁
      ∀ (last : GrowthBudget L₂ e₁) {Z F : ℝ},
        VolumeComparison.tick i * (5 * last.pit W) ≤ PeriodBounds.signal κ j * Z →
        10 * gateAllowance v.prep.meal.menu + 5 * gateAllowance s₀.prep.meal.menu + Z ≤ F →
        VolumeComparison.tick i * (5 * (cutbackPrice η₀ (fun x => (p x).moving)
          (fun x => HRead.scalar s₀ (p x)) q (fun _ => ξ) φ (j + 3) i last).pit W) ≤
          PeriodBounds.signal κ j * F := by
  have hk := (zero_lt_one.trans fit.k_gt).le
  have hG₀ : 0 ≤ G₀ := (mul_nonneg (Nat.cast_nonneg _) hC).trans hG
  have price (z) : ((30 * (f z).l * ((f z).jets + 1) : ℕ) : ℝ) * ℓ.S false ≤ G₀ * κ := by
    have hz : ((30 * (f z).l * ((f z).jets + 1) : ℕ) : ℝ) ≤
        ((30 * L₁ * (C₂₀ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul (Nat.mul_le_mul_left 30 (size z).1)
        (Nat.add_le_add_right (size z).2 1))
    refine (mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hz hC).trans hG) hk
  filter_upwards [orderedPoint_pit v f labels e₁ W ψ ax hψ hs₁ hc₁ prices
    j fit.k_gt he hG₀ price charge, HRead.raw_seed_pit s₀ j fit rate seed] with i hp hs
  intro L₂ _ _ φ σ₂ θ₂ p q last Z F hl allow
  have point := hp φ σ₂ θ₂
  have scalar := hs p φ e₁ ξ W hW mesh cusp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left allow (PeriodBounds.signal_pos fit.k_gt j).le)
  rw [HRead.cutback_eq, GrowthBudget.pit_merge, GrowthBudget.pit_merge,
    add_assoc (10 * gateAllowance v.prep.meal.menu),
    mul_add (5 : ℝ), mul_add (5 : ℝ), mul_add (VolumeComparison.tick i),
    mul_add (VolumeComparison.tick i), mul_add (PeriodBounds.signal κ j),
    mul_add (PeriodBounds.signal κ j)]
  exact add_le_add point (add_le_add scalar hl)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
