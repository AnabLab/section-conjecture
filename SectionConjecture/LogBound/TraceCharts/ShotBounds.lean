import SectionConjecture.LogBound.TraceCharts.BeltTags
import SectionConjecture.LogBound.TraceCharts.SeedModes
import SectionConjecture.LogBound.PriceChange.WireBudget

/-!
# The issued tone on the common moving cloud

Trmean 217–250 and trmark 465–483. Keep the original day and read the
physical page at replica j + 3. The capped mode count can be smaller
than the moving cutoff. Its upper bound suffices for the whole belt.
The rate after collecting the page uses the original invoice pile.
-/

set_option autoImplicit false
noncomputable section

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

open PriceRows
open Groups Arith
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open SeedEstimates.ArchSlice (Moving)
open scoped Grid Alphabet

local instance shotRateSky : InterpolationSystem := recovery.sky

/-- Compare at every day for which the invoice has been issued. Even
when the page would exceed the cap and the tone falls back to one,
the issued power still bounds the actual order. -/
theorem tone_le_cutoff {κ η ε : ℝ} {r j : ℕ}
    (o : PriceBounds.Cutoffs κ ε r j) (hη : η ≤ ε) :
    TensorBand.tone κ η (j + 3) r ≤ 2 ^ o.moving := by
  change HodgeBounds.Lift.capped 2 r.succ
    (η * √(Real.log κ) / HodgeBounds.Lift.lambda (j + 3) r.succ) ≤ _
  rw [HodgeBounds.Lift.capped]
  split
  · exact Nat.succ_le_of_lt (by positivity)
  rw [HodgeBounds.Lift.count, ite_eq_left (by decide : 1 < (2 : ℕ))]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.clog_le_of_le_pow
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀' (HodgeBounds.Lift.lambda_pos _ r.succ_pos),
    HodgeBounds.Lift.lambda_eq]
  exact (mul_le_mul_of_nonneg_right hη (Real.sqrt_nonneg _)).trans o.lower

/-- The exponential and the charged power in `collected_bounds`. The
readiness of the actual plan identifies its pile before any day is chosen. -/
theorem beltPage_invoice {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε H₀ C₀ : ℝ} (v : Moving ι₀ κ J₀ ε) (hr : Ready κ v.m v.p)
    (hH : 1 ≤ H₀) (hC : 0 ≤ C₀) (C₁ L₁ : ℕ) (hk : 2 ≤ κ) (r j : ℕ) :
    let M := movingRate H₀ C₀ (C₁ + 1) L₁
    let d := units hk r j
    let A := exp (M * d.R / d.lam)
    let ma := DiagramBounds.size v.budget.invoice.recipe.pile * M
    1 ≤ A ∧ A ^ factors v.prep.pile ≤ exp (ma * d.R / d.lam) := by
  intro M d A ma
  have h : 1 ≤ M := movingRate_one hH hC (by positivity) L₁
  have hp : v.prep.pile = v.budget.invoice.recipe.pile :=
    congrArg Recipe.pile (v.budget.issued.sign _ _ _ hr).1
  refine ⟨Real.one_le_exp (div_nonneg
    (mul_nonneg (zero_le_one.trans h) d.R_pos.le) d.lam_pos.le), ?_⟩
  apply le_of_eq
  dsimp only [A, ma]
  rw [← Real.exp_nat_mul, factors_cast, hp, ← mul_div_assoc, ← mul_assoc]

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
variable {H₀ L₀ : ℝ} [DecidableEq J]
local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

variable [Finite Λ₀] {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hi : ∀ i, b₀ ≤ levels i)
  (base : R.M.D.R →+* qbar)

include hi base in
set_option maxHeartbeats 400000 in
/-- Use `(issued t).steps` and `(issued t).jets` from the actual wire
before its price is projected to `Priced`. The cutoff precedes the
choice of program, replica, action, letter, embedding and graph lift.
For the packet take its `ProgramModes`, the active mode and the start
proof from `packetCounts.ready`. At the issued amplitude use `le_rfl`. -/
theorem beltTags_bounds {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    {κ : ℕ} {C₀ : ℝ} (hk : 2 ≤ (κ : ℝ)) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀)
    (hk' : K₀ ≤ C₀ * κ) (C₁ L₁ : ℕ) :
    ∀ᶠ r in atTop,
    ∀ {params : RowLaws.Parameters} {band : Scales.Band} {m : ℕ}
      (plan : ProgramModes params band m κ) (y : band.ProgramMode m)
      (_hy : plan.orders.start ≤ r) (j : ℕ) {η : ℝ}, η ≤ Flags.Amplitude.dyadic y.val.val.2.2 →
    ∀ {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ t, Finite (ι₀ t)]
      {J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
      (f : ∀ t, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p t)),
      (∀ t, (f t).l ≤ L₁ ∧ (f t).jets ≤ C₁) →
    ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ),
      1 < ρ →
      (∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < W t →
        ‖scale e W t z‖ ^ (e t).val < exp (-H₀ * (1 + L₀))) →
      e iσ = 1 → H₀ * (1 + L₀) < W iσ → W iκ = K₀ →
      (∀ t, (e iκ).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f t).i)))) →
    ∀ (u : Towers →+* ℂ) (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ),
      R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b u →
      (∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b u s)) →
    ∀ (τ : qbar →+* ℂ) (θ : Λ → Circle) {N₀ : ℕ} (a : Fin N₀) (t : B₀ × Fin v.N),
      let Z := beltTags v η (j + 3) r f h₀ b τ e W iσ iκ ρ θ u a t
      let A := exp (movingRate H₀ C₀ (C₁ + 1) L₁ * (units hk r j).R / (units hk r j).lam)
      Op Z.val A ∧ Op Z⁻¹.val A := by
  filter_upwards [R.moving_atoms paths frames levels h₀ hi base hP hH hL hK hk hl hC hk'
    (show 0 ≤ (C₁ : ℝ) + 1 by positivity) L₁] with r h
  intro params band m plan y hy j η hη B₀ _ ι₀ _ J₀ ε v f size Λ _ _ e W iσ iκ ρ hρ hr
    hσ hs he hκ u b hb hp τ θ N₀ a t
  obtain ⟨ho, hG, hjet⟩ := mode_orders plan y hy j C₁ L₁ 0
  have ht := tone_le_cutoff (plan.cutoffs y hy j) hη
  refine h j ho hG e W iσ iκ ρ hρ hr hσ hs he u b hb hp
    (BeltSource.atom (f t) κ η (j + 3) r) (hκ t) (size t).1 ?_ τ 1 θ a (0 : Fin 1)
  refine le_trans ?_ (hjet (f t).jets (size t).2).1
  exact add_le_add (Nat.cast_le.mpr ht) (Nat.cast_le.mpr (Nat.mul_le_mul_left (f t).jets ht))

end BlockModel
end SectionConjecture.LogBound.TraceCharts
