import SectionConjecture.LogBound.TraceCharts.OrderedBelt
import SectionConjecture.LogBound.TraceCharts.RepeatPrice
import SectionConjecture.LogBound.PriceChange.SeedSlopes

/-!
# Arithmetic slopes of the two ordered H belts

Trchoice 34–107. Take the local suprema over wires and occurrences before
averaging over embeddings. The lead and common belts can have different
coordinate sets and different coefficient fields.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.HRead

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates PriceChange OperandCosts
open CompositeHeights (Airy)
open scoped Grid Alphabet Classical BigOperators

local instance beltSlopeSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J α η' : ℝ} {v : Moving ι k J α}
    {A Y K : Type} [Fintype A] [Field K] [NumberField K]
    (p : A → HRead v) (q : ∀ a, (p a).moving.Chart Y)
    (η : ℝ) (s : Program k η' J α) (χ : Bool ↪ Y)
    (φ : K →+* qbar) (n i : ℕ) (e : Y → ℕ+)

/-- Moving and scalar parts of the arithmetic price, before the last actions. -/
def beltPoint : GrowthBudget K e :=
  Finset.univ.sup fun a =>
    ((p a).moving.chartBudget η (q a) φ n i).rename (Function.Embedding.refl _) e

def beltSeed : GrowthBudget K e :=
  Finset.univ.sup fun a =>
    ((HRead.scalar s (p a)).scalarBudget φ n i (s.P.cutback s.d)).rename χ e

theorem cutback_eq (last : GrowthBudget K e) :
    cutbackPrice η (fun a => (p a).moving) (fun a => HRead.scalar s (p a))
      q (fun _ => χ) φ n i last =
    (beltPoint p q η φ n i e).merge ((beltSeed p s χ φ n i e).merge last) := rfl

theorem cutback_zero :
    cutbackPrice η (fun a => (p a).moving) (fun a => HRead.scalar s (p a))
      q (fun _ => χ) φ n i (0 : GrowthBudget K e) =
    (beltPoint p q η φ n i e).merge (beltSeed p s χ φ n i e) := by
  rw [cutback_eq, GrowthBudget.merge_zero]

/-- The two offsets of a fixed list of fares can be chosen before the
coefficient field, placements, replica and arithmetic day. -/
def beltPointOffset : ℝ :=
  ∑' b : Option Nat.Primes, Finset.univ.fold max 0 fun a : A =>
    (factors v.prep.pile : ℝ) *
      Finset.univ.fold max 0 fun j => ((p a).moving.r j).gateFare.2.envelope.choose b

theorem beltPoint_offset :
    (beltPoint p q η φ n i e).offset = beltPointOffset p := by
  have h (b : Option Nat.Primes) (σ : K →+* completedAt b) :
      (beltPoint p q η φ n i e).b b σ =
        Finset.univ.fold max 0 fun a : A =>
          (factors v.prep.pile : ℝ) *
            Finset.univ.fold max 0 fun j => ((p a).moving.r j).gateFare.2.envelope.choose b := by
    simp only [beltPoint, maximum_b, GrowthBudget.rename_b, Moving.chartBudget,
      Moving.Chart.budget, GrowthBudget.dilate_b]
    all_goals rfl
  exact offset_of_constant _ _ h

theorem beltSeed_offset :
    (beltSeed p s χ φ n i e).offset =
      ∑' b : Option Nat.Primes, Finset.univ.fold max 0 fun _ : A =>
        (factors s.prep.pile : ℝ) * (s.P.fare s.o s.d).2.envelope.choose b := by
  have h (b : Option Nat.Primes) (σ : K →+* completedAt b) :
      (beltSeed p s χ φ n i e).b b σ =
        Finset.univ.fold max 0 fun _ : A =>
          (factors s.prep.pile : ℝ) * (s.P.fare s.o s.d).2.envelope.choose b := by
    exact maximum_b (fun a => ((HRead.scalar s (p a)).scalarBudget φ n i
      (s.P.cutback s.d)).rename χ e) b σ Finset.univ
  exact offset_of_constant _ _ h

omit [Fintype A] in
/-- This comparison also works before the choices of a sample and a calibration. -/
private theorem chart_at (a : A) (y : Y) (P : Airy qbar)
    (h : ∀ j x, (q a).wire j x = y → ∀ ξ : Emb qbar,
      x ∉ ((p a).moving.r j).zeroSlots ξ.base → ((p a).moving.r j).v.s ξ ≤ P ξ)
    (b : Option Nat.Primes) (σ : K →+* completedAt b) :
    ((p a).moving.chartBudget η (q a) φ n i).h b σ y ≤ P.press φ (Emb.ofCompleted b σ) := by
  rw [Moving.chartBudget, Moving.Chart.budget, GrowthBudget.dilate_h]
  refine (h_sup_le_airy _ y (fun _ => P.press φ) ?_ b σ).trans ?_
  · intro j c τ
    rw [Moving.Chart.renamed, GrowthBudget.rename_h]
    by_cases hx : y ∈ Set.range ((q a).wire j)
    · obtain ⟨x, rfl⟩ := hx
      rw [pad_apply]
      exact ((p a).moving.r j).wireBudget_h_le φ _ x P (h j x rfl) c τ
    · rw [pad_off _ _ hx]
      exact (P.press φ).nonneg _
  · exact airyMax_le _ _ ((P.press φ).nonneg _) (fun _ => le_rfl)

/-- One price for a coordinate across the original occurrence table. -/
theorem beltPoint_slope (y : Y) (P : Airy qbar)
    (h : ∀ a j x, (q a).wire j x = y → ∀ ξ : Emb qbar,
      x ∉ ((p a).moving.r j).zeroSlots ξ.base → ((p a).moving.r j).v.s ξ ≤ P ξ) :
    (beltPoint p q η φ n i e).slope y ≤ Emb.mean qbar P.val := by
  unfold beltPoint
  refine slope_sup_le_airy _ _ φ (fun _ => P.press φ) P ?_ (fun _ ξ => P.press_le φ ξ)
  intro a b σ
  rw [GrowthBudget.rename_h, show y = (Function.Embedding.refl Y) y from rfl, pad_apply]
  exact chart_at p q η φ n i a y P (h a) b σ

/-- The pole charge also uses one maximum. The preparation pile is
the only multiplicity. For orderedBelt all three placement equations
are definitional. -/
theorem beltPoint_pit [Fintype Y] (S : Y → ℝ) (x : Y)
    (hx : ∀ a, (q a).axis false = x) (he : ∀ a, e = (q a).e)
    (hS : ∀ a, S = (q a).S) {r cap : ℝ} (hc : 0 ≤ cap)
    (hp : ∀ a j, r * (((p a).moving.r j).wireBudget φ (TensorBand.tone k η n i)).pit
      ((p a).moving.r j).W ≤ cap) :
    r * (beltPoint p q η φ n i e).pit S ≤ DiagramBounds.size v.prep.pile * cap := by
  let wires (a : A) (j : B × Fin (p a).moving.N) :=
    ((p a).moving.r j).wireBudget φ (TensorBand.tone k η n i)
  have pole (a : A) : ∀ j z, z ≠ ((p a).moving.r j).axis false →
      (wires a j).m z = 0 := by
    intro j z hz
    dsimp only [wires]
    rw [Wire.wireBudget_pole, ← ((p a).moving.r j).cusp, pin, Pi.single_eq_of_ne hz]
  have hn : 0 ≤ DiagramBounds.size v.prep.pile * cap := by
    rw [← factors_cast]
    exact mul_nonneg (Nat.cast_nonneg _) hc
  unfold beltPoint
  refine pit_sup_one_axis _ x ?_ hn ?_ Finset.univ
  · intro a
    exact GroupBudget.rename_one_axis ((p a).moving.chartBudget η (q a) φ n i)
      (Function.Embedding.refl Y) e (x := (q a).axis false) (hx a)
      ((q a).budget_axis (wires a) v.prep.pile (pole a))
  · intro a
    rw [GroupBudget.pit_rename (e := e) (S := S)
      ((p a).moving.chartBudget η (q a) φ n i) (Function.Embedding.refl Y) (he a) (hS a),
      Moving.chartBudget]
    exact (congrArg (r * ·) ((q a).pit_eq (wires a) (p a).moving.prep.pile (pole a))).le.trans
      ((p a).moving.pit_commonBudget_cusp (wires a) (p a).moving.prep.pile (pole a) hc (hp a))

theorem beltSeed_cusp :
    (beltSeed p s χ φ n i e).slope (χ false) ≤ Emb.mean qbar s.P.w.s.val := by
  unfold beltSeed
  refine slope_sup_le_airy _ _ φ (fun _ => s.P.w.s.press φ) s.P.w.s ?_
    (fun _ ξ => s.P.w.s.press_le φ ξ)
  intro a b σ
  rw [GrowthBudget.rename_h, pad_apply, Program.scalarBudget, GrowthBudget.dilate_h,
    CuspBudget.wire_h_false]
  exact le_rfl

theorem beltSeed_off {y : Y} (hy : y ≠ χ false) :
    (beltSeed p s χ φ n i e).slope y = 0 := by
  refine le_antisymm ?_ ((beltSeed p s χ φ n i e).slope_nonneg y)
  unfold beltSeed
  refine (slope_sup_le_sum _ _).trans (le_of_eq (Finset.sum_eq_zero fun a _ => ?_))
  by_cases hx : y ∈ Set.range χ
  · obtain ⟨b, rfl⟩ := hx
    cases b
    · exact (hy rfl).elim
    · rw [slope_rename, Program.scalarBudget, slope_dilate]
      simp only [GrowthBudget.slope, CuspBudget.wire_zero]
      simp
  · exact slope_rename_off _ _ _ hx

/-- These are the first two inequalities in Charges.Pays, and all the
slope tests on the internal belt. -/
theorem belt_axes {g X T D : ℝ} (y : Y)
    (point : AxisCharge g X T ((beltPoint p q η φ n i e).slope y) D)
    (seed : y = χ false → AxisCharge g X T (Emb.mean qbar s.P.w.s.val) D) :
    AxisCharge g X T ((beltPoint p q η φ n i e).slope y) D ∧
    AxisCharge g X T ((beltSeed p s χ φ n i e).slope y) D := by
  refine ⟨point, ?_⟩
  by_cases hy : y = χ false
  · rw [hy]
    exact (seed hy).of_le (beltSeed_cusp p s χ φ n i e)
  · rw [beltSeed_off p s χ φ n i e hy]
    exact point.of_le ((beltPoint p q η φ n i e).slope_nonneg y)

/-- A numerical comparison using the issued Tate pool at its own cusp.
The multiplier may be chosen separately at each variable. -/
theorem belt_axes_of_cost {g X T D cost u : ℝ} (y : Y)
    (point : (beltPoint p q η φ n i e).slope y ≤ cost)
    (hu : 1 ≤ u) (ht : 0 < T) (hd : u * T ≤ g * D)
    (price : cost + 1 ≤ g * (u * X))
    (seed : y = χ false → ∃ (d m : ℕ) (H : ℝ),
      s.P.Charged d H m ∧ (m : ℝ) + 1 ≤ g ∧ H ≤ u * X) :
    AxisCharge g X T ((beltPoint p q η φ n i e).slope y) D ∧
    AxisCharge g X T ((beltSeed p s χ φ n i e).slope y) D := by
  have pos := mul_pos (zero_lt_one.trans_le hu) ht
  refine belt_axes p q η s χ φ n i e y
    ⟨u, hu, pos, (add_le_add point le_rfl).trans price, hd⟩ ?_
  intro hy
  obtain ⟨d, m, H, h, hm, hH⟩ := seed hy
  refine ⟨u, hu, pos, ?_, hd⟩
  calc
    _ ≤ m * H + H := add_le_add h.low h.budget
    _ = ((m : ℝ) + 1) * H := by rw [add_mul, one_mul]
    _ ≤ g * (u * X) := mul_le_mul hm hH (zero_le_one.trans h.budget)
      ((by positivity : 0 ≤ (m : ℝ) + 1).trans hm)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.HRead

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
    (σ₁ : qbar →+* ℂ)
    {Γ₁ Ω Y₁ : Type} [Fintype Γ₁] [Nonempty Γ₁] [Fintype Ω]
    {b₂ : Localization.Away C.P.d →+* k} {χ : k →+* qbar}
    {r₁ : MarkingOrder Γ₁ (fun x : Sol b₂ (C.P.Cover B.ring) => Sol x.toRingHom
      (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2))}
    (labels : Ω ≃ Fin r₁.marks)
    {p₁ : Γ₁ → A₁ →+* qbar} {lifts : ∀ g, Receiver.Lift k₁ (p₁ g) η}
    (e₁ : Y₁ → ℕ+) (W : Y₁ → ℝ) (θ : Y₁ → Circle)
    (ψ : J₁ ↪ Y₁) (ax : Bool ↪ Y₁)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (hs₁ : W (ψ d₁.sigma) = ℓ.S true) (hc₁ : W (ψ d₁.cusp) = ℓ.S false)

variable (prices : ∀ (x : Ω) (j : B₀ × Fin v.N),
    R.ShotPrice paths frames levels (orderedSheet b₂ χ r₁ (labels x))
      (f j).i h₀ (f j).hi (lifts (r₁.lift (labels x))) π u₁ (e₁ ∘ ψ) ℓ)

open CostedLists OperandSheets PriceChange LeafTemplates Groups
open ShearCalibration AnnularComparison
local instance beltAllowanceSky : InterpolationSystem := recovery.sky

open CompositeHeights (Airy)
open OperandCosts

local notation "issuedP" =>
  (fun x : Ω => beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ))
local notation "issuedQ" =>
  (fun x : Ω => beltChart v f σ₁ e₁ W θ ψ ax hψ (prices x) hs₁ hc₁)

variable {L₂ : Type} [Field L₂] [NumberField L₂]

set_option maxHeartbeats 400000 in
/-- Choose both offset bounds before the arithmetic day and the calibrated
replica. Hold the prices on the original marking order fixed. Both the
embedding and all phases may change at observation. -/
theorem orderedOffsets {η' : ℝ} (s₀ : SeedEstimates.Program κ η' J₀ ε) (ξ : Bool ↪ Y₁) :
    ∃ U V : ℝ, ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar)
      (σ₂ : qbar →+* ℂ) (θ₂ : Y₁ → Circle) (η₀ : ℝ) (n₀ i : ℕ),
      let p := fun x : Ω => beltRead v f (prices x) σ₂ (W ∘ ψ) hs₁ hc₁ (θ₂ ∘ ψ)
      let q := fun x : Ω => beltChart v f σ₂ e₁ W θ₂ ψ ax hψ (prices x) hs₁ hc₁
      (HRead.beltPoint p q η₀ φ n₀ i e₁).offset ≤ U ∧
        (HRead.beltSeed p s₀ ξ φ n₀ i e₁).offset ≤ V := by
  refine ⟨HRead.beltPointOffset (fun x : Ω =>
    beltRead v f (prices x) qbar.subtype (W ∘ ψ) hs₁ hc₁ (fun _ => 1)), ∑' b : Option Nat.Primes,
    Finset.univ.fold max 0 fun _ : Ω =>
      (factors s₀.prep.pile : ℝ) * (s₀.P.fare s₀.o s₀.d).2.envelope.choose b, ?_⟩
  intro K _ _ φ σ₂ θ₂ η₀ n₀ i p q
  exact ⟨(HRead.beltPoint_offset p q η₀ φ n₀ i e₁).le, (HRead.beltSeed_offset p s₀ ξ φ n₀ i e₁).le⟩

section BeforeFit

variable (η₀ : ℝ) (φ : L₂ →+* qbar) (n₀ i : ℕ)

/-- Use the final conjunct of repeated_shots at labels x. This estimate is
available before choosing the last rows or proving their fit. -/
theorem orderedPoint_slope {pay : Airy qbar} {cost : ℝ}
    (budget : Emb.Budget pay.val cost)
    (bound : ∀ x j ξ, newRate I₁ (prices x j).ink (prices x j).change
      (prices x j).lifts (prices x j).degree ξ ≤ pay ξ)
    (y : Y₁) :
    (HRead.beltPoint issuedP issuedQ η₀ φ n₀ i e₁).slope y ≤ cost := by
  refine (HRead.beltPoint_slope issuedP issuedQ η₀ φ n₀ i e₁ y pay ?_).trans budget.cost
  exact fun x j _ _ ξ _ => bound x j ξ

set_option maxHeartbeats 400000 in
/-- On the lead belt omit the designated prime at time. The same formula
gives zero moving charge outside the image of the wire placement. -/
theorem orderedPoint_at (y : Y₁) {pay : Airy qbar} {cost : ℝ}
    (budget : Emb.Budget pay.val cost)
    (free : ∀ x j b, (prices x j).slots b ⊆ d₁.free)
    (bound : ∀ x j (z : J₁), ψ z = y → ∀ ξ : Emb qbar, z ∉ (prices x j).slots ξ.base →
      newRate I₁ (prices x j).ink (prices x j).change
        (prices x j).lifts (prices x j).degree ξ ≤ pay ξ) :
    (HRead.beltPoint issuedP issuedQ η₀ φ n₀ i e₁).slope y ≤ cost := by
  refine (HRead.beltPoint_slope issuedP issuedQ η₀ φ n₀ i e₁ y pay ?_).trans budget.cost
  intro x j z h ξ hn
  refine bound x j z h ξ ?_
  intro hz
  apply hn
  let V₁ := R.M.D.coords R.M.line R.M.cusp ((frames (f j).i).level b₀)
  have zero := u₁.plug_zero ((lifts (r₁.lift (labels x))).increments V₁ (π.comp R.coverBase))
    (prices x j).ink (prices x j).change (prices x j).lifts (prices x j).degree
    (prices x j).slots (free x j)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro he
    exact zero.2 ξ.base (he ▸ hz)
  · exact fun τ ht => zero.1 τ z (ht.symm ▸ hz)

/-- Specialize the selective bound to the actual reserved slot. -/
theorem orderedPoint_time (z : J₁) (b : Nat.Primes) {pay : Airy qbar} {cost : ℝ}
    (budget : Emb.Budget pay.val cost)
    (free : ∀ x j c, (prices x j).slots c ⊆ d₁.free)
    (reserved : ∀ x j, z ∈ (prices x j).slots (some b))
    (bound : ∀ x j (τ : Emb qbar), τ.base ≠ some b →
      newRate I₁ (prices x j).ink (prices x j).change
        (prices x j).lifts (prices x j).degree τ ≤ pay τ) :
    (HRead.beltPoint issuedP issuedQ η₀ φ n₀ i e₁).slope (ψ z) ≤ cost := by
  refine orderedPoint_at v f σ₁ labels e₁ W θ ψ ax hψ hs₁ hc₁ prices η₀ φ n₀ i (ψ z)
    (pay := pay) budget free ?_
  intro x j y hy τ hτ
  apply bound x j τ
  intro he
  apply hτ
  rw [ψ.injective hy, he]
  exact reserved x j

end BeforeFit

variable [Fintype Y₁]

variable {η₀ η' : ℝ} {s₀ : SeedEstimates.Program κ η' J₀ ε} {n₀ : ℕ} {M : Reg ℕ}
  {w₀ : ℕ} [NeZero w₀] {d : ℕ → ℕ} [∀ i, NeZero (d i)]
  {R₀ : Type} {m m' : Menu} {hm : v.prep.meal.menu = m} {hm' : s₀.prep.meal.menu = m'}
  {t C₁ ζ : ℝ} {r : R₀ → List ℝ} {fit : Fits (Sum.elim (pairSites κ m m') r) t}
  {F : SignalTerms.Tree R₀} {q₀ : ℕ} {hc : 0 < C₁} {K₀ : ℝ} {hz : 0 < ζ}
  {D₀ : DigitLayout (v.page η₀ n₀) M (scalarPage s₀ n₀) (pairSites κ m m') r}
  {hw : ((v.page η₀ n₀).prod (M.prod (scalarPage s₀ n₀))).Dyadic}
  {i j N₀ : ℕ} {c₀ : RowLaws.Parameters} {hk : 2 ≤ κ} {cap δ : ℝ} {env : Envelope}

open PriceRows PriceBounds Window OperandLetters
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable (φ : L₂ →+* qbar) (units₀ : Ω → Air Y₁ L₂ (M i × scalarPage s₀ n₀ i))
    (last : GrowthBudget L₂ e₁) (slot : Y₁ ↪ Fin (c₀.ordinary + c₀.privateDim))
    (wind : Y₁ → ℕ+) (shift : Y₁ → Circle) (order : Fin N₀ ≃ Ω × Fin w₀)
    (ξ : Bool ↪ Y₁)
    (term : Fin N₀ → Bool →
      (Block (hBank v η₀ s₀ n₀ M w₀ d fit F q₀ hc K₀ hz D₀ hw i).bank.W.gen.portLayout Y₁ L₂)ˣ)

local notation "rows₀" => lastRows (c₀ := c₀) v η₀ s₀ n₀ M w₀ d hm hm' fit F q₀ hc K₀ hz D₀ hw i
  issuedP issuedQ φ units₀ W last slot wind shift order ξ term

/-- Exact split of the actual bank cost, including the last actions. -/
theorem orderedRows_price :
    (rows₀).s = (HRead.beltPoint issuedP issuedQ η₀ φ n₀ i e₁).merge
      ((HRead.beltSeed issuedP s₀ ξ φ n₀ i e₁).merge last) := rfl

variable (paid : (lastRows (c₀ := c₀) v η₀ s₀ n₀ M w₀ d hm hm' fit F q₀ hc K₀ hz D₀ hw i
      (fun x => beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ))
      (fun x => beltChart v f σ₁ e₁ W θ ψ ax hψ (prices x) hs₁ hc₁)
      φ units₀ W last slot wind shift order ξ term).Fits
      hk i j (cap + δ / (units hk i j).R) env)
    (routes : ∀ x,
      ↑(beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ)).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ x y,
      ((beltRead v f (prices x) σ₁ (W ∘ ψ) hs₁ hc₁ (θ ∘ ψ)).moving.r y).InputsOver φ)
    (cover : ↑s₀.o.2.1 ⊆ Set.range φ)
    (mesh : e₁ ∘ ξ = CompositeHeights.mesh s₀.P.e)

set_option maxHeartbeats 400000 in
/-- Pass from the repeated shots to the moving and scalar charges of the
registered order using exactly the prices supplied to orderedBelt. -/
theorem orderedBelt_charges {pay : Airy qbar} {cost : ℝ}
    (budget : Emb.Budget pay.val cost)
    (bound : ∀ x j ζ₀, newRate I₁ (prices x j).ink (prices x j).change
      (prices x j).lifts (prices x j).degree ζ₀ ≤ pay ζ₀)
    {g X₀ T₀ : ℝ} (y : Y₁)
    (point : AxisCharge g X₀ T₀ cost (W y))
    (seed : y = ξ false → AxisCharge g X₀ T₀ (Emb.mean qbar s₀.P.w.s.val) (W y)) :
    let a := orderedBelt v f σ₁ labels e₁ W θ ψ ax hψ hs₁ hc₁ prices φ units₀ last slot wind shift
      order ξ term paid routes inputs cover mesh
    AxisCharge g X₀ T₀ ((HRead.beltPoint a.p a.b η₀ a.φ n₀ i a.depth).slope y) (a.S y) ∧
    AxisCharge g X₀ T₀ ((HRead.beltSeed a.p s₀ a.ξ a.φ n₀ i a.depth).slope y) (a.S y) :=
  HRead.belt_axes issuedP issuedQ η₀ s₀ ξ φ n₀ i e₁ y
    (point.of_le (orderedPoint_slope v f σ₁ labels e₁ W θ ψ ax hψ hs₁ hc₁ prices
      η₀ φ n₀ i (pay := pay) budget bound y)) seed

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
