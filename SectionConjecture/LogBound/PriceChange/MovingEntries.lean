import SectionConjecture.LogBound.TorusLevels.LabelPrices
import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.PriceChange.ScalarEntries

/-!
# The moving charge on both raw H lists

Trchoice 6–9, 61–107. The finite menu bounds the length and jets of each
wire. The fixed fee cap suffices before choosing a ticket or an embedding.
All renamed wires have their only pole on the moving cusp.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates PriceChange OperandSheets
open scoped Grid Alphabet Classical Topology

local instance entryPoleSky : InterpolationSystem := recovery.sky

/-- Only the polar part of the tariff is needed on the unobserved labels.
No bound on the archimedean ink at a preferred embedding is used. -/
private theorem raw_pole_cusp {k η G : ℝ} (hk : 1 < k) (he : 0 < η) (hG : 0 ≤ G)
    (n : ℕ) (M : ℝ) :
    ∀ᶠ i in atTop, ∀ {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
      (p : Wire L ℓ σ) {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      ((30 * p.r.n * (p.C + 1) : ℕ) : ℝ) * ℓ.S false ≤ G * k →
      ℓ.S false * p.gateFare.1 ≤ M →
      VolumeComparison.tick i * (p.wireBudget φ (TensorBand.tone k η n i)).pit p.W ≤
        (1 + 4 * G) * η * signal k n := by
  have h₀ := zero_lt_one.trans hk
  have hs := signal_pos hk n
  have ht := VolumeComparison.tick_tendsto.mul_const M
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (mul_pos he hs)),
    ModeEstimates.tones_step hk he n] with i hi htones
  intro L ℓ σ p K _ _ φ pay fixed
  let D := TensorBand.tone k η n i
  have hu : VolumeComparison.tick i * (D : ℝ) ≤ 2 * η * (signal k n / k) := htones.2.le
  have hz := VolumeComparison.tick_pos i
  rw [GrowthBudget.pit, Wire.wireBudget_pole, depth_pin, ← p.cusp, p.scale]
  calc
    _ = VolumeComparison.tick i * (ℓ.S false * p.gateFare.1) +
        2 * ((((30 * p.r.n * (p.C + 1) : ℕ) : ℝ) * ℓ.S false) *
          (VolumeComparison.tick i * D)) := by
      dsimp [D]
      push_cast
      ring
    _ ≤ η * signal k n + 2 * ((G * k) * (2 * η * (signal k n / k))) :=
      add_le_add ((mul_le_mul_of_nonneg_left fixed hz.le).trans hi)
        (mul_le_mul_of_nonneg_left (mul_le_mul pay hu (by positivity) (by positivity)) zero_le_two)
    _ = _ := by field_simp; ring

/-- Convert from the actual cast index to the signal of the request. -/
private theorem point_cap {k η G : ℝ} (hk : 1 < k) (he : 0 < η)
    (charge : Wire.charge G η ≤ 1) (j : ℕ) :
    (1 + 4 * G) * η * signal k (j + 3) ≤ 4 * signal k j := by
  calc
    _ ≤ 2 * ((1 + 2 * G) * η) * signal k (j + 3) := by
      apply mul_le_mul_of_nonneg_right _ (signal_pos hk _).le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) he.le
    _ = 2 * (Wire.charge G η * uMac k (j + 3)) := by
      rw [Wire.charge, uMac, mul_assoc ((1 + 2 * G) * η),
        mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0), mul_assoc]
    _ ≤ 2 * uMac k (j + 3) := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (uMac_pos hk _).le charge) zero_le_two
    _ = _ := by rw [PassiveWindows.JointCast.native_scale]; ring


/-- A single tail for every chart with these rate and fare bounds. -/
theorem HRead.moving_entries {k η G : ℝ} (hk : 1 < k) (he : 0 < η) (hG : 0 ≤ G)
    (charge : Wire.charge G η ≤ 1) (j : ℕ) (M : ℝ) :
    ∀ᶠ i in atTop, ∀ {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
      {J α : ℝ} {v : Moving ι k J α} {A : Type} (p : A → HRead v)
      {Y K : Type} [Fintype Y] [Field K] [NumberField K]
      (q : ∀ a, (p a).moving.Chart Y) (φ : K →+* qbar) (e : Y → ℕ+)
      (W : Y → ℝ) (x : Y), (∀ a, (q a).axis false = x) →
      (∀ a, e = (q a).e) → (∀ a, W = (q a).S) →
      (∀ a z, let w := (p a).r z
        ((30 * w.r.n * (w.C + 1) : ℕ) : ℝ) * (p a).ℓ.S false ≤ G * k) →
      (∀ a z, (p a).ℓ.S false * ((p a).r z).gateFare.1 ≤ M) →
      HSlots.EntryCosts (fun a =>
        ((p a).moving.chartBudget η (q a) φ (j + 3) i).rename (Function.Embedding.refl _) e)
        W x k i j (20 * DiagramBounds.size v.prep.pile) := by
  filter_upwards [raw_pole_cusp hk he hG (j + 3) M] with i hi
  intro B _ ι _ J α v A p Y K _ _ _ q φ e W x hx hd hW cost fare
  let wires (a : A) (z : B × Fin v.N) :=
    ((p a).moving.r z).wireBudget φ (TensorBand.tone k η (j + 3) i)
  have pole (a : A) : ∀ z y, y ≠ ((p a).moving.r z).axis false →
      (wires a z).m y = 0 := by
    intro z y hy
    dsimp only [wires]
    rw [Wire.wireBudget_pole, ← ((p a).moving.r z).cusp, pin, Pi.single_eq_of_ne hy]
  refine ⟨?_, fun a => GroupBudget.rename_one_axis _ (Function.Embedding.refl Y) e
    (x := (q a).axis false) (hx a) ((q a).budget_axis (wires a) v.prep.pile (pole a)), ?_⟩
  · rw [← factors_cast]
    positivity
  intro a
  rw [GroupBudget.pit_rename _ (Function.Embedding.refl Y) (hd a) (hW a)]
  change VolumeComparison.tick i *
    (5 * ((q a).budget (wires a) v.prep.pile).pit (q a).S) ≤ _
  rw [(q a).pit_eq (wires a) v.prep.pile (pole a), mul_left_comm]
  have cap := point_cap hk he charge j
  have bound := (p a).moving.pit_commonBudget_cusp (wires a) v.prep.pile (pole a)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (signal_pos hk j).le)
    (fun z => (hi ((p a).r z) φ (cost a z) (fare a z)).trans cap)
  refine (mul_le_mul_of_nonneg_left bound (by norm_num : (0 : ℝ) ≤ 5)).trans_eq ?_
  ring

/-- One raw tail pays both cusps. Fix the list of marked readings before choosing
the day. The coefficient field and the placement can still vary with the day. -/
theorem HRead.pair_entries {k η G : ℝ} (hk : 1 < k) (he : 0 < η) (hG : 0 ≤ G)
    (charge : Wire.charge G η ≤ 1) (j : ℕ)
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {J α η' : ℝ} {v : Moving ι k J α} {A : Type} [Finite A] (p : A → HRead v)
    (cost : ∀ a z, let w := (p a).r z
      ((30 * w.r.n * (w.C + 1) : ℕ) : ℝ) * (p a).ℓ.S false ≤ G * k)
    (s : Program k η' J α) {M : ℕ}
    (fit : ModeEstimates.Fit k η' s.ℓ.S M) (rate : s.P.cutback s.d ≤ M)
    (hs : MarkedMesh.charge M η' ≤ 1) :
    ∀ᶠ i in atTop, ∀ {Y K : Type} [Fintype Y] [Field K] [NumberField K]
      (q : ∀ a, (p a).moving.Chart Y) (φ : K →+* qbar) (e : Y → ℕ+)
      (W : Y → ℝ) (ax ξ : Bool ↪ Y), (∀ a, (q a).axis = ax) →
      (∀ a, e = (q a).e) → (∀ a, W = (q a).S) → 0 ≤ W →
      e ∘ ξ = CompositeHeights.mesh s.P.e → W (ξ false) = s.ℓ.S false →
      HSlots.EntryCosts (fun a =>
        ((p a).moving.chartBudget η (q a) φ (j + 3) i).rename (Function.Embedding.refl _) e)
        W (ax false) k i j (20 * DiagramBounds.size v.prep.pile) ∧
      HSlots.EntryCosts (fun _ : A =>
        (s.scalarBudget φ (j + 3) i (s.P.cutback s.d)).rename ξ e)
        W (ξ false) k i j (10 * DiagramBounds.size s.prep.pile) := by
  obtain ⟨cap, hcap⟩ := (Set.finite_range fun z : A × (B × Fin v.N) =>
    (p z.1).ℓ.S false * ((p z.1).r z.2).gateFare.1).bddAbove
  filter_upwards [HRead.moving_entries hk he hG charge j cap,
    s.scalar_entries j fit rate hs] with i ma sa
  intro Y K _ _ _ q φ e W ax ξ ha hd hW h₀ hc hξ
  exact ⟨ma p q φ e W (ax false) (fun a => congrArg (· false) (ha a)) hd hW cost
    (fun a z => hcap (Set.mem_range_self (a, z))), sa φ e ξ W h₀ hc hξ⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
end
