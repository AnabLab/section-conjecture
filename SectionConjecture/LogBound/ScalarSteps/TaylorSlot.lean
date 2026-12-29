import SectionConjecture.LogBound.ScalarSteps.TaylorRate
import SectionConjecture.LogBound.BoundaryCosts.PhysicalCalibration

/-!
# Putting the Taylor modes in a fresh scalar slot

Trcal 449–495. The Taylor gate acts on a mode and the old labels.
Supply the mode before the old scalar tray, leaving the entire
previous tray in place even for an entangled operand.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Leakage
open HodgeBounds HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction ProductDisks
open scoped Classical

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {b : ChargeScale ι} {D : ι → ℕ} {η H : ℝ}

/-- The upper tuning inequality already gives polynomially many modes
in inverse placement units. -/
theorem mode_polyn (tune : Tuned b.climate D η H)
    (step : ∀ᶠ i in b.U, b.step i = b.t i) : b.Polyn D := by
  refine ChargeScale.Polyn.of_pow (k := 1) (C := 4 * η / H) ?_
  filter_upwards [tune.2.2, step] with i h hi
  rw [pow_one, ← div_eq_mul_inv, le_div_iff₀ (b.step_pos i), le_div_iff₀ tune.2.1,
    hi, mul_comm _ (b.t i)]
  exact h.2

variable {W : Env ι} {A Y Q : ThermalReg W.thermalScale}

/-- The front of this active wire is the mode. Return it to the first
slot of the scalar tray for comparison on the installed operand. -/
def slotOrder : (A ◇ Y) ◇ Q ⇝ Y ◇ A ◇ Q :=
  (swapG ⨷ idG) ⨟ assocG

private theorem slot_cell (x : Cell W (Y ◇ Q)) :
    run (assocG ⨟ idG ⨷ swapG : (Y ◇ Q) ◇ A ⇝ Y ◇ A ◇ Q) (x ⊠ cellO W A) =
      run (slotOrder (W := W) (A := A) (Y := Y) (Q := Q))
        (run (invG assocG) (cellO W A ⊠ x)) := by
  unfold slotOrder
  circuit

variable {F : Pod ι} {c : Pitch F} {s : c.Stock} {q t : s.Tray}
  {X : Safe F.C.mood}

/-- Read a previous representative unchanged, with a cold mode.
The representative can mix labels and all of its old tray. -/
theorem thru_slot (a : t.Apart q) (x : Hall F.C (X ◇ q.reg)) :
    (thru (Supply.Tray.right_le_pair a) x).toCell =
      run (R := ThermalReg F.W.thermalScale)
        (slotOrder (W := F.W) (A := t.reg.post) (Y := X.post) (Q := q.reg.post))
        (run (invG assocG) (cellO F.W t.reg.post ⊠ x.toCell)) := by
  rw [← hop]
  change (Supply.Tray.pad _ _ x).toCell = _
  rw [Supply.Tray.pad_pair_right, Whole.raw_fill, Zone.toCell_run, Zone.toCell_pack,
    Zone.toCell_hallO]
  exact slot_cell (W := F.W) (A := t.reg.post) (Y := X.post) (Q := q.reg.post) x.toCell

/-- A prescribed active prefix can be put in a new slot without
affecting any of the old states. The reordering preserves origins. -/
theorem fresh_order (q₀ : s.Tray) {Z : Safe F.C.mood} (hz : c.l.Radius.ok Z) :
    ∃ (q : s.Tray) (h : q₀ ≤ q) (u : Z.post ◇ q₀.reg.post ⇝ q.reg.post),
      run u (cellO F.W (Z.post ◇ q₀.reg.post)) = cellO F.W q.reg.post ∧
      ∀ x : Hall F.C (X ◇ q₀.reg),
        (thru h x).toCell =
          run (R := ThermalReg F.W.thermalScale)
            ((swapG ⨷ idG) ⨟ assocG ⨟ (idG ⨷ u) :
              (Z.post ◇ X.post) ◇ q₀.reg.post ⇝ X.post ◇ q.reg.post)
            (run (invG assocG) (cellO F.W Z.post ⊠ x.toCell)) := by
  obtain ⟨t, ha, ht⟩ := c.l.fresh q₀ hz
  subst Z
  refine ⟨t.pair q₀ ha.symm, Supply.Tray.right_le_pair ha.symm, idG, run_id _, fun x => ?_⟩
  rw [par_id_id, seq_id]
  exact thru_slot ha.symm x

variable [∀ i, NeZero (D i)]

/-- The same mode register in the price system of the scalar chart. -/
abbrev safeMode (F : Pod ι) (D : ι → ℕ) [∀ i, NeZero (D i)] : Safe F.C.mood :=
  (mode F.W.thermalScale D).toReg.safe F.C.mood

theorem safeMode_post (F : Pod ι) :
    (safeMode F D).post = mode F.W.thermalScale D := rfl

section Physical

open HodgeBounds.DiagramBounds BoundaryCosts BoundaryCosts.Physical
open PriceBounds Schanuel.ThermalPrice
open scoped Alphabet

variable [Digit] {k : ℝ} {w : Regime} {d : ℕ} {D : ℕ → ℕ} [∀ i, NeZero (D i)]

/-- The mode register belongs to the polynomial part of the full thermal mask. -/
theorem mode_ok (c : GateScale k) [c.fuel.Policy]
    (tune : Tuned c.pod.W.thermalScale D η H) :
    c.fuel.Bin.ok (safeMode c.pod D) := by
  have h := mode_polyn (b := c.pod.b) tune
    (Filter.Eventually.of_forall fun i => congrFun (c.step.trans c.tick.symm) i)
  apply c.fuel.poly
  refine h.of_le fun i => ?_
  change Fintype.card (Fin (D i)) ≤ D i
  exact (Fintype.card_fin _).le

variable [OriginalSpaceLaws] {ε e : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ → Reg ℕ}
    {s : Seeds I M w ε}

/-- The mode can be added to the scalar tray of this exact sampled
chart. No further assumption on the supply of slots is needed. -/
theorem sample_mode_radius (p : SamplingData (a := a) s e)
    (v : WindowCalendar w k e) (r : ℕ) (b : (fest I M).Cast) (hb : b.n = r + 3)
    (φ : Phases d) (disk : s.Disk b) (tune : Tuned a.c.pod.W.thermalScale D η H) :
    let C := (p.sample v r b hb φ).chart disk
    C.c.l.Radius.ok (safeMode a.c.pod D) :=
  mode_ok a.c tune

/-- The shared Taylor cutoff is legal at the selected replica, including
the fallback days before the calendar begins. -/
theorem calendar_mode_radius (p : SamplingData (a := a) s e)
    (v : WindowCalendar w k e) (r : ℕ) (b : (fest I M).Cast) (hb : b.n = r + 3)
    (φ : Phases d) (disk : s.Disk b) {N : ℕ} (orders : SharedOrders k N) :
    letI : ∀ i, NeZero (Calendar.width orders r i) :=
      fun _ => ⟨(Calendar.positive orders).ne'⟩
    let C := (p.sample v r b hb φ).chart disk
    C.c.l.Radius.ok (safeMode a.c.pod (Calendar.width orders r)) := by
  let : ∀ i, NeZero (Calendar.width orders r i) :=
    fun _ => ⟨(Calendar.positive orders).ne'⟩
  exact sample_mode_radius p v r b hb φ disk
    (Calendar.tuned (w := a.c.pod.W.thermalScale) orders a.c.large one_pos r id
      (tendsto_id.mono_left a.c.free) (.of_forall (congrFun a.c.tick)))

end Physical

end

end SectionConjecture.LogBound.ScalarSteps
