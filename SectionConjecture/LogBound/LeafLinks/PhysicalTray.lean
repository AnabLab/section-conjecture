import SectionConjecture.LogBound.BoundaryCosts.Plant

/-!
# Fresh copies of the moving register on the sampled board

Trwindow.tex 209–221, addendum W1 and W5, Proof-NativePanel §4. The register
used to sample the moving preparation belongs to the actual catalogue of
the price board. It can therefore be repeated at any fixed depth in fresh
slots, leaving the previous tray available as a spectator.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open SurfaceEnergy.JetCost ProductDisks PriceBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky

variable {k : ℝ} {w : Regime} {P d : ℕ}

/-- The thermal register of an amplified safe register is the amplification of
the thermal register. Both constructions double by the same product at each step. -/
theorem post_ampR {ι : Type} {m : ValuedScale ι} (X : Safe m) (n : ℕ) :
    (ampR X n).post = ampR X.post n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ampR X n).post ◇ (ampR X n).post = ampR X.post n ◇ ampR X.post n
    rw [ih]

/-- Extend any previously selected moving tray by the copies needed for the
sampled templates (trwindow.tex 209–221). The new slots come first. -/
theorem exists_moving_tray (c : ProductDisks.Chart w k P d) (hX : c.c.l.Radius.ok c.X)
    (n : ℕ) (t₀ : c.s.Tray) :
    ∃ t : c.s.Tray, t₀ ≤ t ∧ t.reg = ampR c.X n ◇ t₀.reg := by
  have ha : c.c.l.Radius.ok (ampR c.X n) := by
    induction n with
    | zero => exact hX
    | succ _ ih => exact c.c.l.Radius.pair ih ih
  obtain ⟨u, hu, he⟩ := c.c.l.fresh t₀ ha
  refine ⟨u.pair t₀ hu.symm, Supply.Tray.right_le_pair hu.symm, ?_⟩
  change u.reg ◇ t₀.reg = _
  rw [he]

section Physical

variable [Digit] {c : GateScale k} [c.fuel.Policy]

/-- The capped dyadic modes of the issued preparation have at most `2 * (i + 1)`
ports in cloud row `i`. This places them in the polynomial part of the
thermal mask, for every choice of the mode parameter and replica. -/
theorem melodies_ok (c : GateScale k) [c.fuel.Policy] (η : ℝ) (m : ℕ) :
    c.fuel.Bin.ok ((melodies k η m).safe c.fuel.C.mood) := by
  have hB : c.fuel.b.Polyn c.fuel.B := by
    refine ⟨2, Filter.Eventually.of_forall fun i => ?_⟩
    rw [c.fuel.step, inv_inv, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply c.fuel.poly
  refine ((ChargeScale.Polyn.const 2).mul hB).of_le fun i => ?_
  change Fintype.card (Bool × Fin (Lift.tones k η m (Nat.succ i))) ≤ 2 * Nat.succ i
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  exact Nat.mul_le_mul_left 2 ((Lift.tones_le ..).trans (max_le le_rfl (Nat.succ_pos i)))

variable [OriginalSpaceLaws]

/-- The physical table in `Physical.realize` consists of a page and the pile of
mode registers. Pairing preserves the mask, including at each join of the pile. -/
theorem table_ok [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    (I : c.fuel.SynchronizedShift c.fuel.A) (η : ℝ) (m : ℕ)
    (X : Type) [PeriodBounds.Alphabet X] (p : Pile) :
    c.fuel.Bin.ok ((fest I (melodies k η)).table m X p) := by
  apply c.fuel.Bin.pair (c.fuel.page_ok m X)
  induction p with
  | one => exact melodies_ok c η m
  | join _ _ ih ij => exact c.fuel.Bin.pair ih ij

variable {η ε e : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {s : Seeds I (melodies k η) w ε}

/-- Every chart sampled from the moving modes of `Plant.issue` admits its own
moving register in the slot catalogue (Proof-NativePanel §4). The physical pitch
uses the full thermal mask as its radius. -/
theorem sample_radius (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    (r : ℕ) (b : (fest I (melodies k η)).Cast) (hb : b.n = r + 3)
    (φ : Phases d) (D : s.Disk b) :
    let C := (p.sample v r b hb φ).chart D
    C.c.l.Radius.ok C.X := by
  exact table_ok (c := a.c) I η b.n (s.Y × s.d.W) s.d.pile

/-- On an issued moving sample, choose the additional slots of W5 above any
initial tray. Both the physical and thermal descriptions use the same slots. -/
theorem exists_sample_tray (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    (r : ℕ) (b : (fest I (melodies k η)).Cast) (hb : b.n = r + 3)
    (φ : Phases d) (D : s.Disk b) (n : ℕ) :
    let C := (p.sample v r b hb φ).chart D
    ∀ t₀ : C.s.Tray, ∃ t : C.s.Tray, t₀ ≤ t ∧ t.reg = ampR C.X n ◇ t₀.reg ∧
      t.reg.post = ampR C.X.post n ◇ t₀.reg.post := by
  intro C t₀
  obtain ⟨t, ht, he⟩ := exists_moving_tray C (sample_radius p v r b hb φ D) n t₀
  refine ⟨t, ht, he, ?_⟩
  rw [he, ← post_ampR]

end Physical

end
end SectionConjecture.LogBound.LeafLinks
