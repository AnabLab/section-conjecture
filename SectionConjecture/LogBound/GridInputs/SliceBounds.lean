import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.PathRepresentatives
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.SpeedBounds

/-!
# Uniform bounds for sliced representatives

[A, §§G.2, G.5] and [A, lines 13259–13270]. Kept representatives
are clamped. Clamped nodes are Maxwell, localized at scale `k` with
one bond, and each pair has shear speed `exp (O(k))`. Slicing to an
interior interval keeps all three and does not raise the elliptic
energy of a pair. The bond and the speed exponent depend only on the
stop parameter.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags SweepEstimates

private local instance : Arena.Facts := Arena.Facts.holds
private local instance : StateLaws := StateLaws.holds
private local instance : Kinetic := Kinetic.holds
private local instance : Vec.Meter := Vec.Meter.holds
private local instance : Vec.Laws := Kinetic.laws
private local instance : StateSpace.MaxwellLaw := StateSpace.MaxwellLaw.holds
private local instance : StateSpace.SliceRateLaw := StateSpace.SliceRateLaw.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U} {C : ℝ}

/-- The interior slice of a Maxwell node is Maxwell. -/
theorem slice_maxwell (c : Core) {y : Stick B} (i : α) (h : (y i).Maxwell) :
    (c.slice y i).Maxwell := by
  obtain ⟨t, hl, hw, hu, _ | _⟩ := c <;> simp only [Core.slice, Bool.false_eq_true, ↓reduceIte]
  · exact StateSpace.Maxwell_sliceHigh (StateSpace.Maxwell_sliceLow h _) _
  · exact StateSpace.Maxwell_sliceLow (StateSpace.Maxwell_sliceHigh h _) _

/-- Slicing to an interior interval keeps a shear bound. -/
theorem slice_shear (c : Core) {y y' : Stick B} (i : α) {r : ℝ}
    (h : ShearBound (y i) (y' i) r) : ShearBound (c.slice y i) (c.slice y' i) r := by
  obtain ⟨t, hl, hw, hu, _ | _⟩ := c <;> simp only [Core.slice, Bool.false_eq_true, ↓reduceIte]
  · exact (Vec.shear_slice (Vec.shear_slice h _).1 _).2
  · exact (Vec.shear_slice (Vec.shear_slice h _).2 _).1

/-- [A, Proposition padslice, line 9362]. Interior slicing keeps the
localization at a given scale, with a bond depending only on the old one. -/
theorem slice_close (b : Bond) : ∃ b' : Bond, ∀ {α : Type} {B : Batch α} [B.VanishingBatch]
    (c : Core) {y : Stick B} (i : α) {S : ℝ}, (y i).Close b S → (c.slice y i).Close b' S := by
  obtain ⟨b₁, h₁⟩ := StateSpace.slice_rate (ι := Unit × Bool) 1 b
  obtain ⟨b₂, h₂⟩ := StateSpace.slice_rate (ι := Unit × Bool) 1 b₁
  refine ⟨b₂, fun c y i S h => ?_⟩
  have h1 : Therm.unit.width ≤ 1 := by simp
  obtain ⟨t, hl, hw, hu, _ | _⟩ := c <;> simp only [Core.slice, Bool.false_eq_true, ↓reduceIte]
  · refine (h₂ ?_ _ (h₁ h1 _ h).1).2.1
    simp only [Therm.width, Therm.bottom_u, Therm.bottom_l, Therm.unit_l]
    linarith
  · refine (h₂ ?_ _ (h₁ h1 _ h).2.1).1
    simp only [Therm.width, Therm.top_u, Therm.top_l, Therm.unit_u]
    linarith

/-- [A, §G.2]. Interior slicing does not raise the elliptic energy of a pair. -/
theorem slice_H [∀ i, (B.arena i).Spry] (c : Core) {y y' : Stick B} (i : α)
    (h : Vec.Arc (y i) (y' i)) :
    0 ≤ Vec.gauge.H (c.slice y i) (c.slice y' i) ∧
      Vec.gauge.H (c.slice y i) (c.slice y' i) ≤ Vec.gauge.H (y i) (y' i) := by
  have hP : Vec.Matches Vec.gauge := Vec.Meter.canonical
  have step {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
      {a b : ComplexState A t Unit} (h : Vec.Arc a b) (s : t.Span) :
      (Vec.Arc (a.sliceLow s) (b.sliceLow s) ∧
        Vec.gauge.H (a.sliceLow s) (b.sliceLow s) ≤ Vec.gauge.H a b) ∧
      (Vec.Arc (a.sliceHigh s) (b.sliceHigh s) ∧
        Vec.gauge.H (a.sliceHigh s) (b.sliceHigh s) ≤ Vec.gauge.H a b) := by
    obtain ⟨hl, hh⟩ := (Vec.Laws.domains (A := A) (t := t)).arc.slice h s
    have := (Vec.Laws.atA hP).slice h s
    have nl := (Vec.Meter.atA hP).nonneg hl
    have nh := (Vec.Meter.atA hP).nonneg hh
    exact ⟨⟨hl, by linarith⟩, hh, by linarith⟩
  obtain ⟨t, hl, hw, hu, _ | _⟩ := c <;> simp only [Core.slice, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨⟨h₁, e₁⟩, -⟩ := step h _
    obtain ⟨-, h₂, e₂⟩ := step h₁ _
    exact ⟨(Vec.Meter.atA hP).nonneg h₂, e₂.trans e₁⟩
  · obtain ⟨-, h₁, e₁⟩ := step h _
    obtain ⟨⟨h₂, e₂⟩, -⟩ := step h₁ _
    exact ⟨(Vec.Meter.atA hP).nonneg h₂, e₂.trans e₁⟩

/-- Interior slices of clamped nodes keep a low-cost edge between them. -/
theorem slice_lowCost [∀ i, (B.arena i).Spry] (c : Core) {y y' : Stick B}
    (hy : ∀ i, Clamped (K.height i) C (y i)) (hy' : ∀ i, Clamped (K.height i) C (y' i))
    (hk : ∀ i, 1 ≤ K.height i) (h : Vec.gauge.LowCost K y y') :
    Vec.gauge.LowCost K (c.slice y) (c.slice y') := by
  have hr (i : α) : 0 ≤ K.height i / Real.log (K.height i) :=
    div_nonneg (by linarith [hk i]) (Real.log_nonneg (hk i))
  have hH (i : α) := slice_H c i ((hy i).arc (hy' i) (hk i))
  refine squeeze_zero (fun i => mul_nonneg (hr i) (hH i).1)
    (fun i => mul_le_mul_of_nonneg_left (hH i).2 (hr i)) h

/-- [A, lines 13033–13036 and 13259–13270]. The interior slices of
kept representatives of a path are localized with one bond and
Maxwell, any two have shear speed `exp (O(k))`, and consecutive
ones keep a low-cost edge. The bond and the exponent depend only on
the stop parameter `C`, not on the batch or the path. -/
theorem inSitu_bounds (C : ℝ) : ∃ b : Bond, ∀ {α : Type} {B : Batch α} [B.VanishingBatch]
    [∀ i, (B.arena i).Spry] {K : LogScale B.U} {a : Activation B} {c : Core}
    {x : ℤ → ComplexBandFamily B c.t Unit}, (∀ i, 1 ≤ K.height i) →
    InSitu (Oven.mk K C) Vec.gauge a c x →
    (∀ j i, (x j i).Close b (K.height i)) ∧ (∀ j i, (x j i).Maxwell) ∧
    (∀ j j' i, ShearBound (x j i) (x j' i) (Real.exp (load C * K.height i))) ∧
    ∀ j, Vec.gauge.LowCost K (x j) (x (j + 1)) := by
  obtain ⟨b₀, h₀⟩ := clamp_close C
  obtain ⟨b, hb⟩ := slice_close b₀
  refine ⟨b, fun {α B} _ _ {K a c x} hk hx => ?_⟩
  obtain ⟨p, -, v, y, hy, -, rfl⟩ := hx
  have cl (j : runway.s) (i : α) : Clamped (K.height i) C (y j i) :=
    (hy.kept j).toSlow.clamped i
  refine ⟨fun j i => hb c i ?_, fun j i => slice_maxwell c i (cl _ i).maxwell,
    fun j j' i => slice_shear c i ((cl _ i).shear (cl _ i) (hk i)),
    fun j => slice_lowCost c (cl _) (cl _) hk (hy.cost (j := ⟨j, trivial⟩) rfl)⟩
  obtain ⟨z, -, hz⟩ := cl ⟨j, trivial⟩ i
  exact hz ▸ h₀ (hk i) z

end

end SectionConjecture.LogBound.GridInputs
