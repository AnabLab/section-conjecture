import SectionConjecture.LogBound.GridInputs.Space

/-!
# The sliced path at the distinguished edge

[A, §G.6], passing from interleaving to order equality. At the two
positions identified with the clamped activations, the interior
slices of the representatives are the activations themselves.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric SweepEstimates

private local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
private local instance : Arena.Facts := Arena.Facts.holds
private local instance : Digit := ⟨2, Nat.prime_two⟩
private local instance : StateLaws := StateLaws.holds
private local instance : FullBandLaws := FullBandLaws.holds
private local instance : Aura := Aura.holds
private local instance : Vec.Meter := Vec.Meter.holds

/-- Full band of a slice from above followed by one from below. -/
theorem full_hl {B : Batch ℕ} [B.VanishingBatch] (x : ComplexBand B Therm.unit Unit)
    (l : Therm.unit.Span) (u : (Therm.unit.top l).Span) :
    ((x.sliceHigh l).sliceLow u).full = (x.full ⊔ Obj.anchor _ _ l) ⊓ Obj.anchor _ _ u := by
  rw [FullBand.full_sliceLow, FullBand.full_sliceHigh]

/-- Full band of a slice from below followed by one from above. -/
theorem full_lh {B : Batch ℕ} [B.VanishingBatch] (x : ComplexBand B Therm.unit Unit)
    (u : Therm.unit.Span) (l : (Therm.unit.bottom u).Span) :
    ((x.sliceLow u).sliceHigh l).full = (x.full ⊓ Obj.anchor _ _ u) ⊔ Obj.anchor _ _ l := by
  rw [FullBand.full_sliceHigh, FullBand.full_sliceLow]

/-- [A, §G.6, lines 13037–13040], with Proposition D.9(2)
(`prop:Dpurity`, line 8628) and §F.8 (`sec:F8`, line 11139). Let `N`
be compatible with clipping and pure on the unit interval. A good
representative interleaving with `N` on the unit interval has interior
slices equal to `N` on the interior interval. -/
theorem slice_eq {Z : ThermalSequence ℕ} (c : Core) {N : ∀ t, ComplexBand Z.B t Unit}
    (hN : Activation.Slices N) (pure : (N Therm.unit).Pure) {y : Stick Z.B} (hy : y.Good)
    (hi : ∀ s : ℝ, 0 < s → y.obj.Dshift s (N Therm.unit) = 0 ∧
      (N Therm.unit).Dshift s y.obj = 0) :
    (c.slice y).obj = N c.t := by
  have clip : Obj.clip c.t.l c.t.u (N Therm.unit).full = Obj.clip c.t.l c.t.u y.obj.full := by
    have p := pure default
    rw [FullBand.fullIn_default] at p
    refine p.clip_eq (fun s hs => ⟨Obj.le_def.mpr ?_, Obj.le_shift_iff.mpr (Obj.le_def.mpr ?_)⟩)
      (by simpa using c.lower) c.width.le (by simpa using c.upper)
    · rw [FullBand.full_Dshift _ _ hs.le, (hi s hs).2, map_zero]
    · rw [FullBand.full_Dshift _ _ hs.le, (hi s hs).1, map_zero]
  obtain ⟨t, lower, width, upper, (_ | _)⟩ := c
  · have e := (((hy.shows.sliceLow ⟨t.u, (lower.trans width).le, upper.le⟩).sliceHigh
      (t := Therm.unit.bottom ⟨t.u, (lower.trans width).le, upper.le⟩)
      ⟨t.l, lower.le, width.le⟩)).eq
    refine e.trans (FullBand.full_injective ?_)
    have k : (N (Therm.unit.bottom ⟨t.u, (lower.trans width).le, upper.le⟩)).sliceHigh
        (t := Therm.unit.bottom ⟨t.u, (lower.trans width).le, upper.le⟩)
        ⟨t.l, lower.le, width.le⟩ = N t :=
      hN.high _ _ (by simpa [Therm.width] using width)
    have k' := hN.low Therm.unit ⟨t.u, (lower.trans width).le, upper.le⟩
      (by simpa [Therm.width] using lower.trans width)
    show _ = (N t).full
    rw [← k, ← k']
    refine (full_lh _ _ _).trans (Eq.trans ?_ (full_lh _ _ _).symm)
    have c := clip.symm
    rwa [Obj.clip_alt width.le, Obj.clip_alt width.le] at c
  · have e := (((hy.shows.sliceHigh ⟨t.l, lower.le, (width.trans upper).le⟩).sliceLow
      (t := Therm.unit.top ⟨t.l, lower.le, (width.trans upper).le⟩)
      ⟨t.u, width.le, upper.le⟩)).eq
    refine e.trans (FullBand.full_injective ?_)
    have k : (N (Therm.unit.top ⟨t.l, lower.le, (width.trans upper).le⟩)).sliceLow
        (t := Therm.unit.top ⟨t.l, lower.le, (width.trans upper).le⟩)
        ⟨t.u, width.le, upper.le⟩ = N t :=
      hN.low _ _ (by simpa [Therm.width] using width)
    have k' := hN.high Therm.unit ⟨t.l, lower.le, (width.trans upper).le⟩
      (by simpa [Therm.width] using width.trans upper)
    show _ = (N t).full
    rw [← k, ← k']
    refine (full_hl _ _ _).trans (Eq.trans ?_ (full_hl _ _ _).symm)
    exact clip.symm

namespace Setting

variable {C : ℝ} {Z : ThermalSequence ℕ} {a : Activation Z.B} (h : Setting C Z a)

/-- [A, §G.6, lines 13036–13037].
Identification in `𝒫` gives interleaving at every positive shift: slow
nodes at `ρ` distance zero have vanishing shifted defects in both
directions in macroscopic units. -/
theorem interleaves {x y : Stick Z.B} (hx : h.o.Slow x) (hy : h.o.Slow y)
    (hxy : h.o.gapDist x y = 0) : Interleaves x y := by
  obtain ⟨e, e'⟩ := add_eq_zero.mp hxy
  exact fun s hs => ⟨h.Dshift_of_gap hx hy e hs, h.Dshift_of_gap hy hx e' hs⟩

/-- [A, §G.6, lines
13037–13040], with Proposition D.9(2) (`prop:Dpurity`, line 8628) and
§F.8 (`sec:F8`, line 11139). A kept node interleaving with the pure
activation `A⁻` has interior slices agreeing in order with those of
`A⁻`, which are the activations for the smaller interval. -/
theorem slice_minus (c : Core) {y : Stick Z.B} (hy : h.o.Kept y)
    (hi : Interleaves y (a.minus Therm.unit)) : (c.slice y).obj = (a.minus c.t).obj :=
  slice_eq c h.traced.minus h.pilot.dim.minus_edge.pure (h.good hy.toSlow) hi

/-- [A, §G.6, lines
13037–13040], with Proposition D.9(2) (`prop:Dpurity`, line 8628) and
§F.8 (`sec:F8`, line 11139). A kept node interleaving with the pure
activation `A⁺` has interior slices agreeing in order with those of
`A⁺`, which are the activations for the smaller interval. -/
theorem slice_plus (c : Core) {y : Stick Z.B} (hy : h.o.Kept y)
    (hi : Interleaves y (a.plus Therm.unit)) : (c.slice y).obj = (a.plus c.t).obj :=
  slice_eq c h.traced.plus h.pilot.dim.plus_edge.pure (h.good hy.toSlow) hi

/-- A kept representative identified in `𝒫` with an entry of `S`
interleaves with the corresponding activation. -/
theorem interleaves_seed {y z : Stick Z.B} (hy : h.o.Kept y) (hz : h.o.Kept z)
    (p : Cabin h.o) (hp : p.Exact) (e : p.send y = p.send z) {w : Stick Z.B}
    (hw : z.obj = w.obj) : Interleaves y w := by
  have g : h.o.gapDist y z = 0 := by rw [← hp.dist hy hz, e, edist_self]
  have i := h.interleaves hy.toSlow hz.toSlow g
  intro s hs
  rw [← hw]
  exact i s hs

end Setting

/-- [A, §G.6, lines 13032–13040], with Sections D.9 (`sec:D9`,
line 8583) and F.8 (`sec:F8`, line 11139); both entries of `S` lie in `𝒫` (lines 12945–12946).

For every large stop parameter `C`, slice kept representatives of a
path through `S` (`InSitu`) to an interior interval. Identification
in `𝒫` at positions 0 and 1 gives interleaving at every positive
shift with the two pure activations. So the slices there agree in
order with the activations for the smaller interval. -/
theorem ends : ∀ᶠ C in atTop, ∀ (Z : ThermalSequence ℕ) (a : Activation Z.B), Z.Actual a →
    a.TracedActivation Z.K CuspComparison.bound →
    (∃ R : LevelThreeModel, a.Theta Z.K R.p) →
    ∀ (c : Core) (x : ℤ → ComplexBandFamily Z.B c.t Unit),
      InSitu (Oven.mk Z.K C) Vec.gauge a c x →
      (x 0).obj = (a.minus c.t).obj ∧ (x 1).obj = (a.plus c.t).obj := by
  filter_upwards [setting] with C hC
  rintro Z a hZ ht hR c _ ⟨p, hp, v, y, hy, hv, rfl⟩
  have h := hC Z a hZ ht hR
  have e₀ : p.send (y ⟨0, trivial⟩) = p.send (h.o.seed a).1 :=
    (hy.send _).trans (congrArg Prod.fst hv)
  have e₁ : p.send (y ⟨1, trivial⟩) = p.send (h.o.seed a).2 :=
    (hy.send _).trans (congrArg Prod.snd hv)
  exact ⟨h.slice_minus c (hy.kept _)
      (h.interleaves_seed (hy.kept _) h.seed_kept.1 p hp e₀ h.pilot.seed1_eq),
    h.slice_plus c (hy.kept _)
      (h.interleaves_seed (hy.kept _) h.seed_kept.2 p hp e₁ h.pilot.seed2_eq)⟩

end

end SectionConjecture.LogBound.GridInputs
