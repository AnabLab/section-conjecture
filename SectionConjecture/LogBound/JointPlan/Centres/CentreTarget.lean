import SectionConjecture.LogBound.JointPlan.Centres.SplitTargets
import SectionConjecture.LogBound.JointPlan.Centres.DiskIdentify
import SectionConjecture.LogBound.JointPlan.Centres.DiskDescent

/-!
# Doubt 3: the centre of the moving disk at the nominated moving target

Doubt 3 of #3672 (trcal 114–189, trwindow 26–59). The moving centre `y 0` of the
issued disk must lie near the nominated moving target of the split product
(`ProbeProducts.movingTarget`) on the same lift. This is the `move` input of
`Link.of_targets`.

* `movingAt`: the transfer of the shifted ordinary moving point at an internal index.
* `movingAt_probe`: it is the band of the transferred probe, shifted by `-1/4`.
* `centre_probe`: when the central case of the disk carries the flags and markers of
  the probe (`CentralDisplay`), the centre bound of the disk (as `MovingInput.spec`
  states it, for `g = 1`) puts `y 0` near the transferred moving point. The bound is
  every standard multiple of `√(log k)`.
* `centre_probe_dy`: the same for a dyadic change of marking `g = dyGL U`, with the
  probe band relabelled by the mirror of `U⁻¹` (`OrientationData.rep_chime`).
* `centre_probe_dy_near`: the same when the central case is only near (`NearCases` at
  depth `c + 3`) a case carrying the display (`Measure.stable`).
* `stage_move`: with a fixed bound `κ √(log u)` against an ordinary target whose transfer
  is the relabelled probe band.
* `bandWire_star`, `arena_star`: the transferred band wire and arena are the internal line
  and arena on which the disk lives.
* `lineSamples`, `test_of_line`, `stageSpec_of_line`: `DiskDescent.StageSpec` from a field
  on the internal line (as `MovingInput.spec` gives it), through the transferred test of the
  ordinary statement, so without comparing the two typings of a transferred point.
* `stage_spec`: `StageSpec` at a stage with the bound `κ √(log u)`, from `SpecAt` for every
  marking and the centre bound of `centre_probe_dy` or `centre_probe_dy_near`.
* `rpow_star`: the transferred circle exponent `u ^ σ` is `k ^ β`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet Schanuel.Circuit
open Filter Topology
open Active Active.Stage Realization MeasuredFlags ScalarCopy ScalarCopy.Labels
open FlagInterpolation (Tape Fits ReindexesFlags)
open Centres Centres.WireSide MarkedWires MarkedSystems FormalFlags Jet.PowerFrame Availability
open Wire Wire.Register DiskCentre

attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {Z : Systems} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}

/-- The transfer of an ordinary point of the moving block at an internal index. -/
def movingAt [M : World] (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch)
    (x : ∀ i, (Q.engine i).arena (bandWireAt (sch := sch) a s Z.moving i).X) (i : ★ ℕ) :
    (((a.labels s sch.scale).band i).wire (columns Z.moving)).Register (Q.arenaAt i) :=
  ☆(x i)

/-- The shifted ordinary moving point of `movingTarget`, before the chart `eM`. -/
abbrev shiftedMoving (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (B : ℕ → LongBlocks Z)
    (i : ℕ) : (Q.engine i).arena (bandWireAt (sch := sch) a s Z.moving i).X :=
  (Q.engine i).arena.shift
    ((B i).movingPoint (W i) P (u i) (σ i) ((a.labels s sch.scale).region i)) (-ScaleCap.l)

/-- The transferred shifted moving point is the band of the transferred moving probe,
shifted by `-1/4` (`rig_lo`, `diskCap_lo`). -/
theorem movingAt_probe (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] (i : ★ ℕ),
      movingAt a s Q (shiftedMoving a s Q P W u σ B) i =
        ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P (Active.value u i)
          (Active.Stage.sample σ i) ✧((B i).F) ✧((B i).G) ✧((B i).w)).band
            ((a.labels s sch.scale).band i)).shift (diskCap.lo - rig.lo) := by
  eventually M =>
  intro _ _ i
  unfold movingAt shiftedMoving LongBlocks.movingPoint ProbeState.probeAt Labels.band
    GridInputs.Input.sheetAt Active.value Active.Stage.sample diskCap rig
  transfer +merge
  rw [show diskTherm.l = 0 from rfl, zero_sub]

/-- Doubt 3, the centre of the disk at the moving target, at one internal index. The
field `y` is the issued disk on the moving block. Its centre bound is the one of
`MovingInput.spec` for `g = 1`: near the recast of every representative of the
measurement of the central case `X`. If `X` carries the flags and markers of the
moving probe of the lift (`CentralDisplay`), then `y 0` is within every standard
multiple of `√(log k)` of the transferred shifted moving point. -/
theorem centre_probe (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns Z.moving).E]
      [DecidableEq (columns Z.moving).E] (i : ★ ℕ) {c : ℕ}
      (m : GridSystem (Active.value u i) (Q.arenaAt i) c)
      (hβ : m.Generic (Active.Stage.sample σ i)) {X : Case (columns Z.moving).E} {R : ℕ}
      (y : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Field (Q.arenaAt i)),
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (Q.sheetAt W i) j) (m.node j)) →
      ☆(Fits P (B i).F) → ☆(Fits P (B i).G) →
      (∀ j, |asVec ℝ (columns Z.moving).E ✧((B i).w) j| ≤ P) →
      CentralDisplay (I := (columns Z.moving).E) (Active.value u i) X ✧((B i).F) ✧((B i).G)
        ✧((B i).w) →
      X.Costs (Active.value u i) R →
      (∀ m' : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i),
        m.toRegisterModel.Rep m'
          (untwist 1 ((Active.measure m hβ).run ((a.labels s sch.scale).band i) X)) →
        ∀ ε : ★ℝ, 0 < st ε →
          rd (y 0) (m'.shift (diskCap.lo - rig.lo)) ≤ ε * sSqrt (sLog (Active.value u i))) →
      ∀ ε : ★ℝ, 0 < st ε →
        rd (y 0) (movingAt a s Q (shiftedMoving a s Q P W u σ B) i) ≤
          ε * sSqrt (sLog (Active.value u i)) := by
  eventually M =>
  intro _ _ _ _ i c m hβ X R y sound hF hG hw hX hc hcen ε hε
  obtain ⟨F, hF'⟩ : ∃ F : iFlt ℂ (columns Z.moving).E, F = ✧((B i).F) := ⟨_, rfl⟩
  obtain ⟨G, hG'⟩ : ∃ G : iFlt ℂ (columns Z.moving).E, G = ✧((B i).G) := ⟨_, rfl⟩
  rw [← hF', ← hG'] at hX
  have hrep := ‡(rep_probe_central P) (columns Z.moving).E m hβ (Q.sheetAt W i)
    F G ✧((B i).w) ((a.labels s sch.scale).band i) sound
    (by transfer [hF, hF']; subst hF'; exact hF)
    (by transfer [hG, hG']; subst hG'; exact hG) hw hX hc
  rw [‡(movingAt_probe a s Q P W u σ B) i, ← hF', ← hG']
  exact hcen _ hrep ε hε

/-- `centre_probe` for a dyadic change of marking `g = dyGL U` with `U` integral, as in
`OrientationData.rep_chime`: the centre bound of the disk is for `untwist g`, and `y 0` is
near the band of the probe relabelled by `r`, which mirrors `J.pMap U⁻¹`. Whether `r`
agrees with the chart `eM` of the target is a separate identity. -/
theorem centre_probe_dy (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns Z.moving).E]
      [DecidableEq (columns Z.moving).E] (i : ★ ℕ) {c : ℕ}
      (m : GridSystem (Active.value u i) (Q.arenaAt i) c)
      (hβ : m.Generic (Active.Stage.sample σ i)) {X : Case (columns Z.moving).E} {R : ℕ}
      (y : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Field (Q.arenaAt i))
      (U : GL (columns Z.moving).E (★ℤ_[2]))
      (r : Relabel (((a.labels s sch.scale).band i).line (columns Z.moving).E)
        (((a.labels s sch.scale).band i).line (columns Z.moving).E)),
      r.Mirrors (((a.labels s sch.scale).band i).pMap U⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (Q.sheetAt W i) j) (m.node j)) →
      ☆(Fits P (B i).F) → ☆(Fits P (B i).G) →
      (∀ j, |asVec ℝ (columns Z.moving).E ✧((B i).w) j| ≤ P) →
      CentralDisplay (I := (columns Z.moving).E) (Active.value u i) X ✧((B i).F) ✧((B i).G)
        ✧((B i).w) →
      X.Costs (Active.value u i) R →
      (∀ m' : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i),
        m.toRegisterModel.Rep m'
          (untwist (dyGL U) ((Active.measure m hβ).run ((a.labels s sch.scale).band i) X)) →
        ∀ ε : ★ℝ, 0 < st ε →
          rd (y 0) (m'.shift (diskCap.lo - rig.lo)) ≤ ε * sSqrt (sLog (Active.value u i))) →
      ∀ ε : ★ℝ, 0 < st ε →
        rd (y 0) ((r.play ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P
            (Active.value u i) (Active.Stage.sample σ i) ✧((B i).F) ✧((B i).G)
            ✧((B i).w)).band ((a.labels s sch.scale).band i))).shift (diskCap.lo - rig.lo)) ≤
          ε * sSqrt (sLog (Active.value u i)) := by
  eventually M =>
  intro _ _ _ _ i c m hβ X R y U r hr sound hF hG hw hX hc hcen ε hε
  obtain ⟨F, hF'⟩ : ∃ F : iFlt ℂ (columns Z.moving).E, F = ✧((B i).F) := ⟨_, rfl⟩
  obtain ⟨G, hG'⟩ : ∃ G : iFlt ℂ (columns Z.moving).E, G = ✧((B i).G) := ⟨_, rfl⟩
  rw [← hF', ← hG'] at hX
  have hrep := ‡(rep_probe_central P) (columns Z.moving).E m hβ (Q.sheetAt W i)
    F G ✧((B i).w) ((a.labels s sch.scale).band i) sound
    (by transfer [hF, hF']; subst hF'; exact hF)
    (by transfer [hG, hG']; subst hG'; exact hG) hw hX hc
  rw [untwist_one] at hrep
  refine hcen _ ?_ ε hε
  rw [untwist_push (dy_both U), ← map_inv,
    show (dyGL U⁻¹).val = U⁻¹.val.map dyMap from rfl, (numer_dy _).push, ← hF', ← hG']
  exact hrep.play hr

/-- `centre_probe_dy` when the central case `X` of the disk is only near (`NearCases` at
depth `c + 3`) a case `Y` carrying the moving block of the display (`rep_probe_input`). -/
theorem centre_probe_dy_near (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch)
    (P : ℕ) (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns Z.moving).E]
      [DecidableEq (columns Z.moving).E] (i : ★ ℕ) {c : ℕ}
      (m : GridSystem (Active.value u i) (Q.arenaAt i) c)
      (hβ : m.Generic (Active.Stage.sample σ i)) {X Y : Case (columns Z.moving).E} {R : ℕ}
      (y : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Field (Q.arenaAt i))
      (U : GL (columns Z.moving).E (★ℤ_[2]))
      (r : Relabel (((a.labels s sch.scale).band i).line (columns Z.moving).E)
        (((a.labels s sch.scale).band i).line (columns Z.moving).E)),
      r.Mirrors (((a.labels s sch.scale).band i).pMap U⁻¹.val) →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (Q.sheetAt W i) j) (m.node j)) →
      ☆(Fits P (B i).F) → ☆(Fits P (B i).G) →
      (∀ j, |asVec ℝ (columns Z.moving).E ✧((B i).w) j| ≤ P) →
      CentralDisplay (I := (columns Z.moving).E) (Active.value u i) Y ✧((B i).F) ✧((B i).G)
        ✧((B i).w) →
      Y.Costs (Active.value u i) R → Valid (Active.value u i) ((a.labels s sch.scale).band i) →
      X.Good (Active.value u i) →
      X.NearCases (Active.value u i) (Active.Stage.sample σ i) (c + 3) Y →
      (∀ m' : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i),
        m.toRegisterModel.Rep m'
          (untwist (dyGL U) ((Active.measure m hβ).run ((a.labels s sch.scale).band i) X)) →
        ∀ ε : ★ℝ, 0 < st ε →
          rd (y 0) (m'.shift (diskCap.lo - rig.lo)) ≤ ε * sSqrt (sLog (Active.value u i))) →
      ∀ ε : ★ℝ, 0 < st ε →
        rd (y 0) ((r.play ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P
            (Active.value u i) (Active.Stage.sample σ i) ✧((B i).F) ✧((B i).G)
            ✧((B i).w)).band ((a.labels s sch.scale).band i))).shift (diskCap.lo - rig.lo)) ≤
          ε * sSqrt (sLog (Active.value u i)) := by
  eventually M =>
  intro _ _ _ _ i c m hβ X Y R y U r hr sound hF hG hw hY hc hJ hXg hn hcen ε hε
  obtain ⟨F, hF'⟩ : ∃ F : iFlt ℂ (columns Z.moving).E, F = ✧((B i).F) := ⟨_, rfl⟩
  obtain ⟨G, hG'⟩ : ∃ G : iFlt ℂ (columns Z.moving).E, G = ✧((B i).G) := ⟨_, rfl⟩
  rw [← hF', ← hG'] at hY
  have hrep := ‡(rep_probe_central P) (columns Z.moving).E m hβ (Q.sheetAt W i)
    F G ✧((B i).w) ((a.labels s sch.scale).band i) sound
    (by transfer [hF, hF']; subst hF'; exact hF)
    (by transfer [hG, hG']; subst hG'; exact hG) hw hY hc
  rw [untwist_one] at hrep
  refine hcen _ ?_ ε hε
  rw [(Active.measure m hβ).stable hJ hXg ⟨R, hc⟩ hn, untwist_push (dy_both U), ← map_inv,
    show (dyGL U⁻¹).val = U⁻¹.val.map dyMap from rfl, (numer_dy _).push, ← hF', ← hG']
  exact hrep.play hr

/-- `1/n ≤ κ` bounds the transferred `√(log u)` by the transfer of `κ √(log u)`. -/
theorem inv_le_bound (u : ℕ → ℕ) (κ : ℝ) (n : ℕ) (hn : (n : ℝ)⁻¹ ≤ κ) :
    ∀ᵂ M, ∀ i : ★ ℕ, ((☆n : ★ℕ) : ★ℝ)⁻¹ * sSqrt (sLog (Active.value u i)) ≤
      ☆(κ * √(Real.log (u i : ℝ))) := by
  eventually M =>
  intro i
  unfold Active.value sSqrt sLog
  transfer +merge
  exact mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)

/-- The standard part of `1/n`, transferred. -/
theorem st_inv_fixed (n : ℕ) : ∀ᵂ M, st (((☆n : ★ℕ) : ★ℝ)⁻¹) = (n : ℝ)⁻¹ := by
  eventually M =>
  rw [← ‡(natCast_fixed n), coeNR, map_natCast, st_inv, st_natCast]

/-- Doubt 3, the move bound at one stage with a fixed standard bound. The relabelled probe
band is assumed to be the transfer of the ordinary target `Pt i` (for `U = 1` and `r` the
identity this is `movingAt_probe`), and the centre `y 0` of the issued disk near it, as
`centre_probe_dy` or `centre_probe_dy_near` give. Then `y 0` is within the transfer of
`κ √(log u)` of `Pt i`, for any `κ > 0`: the centre half of `DiskDescent.StageSpec`. -/
theorem stage_move (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z)
    (Pt : ∀ j, (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X)
    (κ : ℝ) (n : ℕ) (hn : 0 < n) (hκ : (n : ℝ)⁻¹ ≤ κ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] (i : ★ ℕ)
      (y : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Field (Q.arenaAt i))
      (r : Relabel (((a.labels s sch.scale).band i).line (columns Z.moving).E)
        (((a.labels s sch.scale).band i).line (columns Z.moving).E)),
      ((☆(Pt i) : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i)) =
        (r.play ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P
          (Active.value u i) (Active.Stage.sample σ i) ✧((B i).F) ✧((B i).G)
          ✧((B i).w)).band ((a.labels s sch.scale).band i))).shift (diskCap.lo - rig.lo)) →
      (∀ ε : ★ℝ, 0 < st ε →
        rd (y 0) ((r.play ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P
            (Active.value u i) (Active.Stage.sample σ i) ✧((B i).F) ✧((B i).G)
            ✧((B i).w)).band ((a.labels s sch.scale).band i))).shift (diskCap.lo - rig.lo)) ≤
          ε * sSqrt (sLog (Active.value u i))) →
      rd (y 0) (☆(Pt i) : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i)) ≤ ☆(κ * √(Real.log (u i : ℝ))) := by
  eventually M =>
  intro _ _ i y r hP hnear
  have hpos : 0 < st (((☆n : ★ℕ) : ★ℝ)⁻¹) := by
    rw [‡(st_inv_fixed n)]
    exact inv_pos.mpr (by exact_mod_cast hn)
  rw [hP]
  exact (hnear _ hpos).trans (‡(inv_le_bound u κ n hκ) i)

/-- The transferred band wire of the moving block is the internal line of its columns. -/
theorem bandWire_star (a : Family Z.shape h d) (s : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, (☆(bandWireAt (sch := sch) a s Z.moving i) : Wire) =
      ((a.labels s sch.scale).band i).line (columns Z.moving).E := by
  eventually M =>
  intro i
  unfold bandWireAt Labels.band columns Band.line Band.wire
  transfer
  rfl

/-- The transferred arena of the engine is the arena at the internal index. -/
theorem arena_star (Q : GridInputs.Input sch) :
    ∀ᵂ M, ∀ i : ★ ℕ, (☆((Q.engine i).arena) : ★ Arena) = Q.arenaAt i := by
  eventually M =>
  intro i
  unfold GridInputs.Input.arenaAt
  transfer
  rfl

/-- The transferred samples of a marking on the internal line of the moving block. -/
@[implicit_reducible] def lineSamples [M : World] (a : Family Z.shape h d) (s : ℕ)
    (Q : GridInputs.Input sch) {N : ℕ → Type}
    (smp : ∀ j, N j → ℂ → ℝ → (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X)
    (i : ★ ℕ) (ν : ★ (N i)) :
    Samples (Q.arenaAt i) (((a.labels s sch.scale).band i).line (columns Z.moving).E) :=
  ☆(smp i ν)

/-- The ordinary test from a field on the internal line of the moving block, with the
transferred `SpecAt` for every marking and its centre within the bound of the target. -/
theorem test_of_line (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch)
    {N : ℕ → Type} (T k S C' ε b : ℕ → ℝ) (sector : ℕ → Set ℝ)
    (smp : ∀ j, N j → ℂ → ℝ → (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X)
    (Pt : ∀ j, (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X) :
    ∀ᵂ M, ∀ (i : ★ ℕ)
      (y : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Field (Q.arenaAt i)),
      (∀ ν : ★ (N i), IsSpec ☆(T i) ☆(k i) ☆(S i) ☆(C' i) ☆(ε i)
        (lineSamples a s Q smp i ν) y ☆(sector i)) →
      rd (y 0) (☆(Pt i) : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i)) ≤ ☆(b i) →
      test {j | ∃ y : ℂ → (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X,
        (∀ ν, HodgeBounds.SpecAt (T j) (k j) (S j) (C' j) (ε j) (smp j ν) y (sector j)) ∧
          dist (y 0) (Pt j) ≤ b j} i := by
  eventually M =>
  intro i y hs hd
  unfold IsSpec lineSamples at hs
  unfold test
  transfer [hs, hd]
  exact ⟨y, hs, hd⟩

/-- `StageSpec` at a stage from a field on the internal line of the moving block, as
`MovingInput.spec` gives it: the transferred `SpecAt` for every marking and the centre within
the bound of the target, both in the typing of the disk (`test_of_line`,
`DiskDescent.stageSpec_of_test`). -/
theorem stageSpec_of_line (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch)
    {N : ℕ → Type} (T k S C' ε b : ℕ → ℝ) (sector : ℕ → Set ℝ)
    (smp : ∀ j, N j → ℂ → ℝ → (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X)
    (Pt : ∀ j, (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X) :
    ∀ᵂ M, ∀ (i : ★ ℕ)
      (y : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Field (Q.arenaAt i)),
      (∀ ν : ★ (N i), IsSpec ☆(T i) ☆(k i) ☆(S i) ☆(C' i) ☆(ε i)
        (lineSamples a s Q smp i ν) y ☆(sector i)) →
      rd (y 0) (☆(Pt i) : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i)) ≤ ☆(b i) →
      StageSpec T k S C' ε b sector smp Pt i := by
  eventually M =>
  intro i y hs hd
  exact ‡(stageSpec_of_test T k S C' ε b sector smp Pt) i
    (‡(test_of_line a s Q T k S C' ε b sector smp Pt) i y hs hd)

/-- Doubt 3 at one stage. The field of the issued disk has the transferred `SpecAt` for every
marking, and its centre is near the relabelled probe band, which is the transfer of the
ordinary target `Pt i`. Then `StageSpec` holds with the bound `κ √(log u)`, for any `κ > 0`. -/
theorem stage_spec (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z) {N : ℕ → Type} (T k S C' ε : ℕ → ℝ) (sector : ℕ → Set ℝ)
    (smp : ∀ j, N j → ℂ → ℝ → (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X)
    (Pt : ∀ j, (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X)
    (κ : ℝ) (n : ℕ) (hn : 0 < n) (hκ : (n : ℝ)⁻¹ ≤ κ) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] (i : ★ ℕ)
      (y : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Field (Q.arenaAt i))
      (r : Relabel (((a.labels s sch.scale).band i).line (columns Z.moving).E)
        (((a.labels s sch.scale).band i).line (columns Z.moving).E)),
      (∀ ν : ★ (N i), IsSpec ☆(T i) ☆(k i) ☆(S i) ☆(C' i) ☆(ε i)
        (lineSamples a s Q smp i ν) y ☆(sector i)) →
      ((☆(Pt i) : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i)) =
        (r.play ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P
          (Active.value u i) (Active.Stage.sample σ i) ✧((B i).F) ✧((B i).G)
          ✧((B i).w)).band ((a.labels s sch.scale).band i))).shift (diskCap.lo - rig.lo)) →
      (∀ δ : ★ℝ, 0 < st δ →
        rd (y 0) ((r.play ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P
            (Active.value u i) (Active.Stage.sample σ i) ✧((B i).F) ✧((B i).G)
            ✧((B i).w)).band ((a.labels s sch.scale).band i))).shift (diskCap.lo - rig.lo)) ≤
          δ * sSqrt (sLog (Active.value u i))) →
      StageSpec T k S C' ε (fun j => κ * √(Real.log (u j : ℝ))) sector smp Pt i := by
  eventually M =>
  intro _ _ i y r hs hP hnear
  exact ‡(stageSpec_of_line a s Q T k S C' ε (fun j => κ * √(Real.log (u j : ℝ))) sector
    smp Pt) i y hs
    (‡(stage_move a s Q P W u σ B Pt κ n hn hκ) i y r hP hnear)

/-- The transferred exponent `u j ^ σ j` is `k ^ β` at the internal index: the circle radius
`exp (-(k ^ β))` of `local_circle` is the transferred `exp (-S i)` for `S j = u j ^ σ j`. -/
theorem rpow_star (u : ℕ → ℕ) (σ : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, (☆((u i : ℝ) ^ σ i) : ★ℝ) = Active.value u i ^ Active.Stage.sample σ i := by
  eventually M =>
  intro i
  unfold Active.value Active.Stage.sample
  transfer +merge
  rfl

end

end SectionConjecture.LogBound.JointPlan.ProbeProducts
