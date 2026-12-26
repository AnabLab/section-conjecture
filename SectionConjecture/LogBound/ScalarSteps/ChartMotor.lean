import SectionConjecture.LogBound.ScalarSteps.SourceStep
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArchData
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.TailBounds
import OAI.NumberTheory.Transcendence.Schanuel.Shear.Estimate

/-!
# Reading the Archimedean chart in the scalar transport system

The interpolation of a disk enters the estimate through its centre.
Use the interpolation of `SurfaceEnergy.JetCost` on stabilized cells
throughout, including on the balanced core of the thermal system.
The GHZ identities, which involve only the metric and the action,
can still be taken from the pinned system.

The input is a GHZ system on the given pod at the given heat.
The chart embeds on the same register. Its loops and strip bounds
give inputs to `source_leg`. The final displacement transfers to
arbitrary joint representatives with their two endpoint costs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter OAI.NumberTheory.Transcendence
open Schanuel Presentation Circuit ShiftedLattice CAT
open PeriodBounds HodgeBounds.FourierGates SurfaceEnergy.JetCost

variable {ι : Type} {W : Env ι} [InterpolationSystem] [Disk.AtHeat W]

variable (G : GHZ.System W)

private abbrev basis := @GHZ.System.motor ι W _ _ G _ Disk.HasSystem.holds _

/-- Keep the same metric core and the same wire states as the pinned
thermal system. Choose the disk interpolation of the actual chart. -/
def motor : ThermalSystem W.thermalScale where
  state := CoreState (Stable (Cell W))
  run_congr := (basis G).run_congr
  perm_small := (basis G).perm_small
  ghz := (basis G).ghz
  cold := (basis G).cold
  pack_cold := (basis G).pack_cold
  run_cold := (basis G).run_cold
  cold_unit := (basis G).cold_unit
  ghz_zero := (basis G).ghz_zero
  ghz_unit := (basis G).ghz_unit
  pack_ghz := (basis G).pack_ghz
  dist_ghz_sq := (basis G).dist_ghz_sq
  run_ghz := (basis G).run_ghz
  ghz_ctrl := (basis G).ghz_ctrl
  ghz_unitary := (basis G).ghz_unitary

variable {X Y : ThermalReg W.thermalScale}

def value : motor G X → Stable (Cell W) X := CoreState.val

theorem isometry_value : Isometry (value G (X := X)) := CoreState.isometry_val

theorem wMap_value : WMap (value G (X := X)) := CoreState.wMap_val

/-- Restrict the chart's clipping cost to its balanced core. -/
@[instance_reducible] def buffered : (motor G).Buffered where
  tail A := CoreState.coreFee (X := Stable (Cell W)) (A := A)
  wTail A := CoreState.wFee (X := Stable (Cell W)) (A := A)
  massTail := CoreState.massFee (X := Stable (Cell W))
  tailNorm_ghz h _ _ _ _ a b s :=
    (@GHZ.System.buffered ι W _ _ _ Disk.HasSystem.holds _ G).tailNorm_ghz h a b s
  dist_run_close g _ hs h x := CoreState.dist_run_close g hs h x

@[instance_reducible] def equipment : (motor G).Kit :=
  letI : (motor G).Buffered := buffered G
  let p := CoreState.rowMapFee (X := Stable (Cell W))
  { gauge := inferInstanceAs (Disk.Gauge (CoreState (Stable (Cell W))))
    tightFix := ⟨fun g h _ =>
      @GHZ.System.rigidity ι W _ _ G _ _ _ Disk.HasSystem.holds _ g h⟩
    unitCtrl := @GHZ.System.motor_unitCtrl ι W _ _ G _ Disk.HasSystem.holds _
    dialLaw := @GHZ.System.motor_dialLaw ι W _ _ G _ Disk.HasSystem.holds _
    flame := by
      have h := @GHZ.System.motor_flame ι W _ _ _ Disk.HasSystem.holds _ _
        G ExteriorCost.MidpointBound.holds
      exact ⟨h.one_le, h.bound⟩
    pal := p.choose
    tailed := p.choose_spec }

section Embed

variable {F : Pod ι} [Disk.AtHeat F.W] (U : GHZ.System F.W)
  {S : PeriodBounds.Mask (Safe F.C.mood)} [S.Full] {A B : Safe F.C.mood}

omit [Disk.AtHeat F.W] [S.Full] in
/-- The chart origin is the cold vector in the balanced core. -/
theorem origin_cell :
    (AuxiliaryCompletion.o F.C S A).cell = (basePt A.post : Stable (Cell F.W) A.post) := by
  rw [AuxiliaryCompletion.o, AuxiliaryCompletion.cell_put, Zone.toCell_hallO]
  exact Stable.pure_basePt

/-- Use the actual balanced point as a constant state in the model. -/
def present (x : Dome F.C S A) : motor U A.post :=
  (⟨x.val.cell, by
    rw [← origin_cell (S := S), AuxiliaryCompletion.balanced_cell]
    exact x.balanced⟩ : CoreState (Stable (Cell F.W)) A.post)

omit [S.Full] in
theorem isometry_present : Isometry (present U (S := S) (A := A)) :=
  Isometry.of_dist_eq fun _ _ => rfl

theorem wMap_present : WMap (present U (S := S) (A := A)) where
  continuous := (isometry_present U).continuous
  map a b e := by
    let v : C(Circle, Stable (Cell F.W) A.post) :=
      ⟨_, (wMap_value U).continuous.comp b.continuous⟩
    apply (isometry_value U).injective
    rw [(wMap_value U).map b v (fun _ => rfl)]
    exact Dome.hosted.wMap.map a v fun z => congrArg (value U) (e z)

/-- Read a point on precisely the same register at the next limit. -/
def read (x : Dome F.C S A) : StateLimit (motor U) A.post :=
  StateLimit.pure (motor U) (present U x)

omit [S.Full] in
theorem isometry_read : Isometry (read U (S := S) (A := A)) :=
  (StateLimit.isometry_pure _).comp (isometry_present U)

theorem wMap_read : WMap (read U (S := S) (A := A)) :=
  (StateLimit.wMap_pure _).comp (wMap_present U)

omit [S.Full] in
theorem read_run (g : A ⇝ B) (x : Dome F.C S A) :
    read U (run g x) = run (R := ThermalReg F.W.thermalScale) g.toDoor (read U x) := by
  rw [read, read, ← StateLimit.pure_run]
  rfl

omit [S.Full] in
theorem read_pack (x : Dome F.C S A) (y : Dome F.C S B) :
    read U (x ⊠ y) = pack (R := ThermalReg F.W.thermalScale) (read U x) (read U y) := by
  rw [read, read, read, ← StateLimit.pure_pack]
  rfl

/-- Supply a loop to the thermal estimate without changing its good
set, its radius, or the error at the centre. -/
theorem loop (x y : Dome F.C S A) (f : C(Circle, Dome F.C S A))
    (p : Circle → (A.post ⇝ A.post)) (good : Set Circle) {ε r : ℝ}
    (hc : dist (wCenter f) y ≤ ε) (hr : ∀ z, dist (f z) x ≤ r)
    (hb : ∀ z ∈ good, dist (f z).val.cell (run (p z) x.val.cell) ≤ ε) :
    ∃ v : C(Circle, StateLimit (motor U) A.post), dist (wCenter v) (read U y) ≤ ε ∧
      (∀ z, dist (v z) (read U x) ≤ r) ∧ ∀ z ∈ good,
        dist (v z) (run (R := ThermalReg F.W.thermalScale) (p z) (read U x)) ≤ ε := by
  let v : C(Circle, StateLimit (motor U) A.post) :=
    ⟨_, (isometry_read U).continuous.comp f.continuous⟩
  refine ⟨v, ?_, fun z => ((isometry_read U).dist_eq (f z) x).trans_le (hr z), ?_⟩
  · rw [← (wMap_read U).map f v (fun _ => rfl), (isometry_read U).dist_eq]
    exact hc
  · intro z hz
    change dist (read U (f z)) _ ≤ _
    rw [read, read, ← StateLimit.pure_run, StateLimit.dist_pure]
    exact hb z hz

/-- For a door acting on the new mode alone the model charge is
exactly its displacement on the finite origin. -/
theorem cold_charge (g : X ⇝ X) :
    dist (run g (StateLimit.cold (motor G) X)) (StateLimit.cold (motor G) X) =
      dist (run g (cellO W X)) (cellO W X) := by
  rw [StateLimit.cold, ← StateLimit.pure_run, StateLimit.dist_pure]
  change dist (run g (basePt X : Stable (Cell W) X)) (basePt X) = _
  rw [← Stable.pure_basePt, ← Stable.pure_run, Stable.dist_pure]
  rfl

/-- Move a pair of arbitrary finite representatives instead of the
model pair. Distances to their images are paid once at each end. -/
theorem finite_charge (g : X ⇝ Y) (x : motor G X) (y : motor G Y)
    (a : Cell W X) (b : Cell W Y) :
    dist (run g a) b ≤ dist (Stable.pure a) (value G x) +
      dist (run g (StateLimit.pure (motor G) x)) (StateLimit.pure (motor G) y) +
      dist (value G y) (Stable.pure b) := by
  rw [← StateLimit.pure_run, StateLimit.dist_pure, ← Stable.dist_pure (run g a),
    Stable.pure_run]
  refine (dist_triangle _ (value G y) _).trans (add_le_add ?_ le_rfl)
  refine (dist_triangle _ (run g (value G x)) _).trans_eq ?_
  rw [dist_run]
  rfl

omit [S.Full] in
/-- Bound a marked step on the original finite register by the step
with an exact cold mode. Only the two comparison points are products.
Both finite representatives may have arbitrary correlations. -/
theorem jet_charge (p q : A.post ⇝ A.post) (x y : Dome F.C S A)
    (M : ThermalReg F.W.thermalScale) (d : M ◇ A.post ⇝ M ◇ A.post)
    (a b : Cell F.W (M ◇ A.post)) {δ : ℝ}
    (fee : dist
        (run d (StateLimit.cold (motor U) M ⊠ run (R := ThermalReg F.W.thermalScale) p (read U x)))
        (StateLimit.cold (motor U) M ⊠ run (R := ThermalReg F.W.thermalScale) q (read U y)) ≤ δ) :
    dist (run d a) b ≤
      dist (Stable.pure a) (basePt M ⊠ run (R := ThermalReg F.W.thermalScale) p x.val.cell) +
      δ + dist (basePt M ⊠ run (R := ThermalReg F.W.thermalScale) q y.val.cell) (Stable.pure b) := by
  rw [read, read, StateLimit.cold, ← StateLimit.pure_run, ← StateLimit.pure_run,
    ← StateLimit.pure_pack, ← StateLimit.pure_pack] at fee
  exact (finite_charge U d _ _ a b).trans (add_le_add (add_le_add le_rfl fee) le_rfl)

attribute [local instance] equipment

omit [S.Full] in
/-- The state tail can be paid by any approximation in a bounded
strip in the chart. The approximation need not itself be balanced. -/
theorem tail_strip (x : Dome F.C S A) {z : AuxiliaryCompletion F.C S A} {s : ℝ}
    (hz : Strip z (AuxiliaryCompletion.o F.C S A) s) :
    tailNorm (StateLimit.cold (motor U) A.post) (read U x) s ≤ dist x.val z := by
  rw [tailNorm_comm, StateLimit.cold, read]
  have h := ((StateLimit.lim_pure (motor U) (present U x)).tailNorm
    (StateLimit.lim_pure _ ((motor U).cold A.post)) s)
  apply le_of_tendsto' h
  intro n
  change dist x.val.cell (clip x.val.cell (basePt A.post) (max s 0)) ≤ _
  rw [max_eq_left hz.nonneg, ← origin_cell (S := S)]
  exact clip_nearest hz x.val

end Embed

end

end SectionConjecture.LogBound.ScalarSteps
