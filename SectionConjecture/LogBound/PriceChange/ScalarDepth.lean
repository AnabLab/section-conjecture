import SectionConjecture.LogBound.PriceChange.RoleRoute

/-!
# A common depth for the unused Tate argument

Trchoice §23.1 and trcal 114–189. A scalar program has a two-variable
branch, but its Tate paths use only the cusp root. Set the other
depth to the cusp depth before issuing the paired seeds. The same
field test, truncation signals, actions and calibration still apply.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open FullRows
open scoped Grid Alphabet Classical

local instance depthSky : InterpolationSystem := recovery.sky

namespace Program

variable {k η J ε : ℝ} (v : Program k η J ε)

/-- Take the full permissible depth of the auxiliary variable. -/
abbrev cuspDepth : Program k η J ε :=
  { v with ℓ := { v.ℓ with S := fun _ => v.ℓ.S false } }

/-- The limiting case of the order constraint is allowed, and the
old cusp inequality supplies both air tests. -/
theorem tested_cuspDepth {M : ℕ} (h : v.P.TestedData v.o v.d k η v.σ v.φ v.ℓ M) :
    v.P.TestedData v.o v.d k η v.σ v.φ v.cuspDepth.ℓ M where
  fit := ⟨h.fit.two, h.fit.pos, h.fit.one, le_rfl, h.fit.d_pos, h.fit.high⟩
  rate := h.rate
  degree := h.degree
  cover := h.cover
  air _ := h.air false

variable (r : ∀ z, CuspPath.Family v.P v.o v.d (band v.ι v.p z))
    (hr : v.mesh = tateMesh r)

include hr in
/-- The vertical tests and the radial tests see the same full signal. -/
theorem signal_cuspDepth (z : v.B × Fin v.N) :
    (v.mesh z).signalAt v.σ v.cuspDepth.ℓ.S = (v.mesh z).signalAt v.σ v.ℓ.S := by
  rw [hr, CuspPath.signal_eq, CuspPath.signal_eq]
  rfl

private theorem eval_cuspDepth {X : Type} (A : Matrix X X (Puiseux Unit v.K))
    {x y : Spin} (h : x false = y false) :
    (v.cuspDepth.ℓ.port v.place x).evalM (A.map (Puiseux.rename cuspSlot)) =
      (v.ℓ.port v.place y).evalM (A.map (Puiseux.rename cuspSlot)) := by
  have he : (v.cuspDepth.ℓ.port v.place x).z ∘ cuspSlot = (v.ℓ.port v.place y).z ∘ cuspSlot := by
    funext i
    change _ * ((x false : Circle) : ℂ) = _ * ((y false : Circle) : ℂ)
    rw [h]
    rfl
  rw [Port.evalM, Port.evalM, Puiseux.evalM_rename, Puiseux.evalM_rename, he]
  rfl

variable (cover : ↑v.o.2.1 ⊆ Set.range v.φ)

include hr cover in
/-- At arbitrary sampled phases, preserve the bounded move itself.
The auxiliary phase can be changed independently on every day. -/
theorem play_cuspDepth (b : ChargeScale ℕ) (n : ℕ) (z : v.B × Fin v.N)
    (x y : ℕ → Spin) (h : ∀ i, x i false = y i false) :
    v.cuspDepth.ℓ.play b v.place x _ (v.gates n z) =
      v.ℓ.play b v.place y _ (v.gates n z) := by
  have hg (i : ℕ) : v.gates n z i ∈ Set.range (renameGate cuspSlot) := by
    unfold gates
    rw [hr]
    exact tate_slot r cover k η n z i
  unfold PrescribedBranch.play pilot
  refine congrArg₂ (Ferry.make _) (funext fun i => ?_) (funext fun i => ?_)
  · obtain ⟨f, hf⟩ := hg i
    rw [← hf, renameGate_val]
    exact v.eval_cuspDepth _ (h i)
  · obtain ⟨f, hf⟩ := hg i
    rw [← hf, renameGate_inv_val]
    exact v.eval_cuspDepth _ (h i)

variable [OriginalSpaceLaws] {a : ThermalData k} (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (song : Spin → BlockStates v.ι v.R a.c.fuel.A)

include hr cover in
theorem act_cuspDepth (θ : Spin) :
    act v.cuspDepth.ℓ v.place v.gates I θ = act v.ℓ v.place v.gates I θ := by
  funext n z
  exact v.play_cuspDepth r hr cover a.c.pod.b n z _ _ (fun _ => rfl)

include hr cover in
theorem register_cuspDepth (z : v.B × Fin v.N) :
    register v.cuspDepth.ℓ v.place v.gates I song J v.temp.width z =
      register v.ℓ v.place v.gates I song J v.temp.width z := by
  have ha := funext (v.act_cuspDepth r hr cover (a := a) I)
  unfold register
  rw [ha]

variable [Arena.Facts] {v I song}

/-- Reuse the same loop witnesses, error constants and vertical
estimates, with all the original songs and inputs. -/
def Calibration.cuspDepth (c : v.Calibration a I song)
    (r : ∀ z, CuspPath.Family v.P v.o v.d (band v.ι v.p z))
    (hr : v.mesh = tateMesh r) : v.cuspDepth.Calibration a I song where
  H := c.H
  e := c.e
  δ := c.δ
  D := c.D
  L := c.L
  M := c.M
  field := v.tested_cuspDepth c.field
  cost := c.cost
  pos := c.pos
  small := c.small
  ready := c.ready
  room := c.room
  height := c.height
  size := c.size
  amplitude := c.amplitude
  bound := c.bound
  positive := c.positive
  unit := c.unit
  tiny := c.tiny
  balance := c.balance
  loops z θ := by
    obtain ⟨u, hu, ht⟩ := c.loops z θ
    refine ⟨u, ?_, ?_⟩
    · unfold register at hu
      rw [← funext (v.act_cuspDepth r hr c.field.cover (a := a) I)] at hu
      exact hu
    · rw [← v.signal_cuspDepth r hr z] at ht
      exact ht
  vertical z hz := by
    have h := c.vertical z hz
    rw [← v.signal_cuspDepth r hr z] at h
    exact h

end Program

namespace ArchSlice.Paired

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
  {k η J ε G e : ℝ} {M : ℕ}
  [OriginalSpaceLaws] [Arena.Facts] {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
  (v : Paired a ι I w η J ε e G M)

/-- Change the branch before taking the seed, keeping the same
scalar gates and both target points. -/
def cuspDepth : Paired a ι I w η J ε e G M :=
  { v with
    scalar := v.scalar.cuspDepth
    height := (v.scalar_depth_pos false).le
    fixed := v.fixed.cuspDepth v.paths v.cusp }

omit [Arena.Facts] in
/-- The actual prepared scalar point agrees even with an unrelated
auxiliary phase at the new depth. Only the cusp phase is shared. -/
theorem scalar_face_cuspDepth (n : ℕ) (x y : Spin) (h : x false = y false) :
    Aface v.scalar.cuspDepth.ℓ v.scalar.place v.scalar.gates v.scalar.prep
      v.scalar.q J v.scalar.t I n x =
    Aface v.scalar.ℓ v.scalar.place v.scalar.gates v.scalar.prep
      v.scalar.q J v.scalar.t I n y := by
  have ha : act v.scalar.cuspDepth.ℓ v.scalar.place v.scalar.gates I x =
      act v.scalar.ℓ v.scalar.place v.scalar.gates I x :=
    v.scalar.act_cuspDepth v.paths v.cusp v.fixed.field.cover (a := retained a) I x
  rw [Aface_eq, Aface_eq, ha]
  unfold RecoveryOrders.serve
  rw [funext (v.private_scalar n x y h)]

end ArchSlice.Paired

namespace ArchSlice.MarkedArray

local instance depthRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)

open PriceChange.RoleSlots

/-- Normalize each scalar branch before issuing the array. The original
entry map, coefficient fields, gates, songs and moving data remain fixed. -/
def cuspDepth : MarkedArray a ι w η J α e G M entry where
  paired ν t γ j := (v.paired ν t γ j).cuspDepth

variable {v i}

def CommonCusps.cuspDepth (c : v.CommonCusps i) : v.cuspDepth.CommonCusps i where
  em := c.em
  es := c.es
  Sm := c.Sm
  Ss := c.Ss
  pos := c.pos
  pos' := c.pos'
  order := c.order
  order' := c.order'
  height := c.height
  height' := c.height'

theorem FieldCover.cuspDepth {K : Type} [Field K] {φ : K →+* qbar}
    (h : v.FieldCover i φ) : v.cuspDepth.FieldCover i φ :=
  ⟨h.program, h.inputs⟩

/-- The scalar inputs of both role routes, with no hypothesis on
the original auxiliary depths. -/
theorem CommonCusps.scalarRoles (c : v.CommonCusps i) (q : Orders) (D : Depths)
    (hd : c.es = q.es) (hS : c.Ss = D.Ss.val) :
    v.cuspDepth.ScalarRoles i q { D with auxiliary := D.Ss } :=
  v.cuspDepth.scalarRoles_of_cusps i q _ c.cuspDepth hd hS fun j => (c.height' j).trans hS

end ArchSlice.MarkedArray

end
end SectionConjecture.LogBound.SeedEstimates
