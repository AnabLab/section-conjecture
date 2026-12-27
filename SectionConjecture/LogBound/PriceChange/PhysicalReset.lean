import SectionConjecture.LogBound.JointPlan.Centres.MovingReset
import SectionConjecture.LogBound.PriceChange.ChartUnits
import SectionConjecture.LogBound.PriceChange.HReset

/-!
# The final change of moving coordinates at the physical panel

Trmark 306–319 and trmean 23–35. The geometric reset goes into an
internal marking. The output permutation goes from that marking
to the nominated coordinates. Only the output sees this permutation.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound

namespace JointPlan.Centres.MarkedFibre

open OAI.AlgebraicGeometry.ZilberPink Grid Transport
open OAI.NumberTheory.Transcendence PeriodBounds DigitWindows Groups
open Schanuel Schanuel.Circuit HodgeBounds
open Nonstandard ValuedLattice MarkedWires Active Realization MeasuredFlags
open ProbeProducts ScalarCopy
open scoped Alphabet

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second group

variable {Z : Systems} {h d : ℕ} {Ω U : Type} [AddCommGroup U]

section Chart

variable {K : Region} {R : Ingress Z K h d} (m : MarkedFibre R Ω) (ω : Ω)
    (e f : CTag Z.moving.α K ≃+ U)

/-- The issued chart is the marked chart followed by e. Use f for the
fixed reference, independently of the choice of internal marking. -/
def output : AddAut U := ((m.moving ω).trans e).symm.trans f

/-- If the nominated chart is the original geometric one, undo
exactly the posting of the moving disk. -/
theorem output_geometric (x : Smooth Z.moving.α) :
    m.output ω e ((renameP K x.moveZ⁻¹).trans e) = (m.placed ω x e).symm := by
  apply AddEquiv.ext
  intro y
  rfl

/-- The same identity on the geometric point, without changing the ray. -/
theorem output_placed {A : Arena} (x : Smooth Z.moving.α) (z : A (CTag Z.moving.α K)) :
    run (m.output ω e ((renameP K x.moveZ⁻¹).trans e)).toEquiv
        (run ((m.reset ω x).trans e).toEquiv z) = run e.toEquiv z := by
  rw [m.output_geometric, ← m.placed_run]
  exact run_inv (X := A) (m.placed ω x e).toEquiv (run e.toEquiv z)

private theorem output_distance_raw {A : Arena} (z : A U) (y : A (CTag Z.moving.α K)) :
    dist (run (m.output ω e f).toEquiv z) (run f.toEquiv y) =
      dist z (run ((m.moving ω).trans e).toEquiv y) := by
  let E := (m.moving ω).trans e
  have hf : f.toEquiv = E.toEquiv.trans (m.output ω e f).toEquiv := by
    apply Equiv.ext
    intro y
    change f y = f (E.symm (E y))
    rw [E.symm_apply_apply]
  rw [hf]
  change dist (run (m.output ω e f).toEquiv z)
    (run (E.toEquiv ⨟ (m.output ω e f).toEquiv) y) = dist z (run E.toEquiv y)
  rw [run_seq, dist_run]

end Chart

variable {V : Flags.Survey} {sch : V.Schedule}
    (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
    (B : LongBlocks Z) {D : Ingress Z (a.band (sch.scale i)) h d}
    (m : MarkedFibre D Ω) (ω : Ω)
    (e f : CTag Z.moving.α (a.band (sch.scale i)) ≃+ U)

/-- A comparison on the internal output gives the same bound in the
one prescribed target chart. The geometric point can be approximate. -/
theorem output_distance (z : (Q.engine i).arena U) :
    dist (run (m.output ω e f).toEquiv z) (movingTarget a s Q P W u σ i B f) =
      dist z (movingTarget a s Q P W u σ i B ((m.moving ω).trans e)) :=
  output_distance_raw (A := (Q.engine i).arena) m ω e f z
    ((Q.engine i).arena.shift
      (B.movingPoint (W i) P (u i) (σ i) ((a.labels s sch.scale).region i)) (-ScaleCap.l))

/-- Direct application to the posted centre from the geometric calculation. -/
theorem posted_output_distance (x : Smooth Z.moving.α)
    (z : (Q.engine i).arena (CTag Z.moving.α (a.band (sch.scale i)))) :
    dist (run (m.output ω e f).toEquiv
      (run (m.placed ω x e).toEquiv (run e.toEquiv z)))
      (movingTarget a s Q P W u σ i B f) =
    dist z (movingTarget a s Q P W u σ i B
      (renameP ((a.labels s sch.scale).region i) x.moveZ⁻¹)) := by
  refine (output_distance a s Q P W u σ i B m ω e f _).trans ?_
  rw [m.placed_run ω x e z]
  exact reset_distance x a s Q P W u σ i B m ω e z

end JointPlan.Centres.MarkedFibre

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical Kronecker

local instance physicalResetSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero

namespace PriceChange

theorem FixedPorts.resetLast_cast {J L δ : Type} [Field L] {X Z Y : Reg δ} {i : δ} {n : ℕ}
    (ρ : Equiv.Perm (X i)) (u : Air J L (Z i × Y i))
    {a a' : FixedPorts.Padded (X.prod (Z.prod Y)) i n} (h : a = a')
    (e : (Block a.2.1 J L)ˣ = (Block a'.2.1 J L)ˣ) (b : Bool) :
    FixedPorts.resetLast X Z Y i n a ρ u b =
      cast e.symm (FixedPorts.resetLast X Z Y i n a' ρ u b) := by
  subst a'
  rfl

namespace Columns.Charts

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)
    {J L : Type} [Field L]
    (ρ : ∀ l, Equiv.Perm (c.X l)) (u : Air J L ((j.M ◇ c.Y.post) i))

/-- Keep all the internal preparations on this panel. -/
def panelReset (b : Bool) : (Block ((v.code hS).bank i).W.gen.portLayout J L)ˣ :=
  FixedPorts.resetLast c.X.toReg j.M.toReg c.Y.toReg i (P * c.w.m i)
    ⟨(ampR j.X q).toReg, ((v.code hS).bank i).W.gen.portLayout, v.leg hS i⟩ (ρ i) u b

variable {ε : ℝ}
local notation "raw₀" => FixedPorts.bank j.X.toReg P c.w.m t ε q i
local notation "rawLeg₀" => FixedPorts.leg j.X.toReg P c.w.m t ε q i

/-- The very same reset in the preassigned port order of issuedReset. -/
theorem fixed_reset (hε : c.F.W.eps i = ε) (b : Bool) :
    v.panelReset hS i ρ u b = cast (fixed_blocks hS i v hε J L).symm
      (FixedPorts.resetLast c.X.toReg j.M.toReg c.Y.toReg i (P * c.w.m i)
        ⟨FixedPorts.pad j.X.toReg q, (raw₀).W.gen.portLayout, rawLeg₀⟩ (ρ i) u b) :=
  FixedPorts.resetLast_cast (X := c.X.toReg) (Z := j.M.toReg) (Y := c.Y.toReg) (ρ i) u
    (FixedPorts.physical_padded (c := c) (pairDesign fit F q hc K hz)
      j.motion v.agree v.system v.warm v.D v.cf v.π t hS i hε)
    (fixed_blocks hS i v hε J L) b

local notation "perm₀" => MatrixIso.perm (X := c.X.post) (Y := c.X.post) ρ
local notation "mov₀" => glPerm (Puiseux J L) (ρ i)
local notation "copies" => (1 : Air J L (ampR j.X q i))
local notation "active" => glTens (glTens (mov₀, u), copies)

variable [Fintype J]

/-- Both actions at the actual port. This replaces only the second
conjunct of the old scalar reading. -/
theorem panelReset_eval (p₀ : Port J L .arch) (g : j.M ◇ c.Y.post ⇝ j.M ◇ c.Y.post)
    (hu : AbsoluteGate p₀.σ p₀.z u) (hg : g.mat i = p₀.evalM u.val) :
    ∀ b : Bool, LastAt (W := c.F.W) (X := j.register) (k := i) (n := P * c.w.m i)
      p₀ (v.leg hS i) (if b then idG else ((perm₀) ⨷ g) ⨷ idG)
      (v.panelReset hS i ρ u b) := by
  intro b
  rw [panelReset, FixedPorts.resetLast_tensor]
  cases b
  · have hx : AbsoluteGate p₀.σ p₀.z (mov₀) := AbsoluteGate.perm _
    have ha : AbsoluteGate p₀.σ p₀.z copies := AbsoluteGate.one
    have ht : ((((perm₀) ⨷ g) ⨷ idG) : j.register ⇝ j.register).mat i =
        (p₀.evalM (active).val).submatrix (Equiv.refl _) (Equiv.refl _) := by
      rw [MatrixIso.mat_par, MatrixIso.mat_par, MatrixIso.mat_idG, hg,
        glTens_val, Port.evalM_kron (p := p₀) (hx.kron hu).1 ha.1,
        glTens_val, Port.evalM_kron (p := p₀) hx.1 hu.1, glPerm_val,
        Port.evalM_pmat, Units.val_one, Port.evalM_one]
      rfl
    exact (LastAt.pad (W := c.F.W) (X := j.register) (k := i) p₀ (P * c.w.m i)
      (Equiv.refl _) ((hx.kron hu).kron ha) ht).relabel (v.leg hS i)
  · exact LastAt.one (W := c.F.W) (X := j.register) (k := i) p₀ (v.leg hS i)

end Columns.Charts
end PriceChange
namespace SeedEstimates.ArchSlice.Paired

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

variable [OriginalSpaceLaws] {k η T ε e H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {price : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ price} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {M : ℕ} (v : ArchSlice.Paired a ι I w η T ε e H M)

variable [Arena.Facts]
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (cal : WindowCalendar w k e) {r d : ℕ} {b : (fest I (melodies k η)).Cast}
    (hb : b.n = r + 3) (φ : Phases d) (D : (v.seed he inner).Disk b)

local notation "mark" => SamplingData.sample (v.sampling he inner) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) D

variable {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')

variable {f : FinitePanels.Factors (((v.sampling he inner).sample cal r b hb φ).chart D)}
    {z : UnitAddTorus (Fin d)} {R : Type} {q : ℕ} {j : PriceChange.Columns f z m m' R q}
    {t C ζ : ℝ} {u₀ : R → List ℝ}
    {fit : LeafTemplates.Fits (Sum.elim (pairSites k m m') u₀) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}

variable (A : j.Charts fit F hc K hz) {S : ℝ} (hS : 0 < S)
    (i : (((v.sampling he inner).sample cal r b hb φ).chart D).ι)
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    (q₀ : v.moving.Chart J) (ξ : Bool ↪ J) (ι₀ : L →+* qbar)

variable (u : Columns.Charts.Units.TerminalUnit j i J L)
local notation "bank₀" => chartUnits v he inner cal hb φ D hm hm' A hS i q₀ ξ ι₀ u

open JointPlan.Centres DigitWindows Groups
open Nonstandard ValuedLattice

variable {Z : MarkedWires.Systems} {K₀ : Region} {h₀ d₀ : ℕ} {Ω : Type}
    {R₀ : MarkedWires.Ingress Z K₀ h₀ d₀} (m₀ : MarkedFibre R₀ Ω) (ω : Ω)
    (eM fM : CTag Z.moving.α K₀ ≃+ v.moving.Y)

local notation "output₀" =>
  (fun l => v.moving.activeReset η b.n l (AddEquiv.toEquiv (m₀.output ω eM fM)))

set_option maxHeartbeats 400000 in
/-- Keep the chart evaluation on every motion. On the same retained
day the actual marked reset gives the two remaining readings for
`Panel.marked_windows`, with its mixed reference unchanged. -/
theorem output_read (p₀ : Port J L .arch)
    (G : j.M ◇ (chart₀).Y.post ⇝ j.M ◇ (chart₀).Y.post)
    (hread : (bank₀).ReadAt p₀ G)
    (hu : AbsoluteGate p₀.σ p₀.z u) (hG : G.mat i = p₀.evalM u.val) :
    let upd := { (bank₀) with last := A.panelReset hS i (output₀) u }
    let dft := (dftGate (fun l => (a.priceBoard cal r).board.P * (chart₀).w.m l) ⨷ idG :
      beltP (a.priceBoard cal r).board.P (chart₀).w.m ◇ j.X ⇝
        beltP (a.priceBoard cal r).board.P (chart₀).w.m ◇ j.X)
    let post := MatrixIso.perm (X := (chart₀).X.post) (Y := (chart₀).X.post) (output₀)
    (∀ l, AbsoluteGate p₀.σ p₀.z (upd.moving l) ∧
      (invG assocG ⨟ ((invG dft ⨟ j.motion l ⨟ dft) ⨷ idG) ⨟ assocG :
        beltP (a.priceBoard cal r).board.P (chart₀).w.m ◇ j.register ⇝ _).mat i =
        (p₀.evalM (upd.moving l).val).submatrix (A.leg hS i) (A.leg hS i)) ∧
    ∀ dir : Bool, LastAt (W := (chart₀).F.W) (X := j.register)
      (k := i) (n := (a.priceBoard cal r).board.P * (chart₀).w.m i) p₀ (A.leg hS i)
      (if dir then idG else (post ⨷ G) ⨷ idG) (upd.last dir) :=
  ⟨hread.1, A.panelReset_eval hS i (output₀) u p₀ G hu hG⟩

end SeedEstimates.ArchSlice.Paired
end SectionConjecture.LogBound
end
