import SectionConjecture.LogBound.JointPlan.Centres.MarkedTargets
import SectionConjecture.LogBound.JointPlan.Centres.PrimalFrame
import SectionConjecture.LogBound.JointPlan.Centres.DiskIdentify
import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Relabeling
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Main

/-!
# The issued moving chart at the centre of the disk

Trcal 114–189 and trmark 343–404. Read the regular sample in its
integral frame on the whole band. Keep the same change of labels
through the temperature shift and the placement in the prepared
alphabet. The required identification is on one finite level of
the raw module, before restriction to any quotient.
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

open Transport Transport.Scale Matrix

-- The character calculation in OrientationData.rep_chime, with the
-- relabelling retained for the moving product.

private theorem mirrors_rename {I : Type} [DecidableEq I] [Fintype I] (K : Region)
    (g : GL I ℤ_[2]) :
    (PairedData.stereo I K).tr (PairedData.stereo I K) (copP K g.val) =
      (renameP K g).symm.toAddMonoidHom := by
  rw [PairedData.tr_copP, copP_eq]
  apply AddMonoidHom.ext
  intro x
  change cop (reduceP K g).valᵀ x = ((ccontra (Word K)) (reduceP K g))⁻¹ x
  rw [← map_inv, ccontra_cop, inv_inv]

/-- Relabel the chosen moving point by the regular sample's actual
dyadic chart. The same relabelling witnesses the transpose condition
and acts on the shifted whole-band point at the internal index. -/
theorem movingTarget_sail (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z) (x : ℕ → Smooth Z.moving.α) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Fintype (columns Z.moving).E]
      [DecidableEq (columns Z.moving).E] (i : ★ ℕ),
      let Pt : ∀ j, (Q.engine j).arena (bandWireAt (sch := sch) a s Z.moving j).X :=
        fun j => movingTarget a s Q P W u σ j (B j)
          (renameP ((a.labels s sch.scale).region j) (x j).moveZ⁻¹)
      ∃ r : Relabel (((a.labels s sch.scale).band i).line (columns Z.moving).E)
          (((a.labels s sch.scale).band i).line (columns Z.moving).E),
        r.Mirrors (((a.labels s sch.scale).band i).pMap
          (sailZ (i := (columns Z.moving).E) ☆(x i))⁻¹.val) ∧
        (☆(Pt i) : (((a.labels s sch.scale).band i).line (columns Z.moving).E).Register
          (Q.arenaAt i)) =
          (r.play ((ProbeState.probeAt (I := (columns Z.moving).E) (Q.sheetAt W i) P
            (Active.value u i) (Active.Stage.sample σ i) ✧((B i).F) ✧((B i).G)
            ✧((B i).w)).band ((a.labels s sch.scale).band i))).shift (diskCap.lo - rig.lo) := by
  eventually M =>
  intro _ _ _ _ i Pt
  unfold sailZ
  rw [‡(asGL_inv ℤ_[2]), ‡(asGL_val ℤ_[2]), Band.pMap_asMat]
  unfold Relabel.Mirrors Band.mapP Relabel.play Pt movingTarget LongBlocks.movingPoint
    ProbeState.probeAt Labels.band GridInputs.Input.sheetAt Active.value Active.Stage.sample
    diskCap rig
  transfer +merge
  refine ⟨_, mirrors_rename .., ?_⟩
  rw [show diskTherm.l = 0 from rfl, zero_sub]
  exact (Q.engine i).arena.run_shift _ _ _

end
end SectionConjecture.LogBound.JointPlan.ProbeProducts

noncomputable section
namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.AlgebraicGeometry.ZilberPink Grid
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard ValuedLattice MarkedWires Active Realization MeasuredFlags
open scoped Alphabet Schanuel.Circuit

variable {Z : Systems} {K : Region} {h d : ℕ}

namespace MarkedFibre

attribute [local instance] group
variable {R : Ingress Z K h d} {Ω : Type} (m : MarkedFibre R Ω) (ω : Ω)
open ProbeProducts Transport Matrix

/-- The actual tuple gives the doubled change required by the
moving disk as soon as its finite comparison is the level of the
regular sample. -/
theorem moving_of_level (x : Smooth Z.moving.α)
    (h : (primalFrame K m.base.moving)⁻¹ * primalFrame K (m.mark ω).moving =
      reduceP K x.moveZ) :
    m.moving ω = renameP K x.moveZ⁻¹ := by
  apply AddEquiv.ext
  intro l
  funext p
  exact columns_copy K m.base.moving (m.mark ω).moving x h l p.2 p.1

end MarkedFibre

open MarkedWires Grid Active Realization
namespace MarkedFibre
open ProbeProducts Transport Matrix ScalarCopy
variable {V : Flags.Survey} {sch : V.Schedule}
  (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
  (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
  (B : LongBlocks Z) {Ω : Type} {D : Ingress Z (a.band (sch.scale i)) h d}
  (m : MarkedFibre D Ω) (ω : Ω)

attribute [local instance] group Arena.Facts.holds StateSpace.CoreLaw.holds

private theorem dist_run_change {A : Arena} {E U : Type}
    (r : E ≃ E) (e : E ≃ U) (z w : A E) :
    dist (Schanuel.Circuit.run e z) (Schanuel.Circuit.run (r ⨟ e) w) =
      dist z (Schanuel.Circuit.run r w) := by
  rw [Schanuel.Circuit.run_seq, Schanuel.Circuit.dist_run]

/-- Read the very same centre estimate in the prepared alphabet. The
mark acts on the whole moving wire, before placing the page in U. -/
theorem moving_distance {U : Type} [AddCommGroup U]
    (x : Smooth Z.moving.α)
    (h : (primalFrame _ m.base.moving)⁻¹ * primalFrame _ (m.mark ω).moving =
      reduceP (a.band (sch.scale i)) x.moveZ)
    (e : CTag Z.moving.α (a.band (sch.scale i)) ≃+ U)
    (z : (Q.engine i).arena (bandWireAt (sch := sch) a s Z.moving i).X) :
    dist (Schanuel.Circuit.run e.toEquiv z)
      (movingTarget a s Q P W u σ i B ((m.moving ω).trans e)) =
    dist z (movingTarget a s Q P W u σ i B
      (renameP ((a.labels s sch.scale).region i) x.moveZ⁻¹)) := by
  rw [m.moving_of_level ω x h]
  let r := renameP ((a.labels s sch.scale).region i) x.moveZ⁻¹
  let w := (Q.engine i).arena.shift
    (B.movingPoint (W i) P (u i) (σ i) ((a.labels s sch.scale).region i)) (-ScaleCap.l)
  exact dist_run_change (A := (Q.engine i).arena) r.toEquiv e.toEquiv z w

end MarkedFibre
end SectionConjecture.LogBound.JointPlan.Centres
end
