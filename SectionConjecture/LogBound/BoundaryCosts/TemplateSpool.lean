import SectionConjecture.LogBound.BoundaryCosts.PriceSampling
import SectionConjecture.LogBound.SignalTerms.Tree
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayProof

/-!
# Sample the actual finite tree before the Fourier change

Proof-TemplateProducts §§2, 6 and Lemma 21.3. Use row blocks only
at the leaves. A geodesic interpolation need not preserve the
form of a particular finite presentation. The completed arrays
interpolate by the sampled squared distance identity.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.BoundaryCosts.Physical

noncomputable section

open Filter Topology MeasureTheory OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction SignalTerms

local instance : InterpolationSystem := recovery.sky

variable {ι γ : Type} {F : Pod ι} {p : Pitch F} {s : p.Stock} {X : Safe F.C.mood}
  {board : Board ι} {ρ : ι → Circle} {f : Circle → s.P X}

open Schanuel.Window

/-- The array of the placed columns, with exactly the rotation
specified by the arithmetic board. -/
theorem array_of_spool (t : s.Tray)
    {x : Batch.Index board.all → Hall F.C (X ◇ t.reg)}
    {y : Hall F.C (board.Belt F ◇ X ◇ t.reg)}
    (sp : StageSpool (board.Belt F) x y)
    (hx : ∀ j, s.place t (x j) =
      pick F.b.U board.all (fun i l => ρ i * sample l) f j) :
    ArrayOf (board.Belt F) (pick F.b.U board.all (fun i l => ρ i * sample l) f)
      (s.bends t y) :=
  Hull.of (show Strict (board.Belt F) _ _ from ⟨t, x, y, sp, (funext hx).symm, rfl⟩)

/-- Gate the same point on every column. The gate on the belt is
the row block diagonal of the actual single-column matrices. -/
theorem spool_of_gate {A : Safe F.C.mood}
    (x : Hall F.C X) (u : Batch.Index A.toReg → X ⇝ X)
    (v : A ◇ X ⇝ A ◇ X) (M : ∀ i, A i → Matrix (X i) (X i) ℂ)
    (h : ∀ j i, (u j).mat i = M i (j i))
    (h' : ∀ i, v.mat i = OAI.Analysis.MatrixNorm.rowBlockDiagonal (M i)) :
    StageSpool A (fun j => run (u j) x) (run v (hallO F.C A ⊠ x)) := by
  rw [StageSpool, Zone.toCell_run, Zone.toCell_pack, Zone.toCell_hallO,
    show (fun j => (run (u j) x).toCell) = _ from funext fun j => Zone.toCell_run ..]
  refine (spool_const A.toReg x.toCell).pushes M (fun j => ?_) ?_
  · exact (Cell.pushes_run (W := F.W) (u j).toDoor x.toCell).congr (h j)
  · exact (Cell.pushes_run (W := F.W) v.toDoor _).congr h'

/-- A gate with a finite presentation is a terminal instruction
in the array construction. -/
theorem built_of_spool (t : s.Tray) (hf : Continuous f)
    {x : Batch.Index board.all → Hall F.C (X ◇ t.reg)}
    {y : Hall F.C (board.Belt F ◇ X ◇ t.reg)}
    (sp : StageSpool (board.Belt F) x y)
    (hx : ∀ j, s.place t (x j) =
      pick F.b.U board.all (fun i l => ρ i * sample l) f j) :
    Built s X board ρ f (s.bends t y) :=
  .gate fun _ he => ⟨f, _, hf, array_of_spool t sp hx, fun _ => by simpa using he.le,
    by simpa using he.le⟩

variable {m : γ → Circle → s.P X}

/-- Each leaf uses the same tray. Interpolate on this tray and
on the sampled phase functions with exactly the same tree. -/
theorem built_tree (t : s.Tray) (E : SignalTerms.Tree γ)
    {y : γ → Hall F.C (board.Belt F ◇ X ◇ t.reg)}
    (h : ∀ l, Built s X board ρ (m l) (s.bends t (y l))) :
    Built s X board ρ (fun θ => E.value (fun l => m l θ)) (s.bends t (E.value y)) := by
  induction E with
  | leaf l => exact h l
  | mix u v a hu hv =>
    rw [SignalTerms.Tree.value, (iso_bends t).map_chord]
    exact .step a hu hv

end
end SectionConjecture.LogBound.BoundaryCosts.Physical
