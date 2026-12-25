import SectionConjecture.LogBound.MarkedWindows.Inputs
import SectionConjecture.LogBound.GatedTrees.Local

/-!
# The receiver programs are paid for

Lemma 22.1 (`lem:compile5`, trmean.tex 21–50) and §23 (`sec:choose5`, trchoice.tex 425–438),
at the receiver. This is the receiver analogue of `PassiveWindows.full_costs`. On each marked
row the code of the receiver program is the compiled pair of geodesic trees
(`GatedTrees.localCode`). The output of the receiver reads the terms at the gated leaves of the
code, and so it is within `R ζ` of the value of the tree at those leaves
(`GatedTrees.local_error`). If those values differ from the true inputs `Program.left` and
`Program.right` of the target by at most `η R` in root mean square over the rows, the programs are
paid for (`MarkedWindows.Paid`) with `σ = ζ + η`, or any larger `σ`.

The letter gates `V` are arbitrary gates with the `Within` bound, so the frozen gates of the
matched rows (`FullRows.frozenGate`) can be used.
-/

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing

variable [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

local notation "W" => β.envₚ s p

open FlagReceivers Volume WindowErrors
attribute [local instance] Row.ne Operands.lattice Operands.book Operands.metric Operands.priced

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

omit [OperatorBounds] in
private theorem catAt (V : ValuedEnvironment ι) (Y : Reg ι) :
    CAT.Space (ValuedOriginComponent V Y) := inferInstance

local instance (a : Row b K C i h d P (β.envₚ s p) X) :
    CAT.Space (ValuedOriginComponent (β.envₚ s p) ((belt P a.m).prod (active a.run))) :=
  catAt _ _

omit [HasFullValueGroup] [OperatorBounds] in
/-- The triangle inequality for sums of squares over the rows, in the form of §23
(`sec:choose5`): errors charged in root mean square add. The same as
`PassiveWindows.sum_sq_le_add`, over the rows. -/
private theorem sum_sq_le_add {m : ℕ} {x y z : Fin m → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ j, 0 ≤ x j) (hxyz : ∀ j, x j ≤ y j + z j)
    (hy : ∑ j, y j ^ 2 ≤ m * a ^ 2) (hz : ∑ j, z j ^ 2 ≤ m * b ^ 2) :
    ∑ j, x j ^ 2 ≤ m * (a + b) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmean (w : Fin m → ℝ) : meanSq w = (m : ℝ)⁻¹ * ∑ j, w j ^ 2 := by
    rw [meanSq, Finset.mul_sum]
  have hrms {w : Fin m → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ j, w j ^ 2 ≤ m * c ^ 2) :
      Flags.rms w ≤ c := by
    rw [Flags.rms, hmean]
    exact (Real.sqrt_le_sqrt ((inv_mul_le_iff₀ hm').mpr h)).trans_eq (Real.sqrt_sq hc)
  have hle : Flags.rms x ≤ Flags.rms (y + z) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (hx j) (hxyz j) 2
  have h := (hle.trans (rms_add y z)).trans (add_le_add (hrms ha hy) (hrms hb hz))
  have hx2 : ∑ j, x j ^ 2 = m * Flags.rms x ^ 2 := by
    rw [rms_sq, hmean, ← mul_assoc, mul_inv_cancel₀ hm'.ne', one_mul]
  rw [hx2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2) hm'.le

namespace Row.Program

variable {α : Type} {u v : Term α} {a : Row b K C i h d P (β.envₚ s p) X}

/-- The leaves of the code of a receiver program: the gated copies of its common product. -/
def leaves (A : a.Program u v) : α → a.full := fun c => (A.code.V c).act A.code.g

/-- The output of the receiver reads the term at the leaves. -/
theorem output_eq (A : a.Program u v) (j : Test) (z : Term α) :
    (A.receiver j).output z = z.read A.leaves :=
  rfl

/-- Lemma 22.1 (`lem:compile5`) on one marked row: if the code of the receiver program is the
compiled pair `B` (`GatedTrees.localCode`), the value of the tree at the leaves is within `R ζ`
of the output of the receiver (`GatedTrees.local_error`). -/
theorem dist_output_value {c κ ζ R : ℝ} {hc : 0 < c} (B : GatedTrees.Pair α hc κ ζ) (hR : 0 < R)
    (A : a.Program (B.term R false) (B.term R true))
    {G : ValuedReading.Product W (active a.run)} (hG : WireDecay.Rate G (R * c))
    (V : α → Gate W ((belt P a.m).prod (active a.run))) (ho : V B.o = Gate.identity _ _)
    (hv : ∀ l, WireDecay.Within (V l) (R * κ))
    (hA : A.code = GatedTrees.localCode B hR hG V ho) (j : Test) (e : Bool) :
    dist ((B.tree e).value A.leaves) ((A.receiver j).output (B.term R e)) ≤ R * ζ := by
  have hl : A.leaves = fun l => ((GatedTrees.localCode B hR hG V ho).V l).act
      (GatedTrees.localCode B hR hG V ho).g := by
    unfold leaves
    rw [hA]
  rw [output_eq, hl, dist_comm]
  exact GatedTrees.local_error B hR hG V ho hv e

end Row.Program

variable {r : ℕ} {α : Type}

/-- Lemma 22.1 (`lem:compile5`) and §23 (`sec:choose5`, trchoice.tex 425–438), at the receiver:
**the receiver programs are paid for.** On each marked row `t` the code of the receiver program
is the compiled pair `B` with accuracy `ζ` and letter gates `V t` with the `Within` bound. If the
values of the trees at the leaves differ from the true first input `Program.left` and from the
true second input `Program.right` of the target by at most `η R` in root mean square over the
rows, then `Paid` holds with any `σ ≥ ζ + η`. -/
theorem paid_of_trees {c κ ζ R η σ : ℝ} {hc : 0 < c} (B : GatedTrees.Pair α hc κ ζ)
    (hR : 0 < R) (a : Fin r → Row b K C i h d P (β.envₚ s p) X) (j : Test)
    (δ : EndpointFlags.Profile (β.envₚ s p))
    (A : ∀ t, (a t).Program (B.term R false) (B.term R true))
    (G : ∀ t, ValuedReading.Product W (active (a t).run))
    (hG : ∀ t, WireDecay.Rate (G t) (R * c))
    (V : ∀ t, α → Gate W ((belt P (a t).m).prod (active (a t).run)))
    (ho : ∀ t, V t B.o = Gate.identity _ _) (hv : ∀ t l, WireDecay.Within (V t l) (R * κ))
    (hA : ∀ t, (A t).code = GatedTrees.localCode B hR (hG t) (V t) (ho t))
    (hη : 0 ≤ η) (hσ : ζ + η ≤ σ)
    (hx : ∑ t, dist ((B.tree false).value (A t).leaves) (A t).left ^ 2 ≤ r * (η * R) ^ 2)
    (hy : ∑ t, dist ((B.tree true).value (A t).leaves) ((A t).right ((a t).target j δ)) ^ 2 ≤
      r * (η * R) ^ 2) :
    Paid a j A δ R σ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨by simp, by simp⟩
  have hd (t) (e : Bool) :=
    (A t).dist_output_value B hR (hG t) (V t) (ho t) (hv t) (hA t) j e
  have hζ : 0 ≤ ζ * R := by
    have h0 := (dist_nonneg).trans (hd ⟨0, hr⟩ false)
    rw [mul_comm] at h0
    exact h0
  have hs (e : Bool) : ∑ t, dist ((B.tree e).value (A t).leaves)
      (((A t).receiver j).output (B.term R e)) ^ 2 ≤ r * (ζ * R) ^ 2 := by
    refine (Finset.sum_le_sum fun t _ => pow_le_pow_left₀ dist_nonneg
      ((hd t e).trans_eq (mul_comm _ _)) 2).trans ?_
    simp
  have hσR : (η * R + ζ * R) ^ 2 ≤ (σ * R) ^ 2 := by
    refine pow_le_pow_left₀ (add_nonneg (mul_nonneg hη hR.le) hζ) ?_ 2
    rw [← add_mul, add_comm]
    exact mul_le_mul_of_nonneg_right hσ hR.le
  have hm : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  constructor
  · refine (sum_sq_le_add (mul_nonneg hη hR.le) hζ (fun _ => dist_nonneg)
      (fun t => (dist_triangle _ ((B.tree false).value (A t).leaves) _).trans_eq
        (by rw [dist_comm (A t).left])) hx (hs false)).trans ?_
    exact mul_le_mul_of_nonneg_left hσR hm
  · refine (sum_sq_le_add (mul_nonneg hη hR.le) hζ (fun _ => dist_nonneg)
      (fun t => (dist_triangle _ ((B.tree true).value (A t).leaves) _).trans_eq
        (by rw [dist_comm ((A t).right _)])) hy (hs true)).trans ?_
    exact mul_le_mul_of_nonneg_left hσR hm

end
end SectionConjecture.LogBound.MarkedWindows
