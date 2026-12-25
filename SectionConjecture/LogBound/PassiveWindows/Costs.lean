import SectionConjecture.LogBound.PassiveWindows.Batch
import SectionConjecture.LogBound.GatedTrees.Arch

/-!
# The full-array costs of the passive windows

Lemma 22.1 (`lem:compile5`) and §23 (`sec:choose5`, accounting for the errors). On each
marking the compiled program is the gated archimedean code of one pair of geodesic trees.
Its output is within `R ζ` of the value of the tree at the gated leaves
(`GatedTrees.arch_error`). If those values differ from the full operands `Terms.moving` and
`Terms.target` by at most `ε R` in root mean square over the markings, the two hypotheses of
`PassiveWindows.second` hold with `β = ζ + ε`.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

open Schanuel.Pairing WindowErrors FinitePanels
open scoped Classical

variable {α : Type} {P d n : ℕ} {r : Regime} {k : ℝ}

attribute [local instance] Arch.nonzero

/-- The triangle inequality for sums of squares over the markings, in the form of §23
(`sec:choose5`): errors charged in root mean square add. -/
theorem sum_sq_le_add {m : ℕ} {x y z : Fin m → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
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

namespace Terms

variable {c : ProductDisks.Chart r k P d} [NeZero P] {p : Factors c} {u v : Term α}

/-- The leaves of the compiled terms: the gated copies of the common product. -/
def leaves (a : Terms u v p) : α → a.program.full := fun b => (a.A.V b).enter a.A.g

/-- The compiled output reads the term at the leaves. -/
theorem output_eq (a : Terms u v p) (z : Term α) : a.program.output z = z.read a.leaves :=
  rfl

open ArchDecay in
/-- Lemma 22.1 (`lem:compile5`) on one marking: if the compiled program of `a` is the gated
archimedean code of the pair `B`, its output is within `R ζ` of the value of the tree at the
leaves (`GatedTrees.arch_error`). -/
theorem dist_output_value {C K ζ R : ℝ} {hC : 0 < C} (B : GatedTrees.Pair α hC K ζ)
    (hR : 0 < R) (a : Terms (B.term R false) (B.term R true) p)
    {G : ScanReading.Product c.F.W a.X} (h : Rate G (R * C))
    (V : α → (beltP P c.w.m ◇ a.X) ⇝ (beltP P c.w.m ◇ a.X)) (ho : V B.o = idG)
    (hv : ∀ i, Within (V i) (R * K)) (hA : a.A = GatedTrees.archCode (G := G) B hR V ho)
    (j : Bool) :
    dist (a.program.output (B.term R j)) ((B.tree j).value a.leaves) ≤ R * ζ := by
  have e : a.leaves = fun i => ((GatedTrees.archCode (G := G) B hR V ho).V i).enter
      (GatedTrees.archCode (G := G) B hR V ho).g := by
    unfold leaves
    rw [hA]
  rw [output_eq, e]
  exact GatedTrees.arch_error B hR h V ho hv j

end Terms

variable {q : ProductDisks.Grouped r k d} [NeZero q.P] {p : ∀ j, Factors (q.v j)}

open ArchDecay in
/-- Lemma 22.1 (`lem:compile5`) and §23 (`sec:choose5`, trchoice.tex 425–438): the two
hypotheses of `PassiveWindows.second`. On each marking `j` the compiled program is the gated
archimedean code of the same pair `B` with accuracy `ζ`. The values of its trees at the leaves
differ from the full operands by at most `ε R` in root mean square over the markings. -/
theorem full_costs {C K ζ R ε β : ℝ} {hC : 0 < C} (B : GatedTrees.Pair α hC K ζ) (hR : 0 < R)
    (a : ∀ j, Terms (B.term R false) (B.term R true) (p j))
    (G : ∀ j, ScanReading.Product (q.v j).F.W (a j).X)
    (hG : ∀ j, Rate (G j) (R * C))
    (V : ∀ j, α → (beltP q.P (q.v j).w.m ◇ (a j).X) ⇝ (beltP q.P (q.v j).w.m ◇ (a j).X))
    (ho : ∀ j, V j B.o = idG) (hv : ∀ j i, Within (V j i) (R * K))
    (hA : ∀ j, (a j).A = GatedTrees.archCode (G := G j) B hR (V j) (ho j))
    (hε : 0 ≤ ε) (hβ : ζ + ε ≤ β)
    (hx : ∑ j, dist ((B.tree false).value (a j).leaves) (a j).moving ^ 2 ≤ q.m * (ε * R) ^ 2)
    (hy : ∑ j, dist ((B.tree true).value (a j).leaves) (a j).target ^ 2 ≤ q.m * (ε * R) ^ 2) :
    (∑ j, dist ((a j).program.output (B.term R false)) (a j).moving ^ 2 ≤
        q.m * (β * R) ^ 2) ∧
      ∑ j, dist ((a j).program.output (B.term R true)) (a j).target ^ 2 ≤
        q.m * (β * R) ^ 2 := by
  have hd (j) (b : Bool) := (a j).dist_output_value B hR (hG j) (V j) (ho j) (hv j) (hA j) b
  have hζ : 0 ≤ ζ * R := by
    have h0 := (dist_nonneg).trans (hd ⟨0, q.pos⟩ false)
    rw [mul_comm] at h0
    exact h0
  have hs (b : Bool) : ∑ j, dist ((a j).program.output (B.term R b))
      ((B.tree b).value (a j).leaves) ^ 2 ≤ q.m * (ζ * R) ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg
      ((hd j b).trans_eq (mul_comm _ _)) 2).trans ?_
    simp
  have hβR : (ζ * R + ε * R) ^ 2 ≤ (β * R) ^ 2 := by
    refine pow_le_pow_left₀ (add_nonneg hζ (mul_nonneg hε hR.le)) ?_ 2
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hβ hR.le
  have hm : (0 : ℝ) ≤ q.m := Nat.cast_nonneg _
  constructor
  · refine (sum_sq_le_add hζ (mul_nonneg hε hR.le) (fun _ => dist_nonneg)
      (fun j => dist_triangle _ _ _) (hs false) hx).trans ?_
    exact mul_le_mul_of_nonneg_left hβR hm
  · refine (sum_sq_le_add hζ (mul_nonneg hε hR.le) (fun _ => dist_nonneg)
      (fun j => dist_triangle _ _ _) (hs true) hy).trans ?_
    exact mul_le_mul_of_nonneg_left hβR hm

variable (e : Fin n ≃ Fin q.n) (hn : 0 < n)

open ArchDecay in
/-- The conjunct `(compiled _).Close endpoints β` of `RecoveredTables.Measures`
(trchoice.tex 425–438): `full_costs` fed into `PassiveWindows.second`. -/
theorem close_endpoints {C K ζ R ε β : ℝ} {hC : 0 < C} (B : GatedTrees.Pair α hC K ζ)
    (hR : 0 < R) (a : ∀ j, Terms (B.term R false) (B.term R true) (p j))
    (G : ∀ j, ScanReading.Product (q.v j).F.W (a j).X)
    (hG : ∀ j, Rate (G j) (R * C))
    (V : ∀ j, α → (beltP q.P (q.v j).w.m ◇ (a j).X) ⇝ (beltP q.P (q.v j).w.m ◇ (a j).X))
    (ho : ∀ j, V j B.o = idG) (hv : ∀ j i, Within (V j i) (R * K))
    (hA : ∀ j, (a j).A = GatedTrees.archCode (G := G j) B hR (V j) (ho j))
    (hε : 0 ≤ ε) (hβ : ζ + ε ≤ β)
    (hx : ∑ j, dist ((B.tree false).value (a j).leaves) (a j).moving ^ 2 ≤ q.m * (ε * R) ^ 2)
    (hy : ∑ j, dist ((B.tree true).value (a j).leaves) (a j).target ^ 2 ≤ q.m * (ε * R) ^ 2) :
    (OperandTests.compiled _).Close (endpoints a e hn hR) β :=
  have h := full_costs B hR a G hG V ho hv hA hε hβ hx hy
  second a e hn hR h.1 h.2

end
end SectionConjecture.LogBound.PassiveWindows
