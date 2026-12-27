import SectionConjecture.LogBound.PriceChange.RampBudget
import SectionConjecture.LogBound.ScalarGates.RelativeBlocks
import SectionConjecture.LogBound.ScalarSteps.TaylorSlot
import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.EndomorphismGroup

/-!
# Paid products of marked terminal actions

Proof-OrdinaryRun §§3 and 6 and Proof-LastGates §§2–3. Keep the
steps in chronological order, appending a fresh Taylor index on the
left. Both the matrices and the price are independent of the choice
of place at which we verify a reading.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance FullRows
open Equiv (Perm)
open scoped Kronecker

variable {J K X Y : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The stored unit and its price, before choosing an archimedean reading. -/
structure Piece (K : Type) [Field K] [NumberField K] (e : J → ℕ+) (X : Type)
    [Fintype X] [DecidableEq X] where
  cost : GrowthBudget K e
  unit : Air J K X

namespace Piece

variable {p : Port J K .arch} {u v : Piece K e X} {M N : Matrix X X ℂ}

/-- Include absolute convergence in both directions. -/
structure Reads (p : Port J K .arch) (u : Piece K e X) (M : Matrix X X ℂ) : Prop where
  paid : u.cost.Carries u.unit
  abs : AbsoluteGate p.σ p.z u.unit
  eval : p.evalM u.unit.val = M

/-- No cost at the start of the path. -/
def start : Piece K e X := ⟨0, 1⟩

/-- The empty run acts as the identity. -/
theorem begin_reads : Reads p (start (e := e) (X := X)) 1 :=
  ⟨GrowthBudget.carries_one _, AbsoluteGate.one, Port.evalM_one p⟩

/-- The newest step multiplies on the left. -/
def mul (v u : Piece K e X) : Piece K e X :=
  ⟨v.cost.merge u.cost, v.unit * u.unit⟩

/-- Compose readings at a common place in matrix order. -/
theorem Reads.mul (hv : Reads p v N) (hu : Reads p u M) :
    Reads p (v.mul u) (N * M) := by
  refine ⟨hv.paid.mul hu.paid, hv.abs.mul hu.abs, ?_⟩
  simp only [Piece.mul, Units.val_mul, Port.evalM_mul hv.abs.1 hu.abs.1, hv.eval, hu.eval]

/-- Leave a new register idle while running the existing path. -/
def prepend (Y : Type) [Fintype Y] [DecidableEq Y] (u : Piece K e X) : Piece K e (Y × X) :=
  ⟨u.cost, glTens (1, u.unit)⟩

/-- Tensoring with the identity preserves the price and the two convergence proofs. -/
theorem Reads.prepend (Y : Type) [Fintype Y] [DecidableEq Y] (hu : Reads p u M) :
    Reads p (u.prepend Y) ((1 : Matrix Y Y ℂ) ⊗ₖ M) := by
  have h₁ : AbsoluteGate p.σ p.z (1 : Air J K Y) := AbsoluteGate.one
  refine ⟨?_, h₁.kron hu.abs, ?_⟩
  · simpa only [Piece.prepend, GrowthBudget.zero_merge] using
      ((0 : GrowthBudget K e).carries_one (X := Y)).kron hu.paid
  · change p.evalM (glTens ((1 : Air J K Y), u.unit)).val = _
    rw [glTens_val, Port.evalM_kron (p := p) h₁.1 hu.abs.1, hu.eval,
      Units.val_one, Port.evalM_one]

/-- Put the final action on the register used by the bank. -/
def relabel (u : Piece K e X) (ρ : X ≃ Y) : Piece K e Y :=
  ⟨u.cost, glReindex ρ u.unit⟩

/-- Reindex both sides of the matrix identity by the same equivalence. -/
theorem Reads.relabel (hu : Reads p u M) (ρ : X ≃ Y) :
    Reads p (u.relabel ρ) (M.reindex ρ ρ) := by
  refine ⟨hu.paid.reindex ρ, hu.abs.reindex ρ, ?_⟩
  simp only [Piece.relabel, glReindex_val, Port.evalM_reindex, hu.eval]

end Piece

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}
    (pc : GL s.Wire (ZMod n) →* Perm X)

namespace Path

/-- Number of fresh labels required, excluding the original scalar register. -/
def modes {x : Vertex s n} : Ordered μ o x → ℕ
  | .start => 1
  | .add q _ _ D _ _ _ _ => D * modes q

/-- The run needs one copy of the scalar labels for each tuple of modes. -/
theorem card (q : Ordered μ o x) :
    Fintype.card (q.products pc).labels = modes q * Fintype.card X := by
  induction q with
  | start => exact (one_mul _).symm
  | add q _ _ D _ _ _ _ ih =>
    change Fintype.card (Fin D × (q.products pc).labels) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, modes, Nat.mul_assoc]

/-- Expose exactly the old mode labels, allowing reuse of a raw
single-step action on the original scalar register. -/
def splitModes {x : Vertex s n} (q : Ordered μ o x) :
    (q.products pc).labels ≃ Fin (modes q) × X :=
  match q with
  | .start => (Equiv.uniqueProd X (Fin 1)).symm
  | .add q _ _ D _ _ _ _ =>
    ((Equiv.refl (Fin D)).prodCongr (splitModes q)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl X)))

/-- The accumulated modes are fixed under the original label action. -/
theorem splitModes_act (q : Ordered μ o x) (g : GL s.Wire (ZMod n))
    (z : (q.products pc).labels) :
    splitModes pc q ((q.products pc).act g z) =
      ((splitModes pc q z).1, pc g (splitModes pc q z).2) := by
  induction q with
  | start => rfl
  | add q _ _ D _ _ _ _ ih =>
    change (finProdFinEquiv (z.1, (splitModes pc q ((q.products pc).act g z.2)).1),
      (splitModes pc q ((q.products pc).act g z.2)).2) =
      (finProdFinEquiv (z.1, (splitModes pc q z.2).1), pc g (splitModes pc q z.2).2)
    rw [ih]

/-- Place a raw action on the old labels, temporarily moving all
earlier modes in front of the active slot. -/
def liftStep (q : Ordered μ o x) {D : ℕ} (u : Piece K e (Fin D × X)) :
    Piece K e (Fin D × (q.products pc).labels) :=
  (u.prepend (Fin (modes q))).relabel (FrequencySlots.Blocks.step (splitModes pc q) D).symm

/-- The change of endpoint markings and the basic port both fix all previous modes. -/
theorem liftStep_reads (q : Ordered μ o x) {D : ℕ} {i : s.Q} {y z : s.Q → ℂˣ}
    (c : s.Code) (A : Route n i y z) (a : Endpoint n y) (b : Endpoint n z)
    {p : Port J K .arch} {u : Piece K e (Fin D × X)}
    (h : u.Reads p (A.port pc μ c D a b).val) :
    (liftStep pc q u).Reads p (A.port (q.products pc).act μ c D a b).val := by
  let ρ := FrequencySlots.Blocks.step (splitModes pc q) D
  have hb : FrequencySlots.Blocks ρ (A.port (q.products pc).act μ c D a b).val
      (A.port pc μ c D a b).val := by
    simp only [Route.port, Units.val_mul]
    exact ((extra_blocks (splitModes_act pc q) D _ _).mul
      (Route.basic_blocks μ c D A (splitModes_act pc q))).mul
      (extra_inv_blocks (splitModes_act pc q) D _ _)
  have ht := (h.prepend (Fin (modes q))).relabel ρ.symm
  have he : Matrix.reindex ρ.symm ρ.symm
      ((1 : Matrix (Fin (modes q)) (Fin (modes q)) ℂ) ⊗ₖ (A.port pc μ c D a b).val) =
      (A.port (q.products pc).act μ c D a b).val := by
    ext i j
    obtain ⟨⟨r, i⟩, rfl⟩ := ρ.symm.surjective i
    obtain ⟨⟨s, j⟩, rfl⟩ := ρ.symm.surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Equiv.symm_symm, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    exact (hb r s i j).symm
  rw [he] at ht
  exact ht

/-- A single stored action per step on the raw scalar labels. -/
def Parts (X K : Type) [Fintype X] [DecidableEq X] [Field K] [NumberField K] (e : J → ℕ+)
    {x : Vertex s n} : Ordered μ o x → Type
  | .start => Unit
  | .add q _ _ D _ _ _ _ => Parts X K e q × Piece K e (Fin D × X)

/-- Compile in the same order as `Run.push`. -/
def compile {x : Vertex s n} (q : Ordered μ o x) :
    Parts X K e q → Piece K e (q.products pc).labels :=
  match q with
  | .start => fun _ => Piece.start
  | .add q _ _ D _ _ _ _ => fun a => (liftStep pc q a.2).mul ((compile q a.1).prepend (Fin D))

/-- Prices of the steps, latest first. -/
def costs {x : Vertex s n} (q : Ordered μ o x) :
    Parts X K e q → List (GrowthBudget K e) :=
  match q with
  | .start => fun _ => []
  | .add q _ _ _ _ _ _ _ => fun a => a.2.cost :: costs q a.1

omit [Fintype J] in
/-- The total pole order is the sum over the unpadded units. -/
theorem poles (q : Ordered μ o x) (a : Parts X K e q) :
    (compile pc q a).cost.m = ((costs q a).map (·.m)).sum := by
  induction q with
  | start => rfl
  | add q _ _ _ _ _ _ _ ih =>
    simp only [compile, Piece.mul, liftStep, Piece.prepend, Piece.relabel, GrowthBudget.merge_m,
      costs, List.map_cons, List.sum_cons, ih]

omit [Fintype J] in
/-- The sole nonregular step retains its original pole bound.
Regular actions can occur on either side of it. -/
theorem one_ramp [DecidableEq J] (q : Ordered μ o x) (a : Parts X K e q)
    {l r : J} {D : ℕ} {t : GrowthBudget K e} {left right : List (GrowthBudget K e)}
    (hs : costs q a = left ++ t :: right)
    (ht : t.m = axes e l r (1 + 3 * D))
    (h : ∀ w ∈ left ++ right, w.m = 0) :
    (compile pc q a).cost.m = axes e l r (1 + 3 * D) := by
  have reg (L : List (GrowthBudget K e)) (hL : ∀ w ∈ L, w.m = 0) :
      (L.map (·.m)).sum = 0 := by
    refine List.sum_eq_zero fun m hm => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    exact hL w hw
  rw [poles, hs, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    reg left (fun w hw => h w (List.mem_append_left _ hw)),
    reg right (fun w hw => h w (List.mem_append_right _ hw)), ht, zero_add, add_zero]

/-- The full charge at any depths is additive along the list. -/
theorem pit (q : Ordered μ o x) (a : Parts X K e q) (S : J → ℝ) :
    (compile pc q a).cost.pit S = ((costs q a).map (·.pit S)).sum := by
  induction q with
  | start => simp [compile, Piece.start, costs, GrowthBudget.pit]
  | add q _ _ _ _ _ _ _ ih =>
    simp only [compile, Piece.mul, liftStep, Piece.prepend, Piece.relabel, GrowthBudget.pit_merge,
      costs, List.map_cons, List.sum_cons, ih]

/-- Verify just the single actions. No evaluation on the older modes is assumed. -/
def Steps (p : Port J K .arch) (arc : Bool) {x : Vertex s n} (q : Ordered μ o x) :
    Parts X K e q → Prop :=
  match q with
  | .start => fun _ => True
  | .add (x := x) (z := z) q _ c D A B _ _ => fun a =>
    Steps p arc q a.1 ∧
      a.2.Reads p (if arc then (B.port pc μ c D x.second z.second).val
        else (A.port pc μ c D x.first z.first).val)

/-- Both marked products are read by the same rule. -/
theorem compile_reads {p : Port J K .arch} {arc : Bool} (q : Ordered μ o x)
    (a : Parts X K e q) (h : Steps pc p arc q a) :
    (compile pc q a).Reads p (if arc then (q.products pc).arc.val
      else (q.products pc).common.val) := by
  induction q with
  | start => cases arc <;> exact Piece.begin_reads
  | @add x z q i c D A B hx hz ih =>
    rw [Steps] at h
    have ht := ih a.1 h.1
    cases arc
    · exact (liftStep_reads pc q c A x.first z.first h.2).mul (ht.prepend (Fin D))
    · exact (liftStep_reads pc q c B x.second z.second h.2).mul (ht.prepend (Fin D))

end Path

namespace Physical

open Schanuel Presentation Circuit ShiftedLattice CAT TorusPaths

variable {ι : Type} {W : Env ι} {M Q Y : ThermalReg W.thermalScale}

/-- Apply a reading of a marked additive port to the gate returned
by scalar transport. Only the forward matrix is needed. -/
theorem of_marked (i : ι) (g : Y ⇝ Y) {p : Port J K .arch}
    {u : Piece K e (Y i)} {A : GL (Y i) ℂ}
    (hg : evalGL i g = A) (h : u.Reads p A.val) :
    u.Reads p (g.mat i) := by
  rw [← hg] at h
  exact h

/-- Give the new step its own cold slot, then restore the order
in which the two registers were added to the scalar page. -/
def follow (g : Q ◇ Y ⇝ Q ◇ Y) (h : M ◇ Y ⇝ M ◇ Y) :
    (M ◇ Q) ◇ Y ⇝ (M ◇ Q) ◇ Y :=
  (assocG ⨟ (idG ⨷ g) ⨟ invG assocG) ⨟
    ScalarSteps.slotOrder ⨟ (idG ⨷ h) ⨟ invG ScalarSteps.slotOrder

/-- Compare through the intermediate turned point. Both changes
of register order are isometries, and each unused slot is cold. -/
theorem follow_dist [InterpolationSystem] (g : Q ◇ Y ⇝ Q ◇ Y) (h : M ◇ Y ⇝ M ◇ Y)
    {x y z : Stable (Cell W) Y} {a b : ℝ}
    (hg : dist (run g (basePt Q ⊠ x)) (basePt Q ⊠ y) ≤ a)
    (hh : dist (run h (basePt M ⊠ y)) (basePt M ⊠ z) ≤ b) :
    dist (run (follow g h) (basePt (M ◇ Q) ⊠ x)) (basePt (M ◇ Q) ⊠ z) ≤ a + b := by
  let s := ScalarSteps.slotOrder (W := W) (A := M) (Y := Q) (Q := Y)
  let t := s ⨟ (idG ⨷ h) ⨟ invG s
  rw [follow, run_seq]
  refine (dist_triangle _ (run t (basePt (M ◇ Q) ⊠ y)) _).trans (add_le_add ?_ ?_)
  · change dist (run t _) (run t _) ≤ _
    rw [dist_run, ← dist_run assocG, run_seq, run_seq, run_inv', Anchor.base_pair,
      run_assoc, run_assoc, run_par, run_id, dist_pack_left]
    exact hg
  · rw [← dist_run s, show t = s ⨟ (idG ⨷ h) ⨟ invG s from rfl, run_seq, run_seq, run_inv']
    have hs (v : Stable (Cell W) Y) :
        run s (basePt (M ◇ Q) ⊠ v) = basePt Q ⊠ basePt M ⊠ v := by
      unfold s ScalarSteps.slotOrder
      rw [Anchor.base_pair, run_seq, run_par, run_swap, run_id, run_assoc]
    rw [hs, hs, run_par, run_id, dist_pack_left]
    exact hh

private theorem change_order {T V : ThermalReg W.thermalScale} (i : ι)
    (ρ : ∀ i, T i ≃ V i) (g : V ⇝ V) :
    (MatrixIso.perm (X := T) ρ ⨟ g ⨟ invG (MatrixIso.perm (X := T) ρ)).mat i =
      Matrix.reindex (ρ i).symm (ρ i).symm (g.mat i) := by
  rw [Equiv.reindex_pmat]
  rfl

/-- The numbering of a step that skips every preceding mode. -/
def order (M Q Y : Type) : (M × Q) × Y ≃ Q × M × Y :=
  ((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

private theorem slot_perm :
    ScalarSteps.slotOrder (W := W) (A := M) (Y := Q) (Q := Y) =
      MatrixIso.perm fun i => order (M i) (Q i) (Y i) := by
  rw [ScalarSteps.slotOrder, MatrixIso.perm_swapG, MatrixIso.perm_idG, MatrixIso.perm_par,
    MatrixIso.perm_assocG, MatrixIso.perm_seq]
  rfl

/-- The jointly numbered arithmetic operand. -/
def joined {M Q Y : Type} [Fintype M] [DecidableEq M] [Fintype Q] [DecidableEq Q]
    [Fintype Y] [DecidableEq Y] (u : Piece K e (Q × Y)) (v : Piece K e (M × Y)) :
    Piece K e ((M × Q) × Y) :=
  ((v.prepend Q).relabel (order M Q Y).symm).mul
    ((u.prepend M).relabel (Equiv.prodAssoc M Q Y).symm)

/-- The last step acts across the older modes, while the earlier
product acts across the last mode. Restore the page order for both. -/
theorem follow_mat (i : ι) (g : Q ◇ Y ⇝ Q ◇ Y) (h : M ◇ Y ⇝ M ◇ Y) :
    (follow g h).mat i =
      Matrix.reindex (order (M i) (Q i) (Y i)).symm (order (M i) (Q i) (Y i)).symm
          ((1 : Matrix (Q i) (Q i) ℂ) ⊗ₖ h.mat i) *
        Matrix.reindex (Equiv.prodAssoc (M i) (Q i) (Y i)).symm
          (Equiv.prodAssoc (M i) (Q i) (Y i)).symm ((1 : Matrix (M i) (M i) ℂ) ⊗ₖ g.mat i) := by
  rw [follow, MatrixIso.mat_seq, slot_perm, MatrixIso.perm_assocG, change_order,
    change_order, MatrixIso.mat_par, MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_idG]

/-- The same matrix, absolute convergence and merged price as
required by the physical panel. No price for either idle register. -/
theorem follow_reads (i : ι) (g : Q ◇ Y ⇝ Q ◇ Y) (h : M ◇ Y ⇝ M ◇ Y)
    {p : Port J K .arch} {u : Piece K e (Q i × Y i)} {v : Piece K e (M i × Y i)}
    (hg : u.Reads p (g.mat i)) (hh : v.Reads p (h.mat i)) :
    (joined u v).Reads p ((follow g h).mat i) := by
  rw [follow_mat]
  exact ((hh.prepend (Q i)).relabel (order (M i) (Q i) (Y i)).symm).mul
    ((hg.prepend (M i)).relabel (Equiv.prodAssoc (M i) (Q i) (Y i)).symm)

end Physical

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
