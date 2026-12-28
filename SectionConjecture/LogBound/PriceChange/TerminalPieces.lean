import SectionConjecture.LogBound.PriceChange.TerminalIssue
import SectionConjecture.LogBound.PriceChange.TerminalSteps

/-!
# The issued terminal action from a list of priced steps

Trchoice 65–107 and 407–425, trmean 81–88. Fix the list of arithmetic
actions before choosing a sample. The physical product uses only
the calendar, the scalar labels and this list. A marked path reads
the same product in the nested order of the issued Taylor modes.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.PriceChange.TerminalBudget.Schedule

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Equiv (Perm)

attribute [local instance] Run.fin Run.dec

section

variable {k : ℝ} {L : ℕ} (orders : SharedOrders k L) (r i : ℕ)
variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}
  {E : Type} {m : ℕ} {q : Ordered μ o x}

local notation "width₀" => Calendar.width orders r i

/-- Flatten the mode coordinates of the issued register (trchoice 348–425). -/
def issuedModeEquiv {x : Vertex s n} {q : Ordered μ o x} {m : ℕ}
    (l : Schedule E width₀ q m) : (issuedModes orders r m) i ≃ Fin (Path.modes q) :=
  match l with
  | .first _ => (Equiv.prodUnique (Fin width₀) (Fin 1)).symm.trans finProdFinEquiv
  | .next t _ => ((Equiv.refl (Fin width₀)).prodCongr (issuedModeEquiv t)).trans finProdFinEquiv

variable {X : Type} [Fintype X] [DecidableEq X] (p : GL s.Wire (ZMod n) →* Perm X)

/-- The issued order and the flattened order use the same scalar labels (trchoice 348–425). -/
theorem splitModes_eq_issuedLabels (l : Schedule E width₀ q m) :
    Path.splitModes p q = (issuedLabels orders r i p l).trans
      ((issuedModeEquiv orders r i l).prodCongr (Equiv.refl X)) := by
  induction l with
  | first => rfl
  | @next x z q m j d A B hx hz t u ih =>
    rw [Path.splitModes, ih]
    rfl

variable {J K : Type} [Field K] [NumberField K] {e : J → ℕ+}

/-- A new piece skips the same old modes in the flattened and the issued order
(trchoice 348–425 and trmean 81–88). -/
theorem liftStep_relabel_extendOrder {Q : Type} [Fintype Q] [DecidableEq Q] {D : ℕ}
    (ρ : (q.products p).labels ≃ Q × X) (f : Q ≃ Fin (Path.modes q))
    (hf : Path.splitModes p q = ρ.trans (f.prodCongr (Equiv.refl X)))
    (v : Piece K e (Fin D × X)) :
    (Path.liftStep p q v).relabel (extendOrder D ρ) =
      (v.prepend Q).relabel (Physical.order (Fin D) Q X).symm := by
  have hOrder : ((FrequencySlots.Blocks.step (Path.splitModes p q) D).symm).trans
      (extendOrder D ρ) = ((f.symm).prodCongr (Equiv.refl (Fin D × X))).trans
        (Physical.order (Fin D) Q X).symm := by
    rw [hf]
    apply Equiv.ext
    rintro ⟨a, d, x⟩
    simp [FrequencySlots.Blocks.step, extendOrder, Physical.order]
  unfold Path.liftStep Piece.relabel Piece.prepend
  rw [← glReindex_trans, hOrder, glReindex_trans, glReindex_prodCongr, map_one, glReindex_refl]

end

variable {J K X : Type} [Field K] [NumberField K] {e : J → ℕ+}
    [Fintype X] [DecidableEq X] {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ}
    {o x : Vertex s n} {q : Ordered μ o x} {E : Type} {D m : ℕ}

/-- Store the latest action at the head, matching `Schedule.tags`. -/
def partsOfPieces {x : Vertex s n} {q : Ordered μ o x} {m : ℕ} (l : Schedule E D q m) :
    (Fin (m + 1) → Piece K e (Fin D × X)) → Path.Parts X K e q :=
  match l with
  | .first _ => fun u => ((), u 0)
  | .next t _ => fun u => (partsOfPieces t (Fin.tail u), u 0)

omit [NeZero n] in
/-- The issued list retains the position of each step, including the ramp. -/
theorem costs_partsOfPieces (l : Schedule E D q m) (u : Fin (m + 1) → Piece K e (Fin D × X)) :
    Path.costs q (l.partsOfPieces u) = List.ofFn (fun j => (u j).cost) := by
  induction l with
  | first =>
    rw [List.ofFn_succ, List.ofFn_zero]
    rfl
  | next t _ ih =>
    rw [List.ofFn_succ]
    exact congrArg (List.cons (u 0).cost) (ih (Fin.tail u))

variable [Fintype J]

omit [NeZero n] in
/-- Each action is charged on the original labels, before the register permutations. -/
theorem paid_partsOfPieces (l : Schedule E D q m) (u : Fin (m + 1) → Piece K e (Fin D × X))
    (h : ∀ j, (u j).cost.Carries (u j).unit) : Path.Paid q (l.partsOfPieces u) := by
  induction l with
  | first => exact ⟨trivial, h 0⟩
  | next t _ ih => exact ⟨ih (Fin.tail u) (fun j => h j.succ), h 0⟩

omit [Fintype J] in
private theorem lift_first (p : GL s.Wire (ZMod n) →* Perm X)
    (u : Piece K e (Fin D × X)) :
    Path.liftStep (μ := μ) (o := o) p .start u = u := by
  obtain ⟨c, g⟩ := u
  apply congrArg (Piece.mk c)
  apply Units.ext
  apply Matrix.ext
  intro i j
  simp only [Piece.prepend, glReindex_val, glTens_val, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.submatrix_apply, Units.val_one]
  change (1 : Matrix (Fin 1) (Fin 1) (Puiseux J K)) 0 0 * g.val i j = g.val i j
  rw [Matrix.one_apply_eq, one_mul]

omit [Fintype J] in
private theorem relabel_prepend {T Q : Type} [Fintype T] [DecidableEq T] [Fintype Q]
    [DecidableEq Q] (a : T ≃ Q × X) (v : Piece K e T) (D : ℕ) :
    (v.prepend (Fin D)).relabel (extendOrder D a) =
      ((v.relabel a).prepend (Fin D)).relabel (Equiv.prodAssoc (Fin D) Q X).symm := by
  unfold extendOrder Piece.prepend Piece.relabel
  rw [glReindex_trans, glReindex_prodCongr, map_one]

omit [Fintype J] in
private theorem mul_start (u : Piece K e (Fin D × X)) :
    u.mul ((Piece.start (e := e) (X := X)).prepend (Fin D)) = u := by
  have one : glTens ((1 : Air J K (Fin D)), (1 : Air J K X)) = 1 := glTens.map_one
  simp only [Piece.mul, Piece.prepend, Piece.start, one, mul_one, GrowthBudget.merge_zero]

omit [Fintype J] in
private theorem relabel_mul {T Q : Type} [Fintype T] [DecidableEq T] [Fintype Q]
    [DecidableEq Q] (a : T ≃ Q) (u v : Piece K e T) :
    (u.mul v).relabel a = (u.relabel a).mul (v.relabel a) := by
  unfold Piece.relabel Piece.mul
  rw [map_mul]

variable {k : ℝ} {L : ℕ} (orders : SharedOrders k L) (r i : ℕ)
    (p : GL s.Wire (ZMod n) →* Perm X)

local notation "width₀" => Calendar.width orders r i

/-- Assemble the whole paid action in register order before choosing
an ordered path or a permutation action on the scalar labels. -/
def fromPieces : {m : ℕ} → (Fin (m + 1) → Piece K e (Fin width₀ × X)) →
    Piece K e ((issuedModes orders r m) i × X)
  | 0, u => u 0
  | _ + 1, u => Physical.joined (fromPieces (Fin.tail u)) (u 0)

omit [Fintype J] in
/-- The path changes the reading, but the stored unit and its full
price depend only on the list of steps in the issued coordinates. -/
theorem issuedTerminal_partsOfPieces (l : Schedule E width₀ q m)
    (u : Fin (m + 1) → Piece K e (Fin width₀ × X)) :
    issuedTerminal orders r i p l (l.partsOfPieces u) = fromPieces orders r i u := by
  induction l with
  | first =>
    rw [issuedTerminal, partsOfPieces, Path.compile, issuedLabels, fromPieces]
    dsimp only
    rw [lift_first]
    exact mul_start (u 0)
  | @next x z q m j d A B hx hz t tag ih =>
    rw [issuedTerminal, partsOfPieces, Path.compile, issuedLabels, fromPieces]
    dsimp only
    let a := issuedLabels orders r i p t
    let b := Path.compile p q (t.partsOfPieces (Fin.tail u))
    refine (relabel_mul (extendOrder width₀ a) (Path.liftStep p q (u 0)) (b.prepend _)).trans ?_
    rw [liftStep_relabel_extendOrder p a (issuedModeEquiv orders r i t)
      (splitModes_eq_issuedLabels orders r i p t), relabel_prepend, ← ih]
    rfl

omit [Fintype J] in
/-- The issued cost is the fold of the step prices, in list order. -/
theorem fromPieces_cost (u : Fin (m + 1) → Piece K e (Fin width₀ × X)) :
    (fromPieces orders r i u).cost =
      (List.ofFn (fun j => (u j).cost)).foldr GrowthBudget.merge 0 := by
  induction m with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, GrowthBudget.merge_zero]
    rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    exact congrArg (GrowthBudget.merge (u 0).cost) (ih (Fin.tail u))

/-- Payment is available without choosing a path, a marking or a port. -/
theorem fromPieces_paid (u : Fin (m + 1) → Piece K e (Fin width₀ × X))
    (h : ∀ j, (u j).cost.Carries (u j).unit) :
    (fromPieces orders r i u).cost.Carries (fromPieces orders r i u).unit := by
  induction m with
  | zero => exact h 0
  | succ m ih =>
    have hv := ((0 : GrowthBudget K e).carries_one (X := (issuedModes orders r m) i)).kron (h 0)
    have hu := ((0 : GrowthBudget K e).carries_one (X := Fin width₀)).kron
      (ih (Fin.tail u) (fun j => h j.succ))
    rw [GrowthBudget.zero_merge] at hv hu
    exact (hv.reindex (Physical.order _ _ _).symm).mul
      (hu.reindex (Equiv.prodAssoc _ _ _).symm)

variable (c : GateScale k) (Y : ThermalReg c.pod.W.thermalScale)
    (pc : GL s.Wire (ZMod n) →* Perm (Y i))

local notation "M₀" => Safe.post (transportModes c orders r 0)

/-- At the selected day it suffices to read each stored action on
its own gate. The schedule supplies the endpoint permutations. -/
theorem steps_partsOfPieces (l : Schedule E width₀ q m)
    (u : Fin (m + 1) → Piece K e (Fin width₀ × Y i))
    {g : E → (M₀ ◇ Y ⇝ M₀ ◇ Y)} {arc : Bool} (marked : Marked c orders r i Y pc g arc l)
    {v : Port J K .arch} (read : ∀ j, (u j).Reads v ((g (l.tags j)).mat i)) :
    Path.Steps pc v arc q (l.partsOfPieces u) := by
  induction l with
  | first =>
    rw [Marked] at marked
    refine ⟨trivial, ?_⟩
    rw [← marked]
    exact read 0
  | next t tag ih =>
    rw [Marked] at marked
    refine ⟨ih (Fin.tail u) marked.1 (fun j => read j.succ), ?_⟩
    rw [← marked.2]
    exact read 0

/-- Changing the sample and its action retains the originally issued piece. -/
theorem terminal_fromPieces (l : Schedule E width₀ q m)
    (u : Fin (m + 1) → Piece K e (Fin width₀ × Y i)) :
    HEq (terminal c orders r i Y pc l (l.partsOfPieces u)) (fromPieces orders r i u) :=
  (terminal_eq orders r i c Y pc l (l.partsOfPieces u)).trans
    (heq_of_eq (issuedTerminal_partsOfPieces orders r i pc l u))

/-- The gate on the physical page reads the terminal product of the stored actions. -/
theorem terminal_reads_pieces (l : Schedule E width₀ q m)
    (u : Fin (m + 1) → Piece K e (Fin width₀ × Y i))
    {g : E → (M₀ ◇ Y ⇝ M₀ ◇ Y)} {arc : Bool} (marked : Marked c orders r i Y pc g arc l)
    {v : Port J K .arch} (read : ∀ j, (u j).Reads v ((g (l.tags j)).mat i)) :
    (terminal c orders r i Y pc l (l.partsOfPieces u)).Reads v
      ((gate c orders r Y g l.tags).mat i) :=
  terminal_reads c orders r i Y pc g l marked _
    (steps_partsOfPieces orders r i c Y pc l u marked read)

end SectionConjecture.LogBound.PriceChange.TerminalBudget.Schedule
