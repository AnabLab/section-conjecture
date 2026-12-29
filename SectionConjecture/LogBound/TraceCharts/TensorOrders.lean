import SectionConjecture.LogBound.TraceCharts.SheetOrders

/-!
# The joint tensor order on the two fibres

Trmark 189–209 and trchoice 348–425. Read each of the original frame slots
as a point on the joint tensor cover, using every level and vertex. The base
on the arc side is the issued pairing, independent of any later matching.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SpreadSheets.Family

open OAI.NumberTheory.Transcendence PeriodBounds
open TorusCharts JointPlan.Centres OperandLetters
open scoped TensorProduct

variable {B E S K : Type} [CommRing B] [CommRing E] {φ : B →+* E}
  {h d : ℕ} {A : Type} (b : Family φ h d A)
  (ξ : E →+* ℂ) [Field K] (ν : Request h d) (y : A)
  [DecidableEq (b.Λ ν y)] [DecidableEq (b.J ν y)]

local notation "Jnt" => (⨂[E] t : b.Λ ν y × b.J ν y,
  SpreadSheet.actual (b.factor ν y (Prod.fst t) (Prod.snd t)))

/-- The tensor point remembers exactly the curried tuple of level and vertex sheets. -/
def factors (x : E →+* K) : Sol x Jnt ≃ b.Tuples ν y x :=
  (MarkingAlgebra.solEquiv x).trans
    { toFun := fun f l j => f (l, j)
      invFun := fun g t => g (Prod.fst t) (Prod.snd t)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (exts : ∀ l j, (b.factor ν y l j).Extends K)
  [IsDomain B] [Nontrivial E] [CommRing S] [Algebra S E]
  [Module.Free S E] [Module.Finite S E] [Fintype A] [IsAlgClosed K]
  {k : ℝ} (P : LiftPairing (S := S) E K) (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ)
  {p : S →+* K} (base : P.Γ i ≃ Sol p E)

attribute [local instance] baseAlgebra domain fibreFintype LiftPairing.fibreNonempty

/-- Use `Equiv.refl _` at the common point, `P.pair i` at the arc point. -/
def tensorOrder :
    MarkingOrder (P.Γ i) (fun x : Sol p E => Sol x.toRingHom Jnt) where
  base := base
  c := (b.spread ξ).count P delay hk i ν y
  frame x := (((b.spread ξ).order P delay hk i ν y x.toRingHom).trans
    (b.tuples ξ ν y exts x.toRingHom)).trans (b.factors ν y x.toRingHom).symm

local notation "r" => b.tensorOrder ξ ν y exts P delay hk i base
local notation "o" => b.order ξ ν y exts P delay hk i (fun x => Sol.toRingHom (base x))

/-- Every original vertex reading is recovered at the same frame index. -/
theorem tensor_frame (x : P.Γ i) (c : Fin ((b.spread ξ).count P delay hk i ν y)) :
    b.factors ν y (base x).toRingHom ((r).frame (base x) c) = (o).frame x c :=
  (b.factors ν y (base x).toRingHom).apply_symm_apply _

variable [Algebra.Etale S E]

/-- The entire tuple at the raw marking index agrees with the tuple
of the corresponding marking in the trace cover. -/
theorem tensor_marked (i₀ : Fin (r).marks) :
    b.factors ν y ((r).marked i₀).1.toRingHom ((r).marked i₀).2 =
      ((o).marked i₀).2 :=
  b.tensor_frame ξ ν y exts P delay hk i base ((r).lift i₀) ((r).index i₀).2

variable (w : ℕ)

local notation "degree" => (∏ t : b.Λ ν y × b.J ν y,
  Module.finrank (Base φ) (SpreadSheet.issued (b.factor ν y (Prod.fst t) (Prod.snd t))))

/-- The number of raw positions in the product notation of the trace cover. -/
theorem tensor_count : Module.finrank S E * degree * w = ((r).marks : ℕ) * w := by
  have card : Fintype.card (P.Γ i) = Module.finrank S E := Sol.card (P.common i)
  have copies : ((b.spread ξ).count P delay hk i ν y : ℕ) = degree :=
    congrArg PNat.val (FibreTable.copies_eq _ delay hk ν y)
  exact congrArg (· * w) (congrArg₂ Nat.mul card.symm copies.symm)

/-- Keep the marking first and window last at the prescribed graph length. -/
def tensorWindows {n : ℕ} (hn : n = Module.finrank S E * degree * w) :
    Fin n ≃ Fin (r).marks × Fin w :=
  (finCongr (hn.trans (b.tensor_count ξ ν y exts P delay hk i base w))).trans ((r).order w)

end SectionConjecture.LogBound.TraceCharts.SpreadSheets.Family
