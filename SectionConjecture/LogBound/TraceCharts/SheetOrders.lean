import SectionConjecture.LogBound.TraceCharts.SpreadSheets

/-!
# All levels and vertices in the original marking orders

Trchoice 348–425 and trmark 189–209. Keep every factor, use the issued
indices on the paired fibres and put the window last.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open SheetAlgebras
open TorusCharts TorusCharts.LevelMarkings JointPlan.Centres OperandLetters
open scoped TensorProduct

namespace SpreadSheets

variable {B E S K : Type} [CommRing B] [CommRing E] {φ : B →+* E}
  {h d : ℕ} {A : Type}

/-- Every level copy and every named vertex in that copy. Distinct
copies with identical data still give distinct factors. -/
structure Family {B E : Type} [CommRing B] [CommRing E] (φ : B →+* E)
    (h d : ℕ) (A : Type) where
  Λ : Request h d → A → Type
  J : Request h d → A → Type
  [levels : ∀ ν y, Fintype (Λ ν y)]
  [vertices : ∀ ν y, Fintype (J ν y)]
  factor : ∀ ν y, Λ ν y → J ν y → SpreadSheet φ
  five : Request h d → A → Five

attribute [instance] Family.levels Family.vertices

namespace Family

variable (b : Family φ h d A) (ξ : E →+* ℂ)

/-- The table for issue. One complex point witnesses nontriviality,
and does not participate in numbering the geometric points. -/
def spread : SpreadFrames (Base φ) h d A where
  J ν y := b.Λ ν y × b.J ν y
  F ν y t := (b.factor ν y t.1 t.2).issued
  nonzero ν y t := (b.factor ν y t.1 t.2).nonzero ξ
  five := b.five

variable [Field K] (ν : Request h d) (y : A)

/-- Exactly the vertex-wise product used on one lift by the H calculation. -/
abbrev Tuples (x : E →+* K) := ∀ l j, Sol x (b.factor ν y l j).actual

local instance baseAlgebra (φ : B →+* E) : Algebra (Base φ) E := (toCover φ).toAlgebra

attribute [local instance] SpreadFrames.finite SpreadFrames.ring SpreadFrames.algebra
  SpreadFrames.finiteModule SpreadFrames.nonzero SpreadFrames.etale

variable (exts : ∀ l j, (b.factor ν y l j).Extends K)

/-- Pull back along the spread, evaluate the same room sheets, then curry
the full product. There is no restriction to the vertices of the walk. -/
def tuples (x : E →+* K) :
    (b.spread ξ).Fibre ν y x ≃ b.Tuples ν y x :=
  (pullback ((b.spread ξ).F ν y) x).trans
    { toFun := fun f l j => (exts l j x).choose (f (l, j))
      invFun := fun g t => (exts t.1 t.2 x).choose.symm (g t.1 t.2)
      left_inv := fun _f => funext fun t => (exts t.1 t.2 x).choose.symm_apply_apply _
      right_inv := fun _g => funext fun l => funext fun j =>
        (exts l j x).choose.apply_symm_apply _ }

/-- Retain every room function in the tuple. -/
theorem tuples_apply (x : E →+* K) (f : (b.spread ξ).Fibre ν y x)
    (l : b.Λ ν y) (j : b.J ν y) (z : (b.factor ν y l j).room.E) :
    let r := b.factor ν y l j
    b.tuples ξ ν y exts x f l j (res r.room r.sep z) =
      pullback ((b.spread ξ).F ν y) x f (l, j) (res r.room (clear r.sep) z) :=
  (exts l j x).choose_spec _ z

variable [IsDomain B] [Nontrivial E] [CommRing S] [Algebra S E]
  [Module.Free S E] [Module.Finite S E] [Fintype A] [IsAlgClosed K]
  {k : ℝ} (P : LiftPairing (S := S) E K) (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ)

attribute [local instance] domain fibreFintype LiftPairing.fibreNonempty

/-- Use the same lift representatives in both numberings. For the common
side use the original point, and for the arc use its paired lift. -/
def order (u : P.Γ i → E →+* K) :
    MarkingOrder (P.Γ i) (fun x => b.Tuples ν y (u x)) where
  base := Equiv.refl _
  c := (b.spread ξ).count P delay hk i ν y
  frame x := ((b.spread ξ).order P delay hk i ν y (u x)).trans (b.tuples ξ ν y exts (u x))

variable [Algebra.Etale S E] (u : P.Γ i → E →+* K)

local notation "ord" => b.order ξ ν y exts P delay hk i
local notation "lifts" => (Subtype.mk (Module.finrank S E)
  (LiftPairing.degree_pos (E := E) (P.common i)) : ℕ+)
local notation "table" => SpreadFrames.table (b.spread ξ) lifts

/-- Before any windows or copies, the issued marking count is the
cardinality used by either enumeration. -/
theorem marks (m : ℕ) :
    ((ord) u).marks = ((table).terms delay hk).marks m ν y := by
  apply Subtype.ext
  change Fintype.card (P.Γ i) * ((table).copies delay hk ν y : ℕ) =
    Module.finrank S E * ((table).degree ν y : ℕ)
  rw [FibreTable.copies_eq]
  exact congrArg (· * _) (Sol.card (A := E) (P.common i))

variable (m windows : ℕ)

/-- The original position is a marking followed by a window. -/
def positions :
    Fin ((((table).terms delay hk).marks m ν y : ℕ) * windows) ≃
      (Σ x, b.Tuples ν y (u x)) × Fin windows :=
  (finCongr (congrArg (fun n : ℕ+ => (n : ℕ) * windows)
    (b.marks ξ ν y exts P delay hk i u m).symm)).trans (((ord) u).enumerate windows)

/-- Each raw ordinal has the same window and the same first two indices
in the two lists. The actual sheets are read through their respective orders. -/
theorem positions_at (v : P.Γ i → E →+* K)
    (a : Fin ((((table).terms delay hk).marks m ν y : ℕ) * windows)) :
    let pos := b.positions ξ ν y exts P delay hk i
    let numbered := finCongr (congrArg (fun n : ℕ+ => (n : ℕ) * windows)
      (b.marks ξ ν y exts P delay hk i u m).symm) a
    let r := ((ord) u).order windows numbered
    let slot := ((ord) u).index r.1
    let list (f : P.Γ i → E →+* K) := b.tuples ξ ν y exts (f slot.1)
      ((b.spread ξ).order P delay hk i ν y (f slot.1) slot.2)
    pos u m windows a = (⟨slot.1, list u⟩, r.2) ∧
      pos v m windows a = (⟨slot.1, list v⟩, r.2) :=
  ⟨rfl, rfl⟩

/-- The window used for the uniform bank is the last coordinate of
the original raw ordinal, even after transport of the marking count. -/
theorem positions_window
    (a : Fin ((((table).terms delay hk).marks m ν y : ℕ) * windows)) :
    (b.positions ξ ν y exts P delay hk i u m windows a).2 =
      (finProdFinEquiv.symm a : Fin (((table).terms delay hk).marks m ν y) × Fin windows).2 :=
  rfl

omit [Algebra.Etale S E] in
/-- The readings of the sheet over either lift, after any scalar
embedding, are those of the already issued frame at the same ordinal. -/
theorem frame_at {L : Type} [Field L] (v : K →+* L) (x : P.Γ i)
    (a : Fin ((b.spread ξ).count P delay hk i ν y))
    (l : b.Λ ν y) (j : b.J ν y) (z : (b.factor ν y l j).room.E) :
    let r := b.factor ν y l j
    v (((ord) u).frame x a l j (res r.room r.sep z)) =
      pullback ((b.spread ξ).F ν y) (v.comp (u x))
        ((b.spread ξ).send P delay hk i ν y (u x) v a) (l, j)
        (res r.room (clear r.sep) z) :=
  congrArg v (b.tuples_apply ξ ν y exts (u x)
    ((b.spread ξ).order P delay hk i ν y (u x) a) l j z)

/-- Common and arc enumerations at the original pair. Changes in matching
at a success act on these lists only after issue. -/
theorem paired_positions
    (a : Fin ((((table).terms delay hk).marks m ν y : ℕ) * windows)) :
    let common := fun x : P.Γ i => x.toRingHom
    let arc := fun x : P.Γ i => (P.pair i x).toRingHom
    let pos := b.positions ξ ν y exts P delay hk i
    ∃ x : P.Γ i, ∃ c : Fin ((b.spread ξ).count P delay hk i ν y),
      ∃ w : Fin windows,
        pos common m windows a = (⟨x, ((ord) common).frame x c⟩, w) ∧
        pos arc m windows a = (⟨x, ((ord) arc).frame x c⟩, w) := by
  intro common arc pos
  let numbered := finCongr (congrArg (fun n : ℕ+ => (n : ℕ) * windows)
    (b.marks ξ ν y exts P delay hk i common m).symm) a
  let r := ((ord) common).order windows numbered
  let slot := ((ord) common).index r.1
  exact ⟨slot.1, slot.2, r.2, b.positions_at ξ ν y exts P delay hk i common m windows arc a⟩

end Family
end SpreadSheets
end SectionConjecture.LogBound.TraceCharts
