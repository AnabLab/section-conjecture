import SectionConjecture.LogBound.TraceCharts.IssuedSheets

/-!
# One marking order for all vertices of each seed

Use the sum of the vertex sets in trmark 189–219. Every occurrence of
a given vertex reads the same sheet. The graph of the trace uses the
joint fibre of all the sheets. The receiver needs a tuple indexed first
by the seed and then by its vertices. Both numberings come from the
issued table, including the window at the original raw position.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SpreadSheets

open OAI.NumberTheory.Transcendence PeriodBounds
open TorusCharts JointPlan.Centres OperandLetters

variable {B E S K : Type} [CommRing B] [CommRing E] {φ : B →+* E} {h d : ℕ}
  {A T : Type} {J : T → Type} [Fintype T] [∀ t, Fintype (J t)]

/-- Each request uses one joint product of all seed vertices. -/
structure SeedFactors (φ : B →+* E) (h d : ℕ) (A : Type) {T : Type} (J : T → Type) where
  sheet : Request h d → A → (Σ t, J t) → SpreadSheet φ
  five : Request h d → A → Five

namespace SeedFactors

variable (b : SeedFactors φ h d A J) (ξ : E →+* ℂ)

/-- Use a singleton outer index in the ordinary issue machinery. -/
def family : Family φ h d A where
  Λ _ _ := Unit
  J _ _ := Σ t, J t
  factor ν y _ := b.sheet ν y
  five := b.five

variable [Field K] (ν : Request h d) (y : A)

/-- The joint point used in the trace will be read by its projections. -/
abbrev Sheets (x : E →+* K) := ∀ v, Sol x (b.sheet ν y v).actual

/-- Remove exactly the singleton index. -/
def unpack (x : E →+* K) : b.family.Tuples ν y x ≃ b.Sheets ν y x where
  toFun f := f ()
  invFun f _ := f
  left_inv := by intro f; ext i; cases i; rfl
  right_inv _ := rfl

variable (exts : ∀ v, (b.sheet ν y v).Extends K)
  [IsDomain B] [Nontrivial E] [CommRing S] [Algebra S E]
  [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Fintype A] [IsAlgClosed K]
  {k : ℝ} (P : LiftPairing (S := S) E K) (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ)
  {p : S →+* K} (base : P.Γ i ≃ Sol p E)
  {M : (E →+* K) → Type} (split : ∀ x, M x ≃ b.Sheets ν y x)

attribute [local instance] Family.baseAlgebra domain fibreFintype LiftPairing.fibreNonempty

local notation "o" => b.family.order ξ ν y (fun _ => exts) P delay hk i

/-- In the trace use the joint fibre, numbered by these very projections. -/
def graphOrder : MarkingOrder (P.Γ i) (fun x : Sol p E => M x.toRingHom) where
  base := base
  c := ((o) (fun x => (base x).toRingHom)).c
  frame x := (((b.family.spread ξ).order P delay hk i ν y x.toRingHom).trans
    (b.family.tuples ξ ν y (fun _ => exts) x.toRingHom)).trans
      ((b.unpack ν y x.toRingHom).trans (split x.toRingHom).symm)

local notation "r" => b.graphOrder ξ ν y exts P delay hk i base split

/-- At the graph marking, projecting to a vertex gives the issued sheet. -/
theorem graph_read (a : Fin (r).marks) (t : T) (j : J t) :
    split _ (((r).marked a).2) ⟨t, j⟩ =
      (((o) (fun x => (base x).toRingHom)).marked a).2 () ⟨t, j⟩ := by
  let pt := (((o) (fun x => (base x).toRingHom)).marked a)
  exact congrFun ((split (base pt.1).toRingHom).apply_symm_apply (pt.2 ())) ⟨t, j⟩

variable (n : ℕ+) (hn : (n : ℕ) = Module.finrank S E)
  (m windows : ℕ)

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (b.family.spread ξ)) n
local notation "raw" => b.family.atIssue ξ P delay hk i ν y (fun _ => exts)
  (b.family.spread ξ) rfl n hn

include P i exts hn in
/-- Count the actual full list from vertex degrees, including empty vertex sets.
This comparison uses a single fibre of the cover, never freeness of a sheet. -/
theorem issued_length (degree : (Σ t, J t) → ℕ)
    (hdegree : ∀ v (x : E →+* K), Nat.card (Sol x (b.sheet ν y v).actual) = degree v) :
    (((issued).terms delay hk).marks m ν y : ℕ) * windows =
      Module.finrank S E * (∏ v, degree v) * windows := by
  let u := fun x : P.Γ i => x.toRingHom
  let x := Classical.choice (inferInstance : Nonempty (P.Γ i))
  have h := (b.family.issued_marks ξ P delay hk i ν y (b.family.spread ξ) rfl n hn m).trans
    (b.family.marks ξ ν y (fun _ => exts) P delay hk i u m).symm
  have e := Nat.card_congr ((((o) u).frame x).trans (b.unpack ν y (u x)))
  rw [Nat.card_fin, Sheets, Nat.card_pi] at e
  rw [h]
  change Fintype.card (P.Γ i) * (((o) u).c : ℕ) * windows = _
  rw [Sol.card (A := E) (P.common i), e]
  exact congrArg (fun size : ℕ => Module.finrank S E * size * windows)
    (Finset.prod_congr rfl fun v _ => hdegree v (u x))

/-- This is the order passed to the receiver before its pairing of the lifts. -/
def positions :
    Fin ((((issued).terms delay hk).marks m ν y : ℕ) * windows) ≃
      (Σ x : P.Γ i, ∀ t j, Sol (base x).toRingHom (b.sheet ν y ⟨t, j⟩).actual) × Fin windows :=
  (raw (fun x => (base x).toRingHom) m windows).trans <|
    Equiv.prodCongr (Equiv.sigmaCongrRight fun x =>
      (b.unpack ν y (base x).toRingHom).trans (Equiv.piCurry fun t j =>
        Sol (base x).toRingHom (b.sheet ν y ⟨t, j⟩).actual)) (Equiv.refl _)

/-- Read the original frame number and the last coordinate on the graph. -/
def graphWindows :
    Fin ((((issued).terms delay hk).marks m ν y : ℕ) * windows) ≃ Fin (r).marks × Fin windows :=
  let h := (b.family.issued_marks ξ P delay hk i ν y (b.family.spread ξ) rfl n hn m).trans
    (b.family.marks ξ ν y (fun _ => exts) P delay hk i (fun x => (base x).toRingHom) m).symm
  (finCongr (congrArg (fun c : ℕ+ => (c : ℕ) * windows) h)).trans ((r).order windows)

local notation "pos" => b.positions ξ ν y exts P delay hk i base n hn m windows

/-- Neither the lift, the window, nor a single vertex evaluation is reselected. -/
theorem physical (a : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * windows)) :
    let z := b.graphWindows ξ ν y exts P delay hk i base split n hn m windows a
    let pt := (r).marked z.1
    ((pos) a).1.1 = (r).lift z.1 ∧ ((pos) a).2 = z.2 ∧
      ∀ t j, (split _ pt.2 ⟨t, j⟩).toRingHom = (((pos) a).1.2 t j).toRingHom := by
  intro z pt
  refine ⟨rfl, rfl, fun t j => ?_⟩
  exact congrArg Sol.toRingHom (b.graph_read ξ ν y exts P delay hk i base split z.1 t j)

end SeedFactors
end SectionConjecture.LogBound.TraceCharts.SpreadSheets
