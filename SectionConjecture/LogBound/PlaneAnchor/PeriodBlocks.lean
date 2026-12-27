import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.VecNotation
import SectionConjecture.LogBound.PlaneAnchor.ChainBlocks
import SectionConjecture.LogBound.PlaneAnchor.PeriodRows

/-!
# Local expansions in the order of the subdivided row

Pack the moving densities, finite parts and slopes and the finite terms of
the reference fibre using the same enumeration as the affine chains.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open MeasureTheory

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {x₀ : Z} {J : Type} {n : ℕ}

/-- The two piecewise inputs of MarkedPlane.periods_at_face on one block. -/
structure PeriodBlock (J : Type) (x : X) (w : X → ℂ) (x₀ : Z) where
  size : ℕ
  density : J → Fin size → X → ℂ → ℝ → ℂ
  finitePart : J → Fin size → X → ℂ
  slope : J → Fin size → X → ℂ
  reference : J → Fin size → Z → ℂ
  expansion : ∀ j r, Expansion x w (density j r) (finitePart j r) (slope j r)
  agree : ∀ j r, finitePart j r x = reference j r x₀

namespace PeriodBlock

/-- A crossing or a waist, before any traversal in reverse. -/
def single (F : J → X → ℂ → ℝ → ℂ) (U B : J → X → ℂ) (V : J → Z → ℂ)
    (h : ∀ j, Expansion x w (F j) (U j) (B j)) (hv : ∀ j, U j x = V j x₀) :
    PeriodBlock J x w x₀ :=
  ⟨1, fun j _ => F j, fun j _ => U j, fun j _ => B j, fun j _ => V j,
    fun j _ => h j, fun j _ => hv j⟩

/-- Traverse the pieces in the opposite order, each with its own reflected clock. -/
def reverse (D : PeriodBlock J x w x₀) : PeriodBlock J x w x₀ where
  size := D.size
  density j r y τ t := -D.density j r.rev y τ (1 - t)
  finitePart j r := -D.finitePart j r.rev
  slope j r := -D.slope j r.rev
  reference j r := -D.reference j r.rev
  expansion j r := (D.expansion j r.rev).reverse
  agree j r := congrArg Neg.neg (D.agree j r.rev)

/-- The output is again a block, so its expansion and reference equality are
available separately on every piece, in the numbering of Clock.Block.forms. -/
def pack (D : Fin n → PeriodBlock J x w x₀) : PeriodBlock J x w x₀ :=
  let e := (Clock.Block.numbering (fun i => (D i).size)).symm
  { size := ∑ i, (D i).size
    density := fun j r => (D (e r).1).density j (e r).2
    finitePart := fun j r => (D (e r).1).finitePart j (e r).2
    slope := fun j r => (D (e r).1).slope j (e r).2
    reference := fun j r => (D (e r).1).reference j (e r).2
    expansion := fun j r => (D (e r).1).expansion j (e r).2
    agree := fun j r => (D (e r).1).agree j (e r).2 }

/-- A nonempty crossing suffices even if some exterior blocks have no pieces. -/
theorem pack_pos (D : Fin n → PeriodBlock J x w x₀) (i : Fin n) (h : 0 < (D i).size) :
    0 < (pack D).size :=
  h.trans_le (Finset.single_le_sum (f := fun k => (D k).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- Reindex the sum of any scalar contributions using the same ordering. -/
theorem sum_numbering (m : Fin n → ℕ) (a : ∀ i, Fin (m i) → ℂ) :
    let e := (Clock.Block.numbering m).symm
    (∑ r, a (e r).1 (e r).2) = ∑ i, ∑ r, a i r := by
  intro e
  let b (s : Σ i, Fin (m i)) := a s.1 s.2
  exact (Fintype.sum_equiv e (fun r => a (e r).1 (e r).2) b
    (fun _ => rfl)).trans (Fintype.sum_sigma b)

/-- The sum in Pieces.integral can first be taken over each original chain. -/
theorem sum_integrals (D : Fin n → PeriodBlock J x w x₀) (j : J) (y : X) (τ : ℂ) :
    (∑ r, ∫ t in (0 : ℝ)..1, (pack D).density j r y τ t) =
      ∑ i, ∑ r, ∫ t in (0 : ℝ)..1, (D i).density j r y τ t :=
  sum_numbering (fun i => (D i).size)
    (fun i r => ∫ t in (0 : ℝ)..1, (D i).density j r y τ t)

theorem sum_finitePart (D : Fin n → PeriodBlock J x w x₀) (j : J) (y : X) :
    (∑ r, (pack D).finitePart j r y) = ∑ i, ∑ r, (D i).finitePart j r y :=
  sum_numbering (fun i => (D i).size) (fun i r => (D i).finitePart j r y)

theorem sum_slope (D : Fin n → PeriodBlock J x w x₀) (j : J) (y : X) :
    (∑ r, (pack D).slope j r y) = ∑ i, ∑ r, (D i).slope j r y :=
  sum_numbering (fun i => (D i).size) (fun i r => (D i).slope j r y)

/-- The contribution to the reference matrix in the given column. -/
def total (D : PeriodBlock J x w x₀) (j : J) (z : Z) : ℂ :=
  ∑ r, D.reference j r z

theorem total_at_face (D : PeriodBlock J x w x₀) (j : J) :
    (∑ r, D.finitePart j r x) = D.total j x₀ :=
  Finset.sum_congr rfl fun r _ => D.agree j r

theorem total_pack (D : Fin n → PeriodBlock J x w x₀) (j : J) (z : Z) :
    (pack D).total j z = ∑ i, (D i).total j z :=
  sum_numbering (fun i => (D i).size) (fun i r => (D i).reference j r z)

theorem total_reverse (D : PeriodBlock J x w x₀) (j : J) (z : Z) :
    D.reverse.total j z = -D.total j z := by
  change (∑ r : Fin D.size, -D.reference j r.rev z) = -(∑ r, D.reference j r z)
  rw [Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Fintype.sum_equiv Fin.revPerm
    (fun r : Fin D.size => D.reference j r.rev z) (fun r => D.reference j r z)
    (fun _ => rfl))

theorem total_self (F C : PeriodBlock J x w x₀) (j : J) (z : Z) :
    (pack ![F, C]).total j z = F.total j z + C.total j z := by
  rw [total_pack, Fin.sum_univ_two]
  rfl

/-- In the orientation of the marked loop the forward tree reading is subtracted. -/
theorem total_joining (F C T L : PeriodBlock J x w x₀) (j : J) (z : Z) :
    (pack ![F, C, T.reverse, L]).total j z =
      F.total j z + C.total j z - T.total j z + L.total j z := by
  rw [total_pack, Fin.sum_univ_four]
  change F.total j z + C.total j z + T.reverse.total j z + L.total j z = _
  rw [total_reverse, sub_eq_add_neg]

/-- In particular a row of the reference assembly is precisely this sum. -/
theorem assemble_reference (D : J → PeriodBlock J x w x₀) (i j : J) (z : Z) :
    assemble (k := fun a => (D a).size) (fun a => (D a).reference) z i j =
      (D i).total j z := rfl

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti

variable {Y : SchFT ℂ} {T : Type} [TopologicalSpace T]
    {U V P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}

/-- Specialize the family on the chosen sheet before passing to the affine chain. -/
def forms (D : PeriodBlock J x w x₀) (y : X) (τ : ℂ) : J → Fin D.size → ℝ → ℂ :=
  fun j r => D.density j r y τ

/-- Exact agreement of one clock block with a family, including its length.
For a literal chain with the prescribed form the witness is its chain field. -/
def Matches (D : PeriodBlock J x w x₀) (y : X) (τ : ℂ)
    (B : Clock.Block (Y := Y) U V P Q A) : Prop :=
  ∃ R : Clock.Chain (Y := Y) U V P Q A (D.forms y τ),
    B = ⟨D.size, D.forms y τ, R⟩

/-- Check agreement one block at a time. This avoids transporting the entire
flattened chain along a dependent equality of its total lengths. -/
theorem realizes_pack (D : Fin n → PeriodBlock J x w x₀) (y : X) (τ : ℂ)
    {B : Fin n → Clock.Block (Y := Y) U V P Q A}
    {f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)} {value : (cochain ℚ T).E 1 → ℚ}
    (h : ∀ i, (D i).Matches y τ (B i))
    (hr : Clock.RealizesRow (Y := Y) U V P Q A f (Clock.Block.forms B) value) :
    Clock.RealizesRow (Y := Y) U V P Q A f ((pack D).forms y τ) value := by
  unfold Matches at h
  choose R hR using h
  have hb : B = fun i => ⟨(D i).size, (D i).forms y τ, R i⟩ := funext hR
  rw [hb] at hr
  exact hr

end PeriodBlock

end SectionConjecture.LogBound.PlaneAnchor
