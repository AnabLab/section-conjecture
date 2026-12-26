import SectionConjecture.LogBound.LeafGates.Register

/-!
# Both readings of a stored gate at one port

Trmean 37–109, trmark 119–145. Keep convergence for both directions
during the passage from elementary factors to the whole leaf.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

open Filter

variable {J L : Type} [Fintype J] [Field L] {p : Port J L .arch}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {U : (Matrix X X (Puiseux J L))ˣ} {V : (Matrix Y Y (Puiseux J L))ˣ}
    {A B : Matrix X X ℂ} {C D : Matrix Y Y ℂ}

/-- An absolutely converging unit and the two matrices read at the port. -/
structure Reads (p : Port J L .arch) (U : (Matrix X X (Puiseux J L))ˣ)
    (A B : Matrix X X ℂ) : Prop where
  abs : p.Absolute U.val
  abs_inv : p.Absolute U.inv
  mat : p.evalM U.val = A
  back : p.evalM U.inv = B

theorem Reads.one : Reads p (1 : (Matrix X X (Puiseux J L))ˣ) 1 1 :=
  ⟨Puiseux.absoluteM_one, Puiseux.absoluteM_one, p.evalM_one, p.evalM_one⟩

theorem Reads.inverse (h : Reads p U A B) : Reads p U⁻¹ B A :=
  ⟨h.abs_inv, h.abs, h.back, h.mat⟩

theorem Reads.relabel (h : Reads p U A B) (e : X ≃ Y) :
    Reads p (glReindex e U) (reindex e e A) (reindex e e B) := by
  refine ⟨fun x y => h.abs (e.symm x) (e.symm y),
    fun x y => h.abs_inv (e.symm x) (e.symm y), ?_, ?_⟩
  · rw [glReindex_val, Port.evalM_reindex, h.mat]
  · change p.evalM (reindex e e U.inv) = _
    rw [Port.evalM_reindex, h.back]

/-- Tensor both readings at the *same* port. -/
theorem Reads.tensor (h : Reads p U A B) (k : Reads p V C D) :
    Reads p (glTens (U, V)) (A ⊗ₖ C) (B ⊗ₖ D) := by
  refine ⟨Puiseux.AbsoluteM.kron h.abs k.abs, Puiseux.AbsoluteM.kron h.abs_inv k.abs_inv, ?_, ?_⟩
  · exact (Port.evalM_kron h.abs k.abs).trans (by rw [h.mat, k.mat])
  · exact (Port.evalM_kron h.abs_inv k.abs_inv).trans (by rw [h.back, k.back])

/-- Inactive tray slots are carried unchanged. -/
theorem Reads.pad (h : Reads p U A B) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Reads p (glTens (U, (1 : (Matrix Y Y (Puiseux J L))ˣ))) (A ⊗ₖ 1) (B ⊗ₖ 1) :=
  h.tensor Reads.one

end
end SectionConjecture.LogBound.LeafGates
