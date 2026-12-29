import SectionConjecture.LogBound.InternalSheets.Regular
import SectionConjecture.LogBound.TraceCharts.ComplexWindow

/-!
# Holomorphy of the complex window

Lemma 22.4(a), trmark 119–145 and 271–316, for `EtalePatch.regular`. The complex window
(`complexWindow`) is `Regular` on an open set as soon as its point gates are holomorphic there:
the permutations, the identity, the projections and the floors do not move
(`regular_complexWindow`). The complex leaf gate (`leafUnit`) is holomorphic if its sampled
operators are, since the Fourier change `Pump.prism` and the template permutation are fixed
linear operations (`holo_leafUnit`); a sampled operator is holomorphic if its moving gate is,
the seed being fixed (`holo_sampled`). The inverse gates need no hypothesis of their own
(`Holo.inv`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel.ThermalPrice VolumeComparison Groups
open PeriodBounds HodgeBounds FourierGates
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot InternalSheets FullRows
open Matrix
open scoped Classical Kronecker

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}

section Holo

variable {m n m' n' : Type*}

theorem holo_submatrix {f : E → Matrix m n ℂ} (hf : Holo V f) (r : m' → m) (c : n' → n) :
    Holo V fun z => (f z).submatrix r c :=
  fun a b => hf (r a) (c b)

theorem holo_kronecker_const {f : E → Matrix m n ℂ} (hf : Holo V f) (N : Matrix m' n' ℂ) :
    Holo V fun z => f z ⊗ₖ N :=
  fun a b => (hf a.1 b.1).mul_const (N a.2 b.2)

theorem holo_rowBlockDiagonal {ι : Type*} [DecidableEq ι] {f : E → ι → Matrix m n ℂ}
    (hf : ∀ i, Holo V fun z => f z i) :
    Holo V fun z => OAI.Analysis.MatrixNorm.rowBlockDiagonal (f z) := by
  intro a b
  simp only [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply]
  by_cases h : a.1 = b.1
  · simp only [h, ite_true]
    exact hf b.1 a.2 b.2
  · simp only [h, ite_false]
    exact differentiableOn_const 0

end Holo

section Leaf

variable {X A P : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype P]
  [DecidableEq P] {n d : ℕ}

/-- The Fourier change of a holomorphic array is holomorphic. -/
theorem holo_prism {M : E → Fin n → Fin d → Matrix X X ℂ} (h : ∀ l c, Holo V fun z => M z l c) :
    Holo V fun z => Pump.prism (M z) :=
  ((Holo.const _).mul (holo_rowBlockDiagonal fun l => holo_rowBlockDiagonal (h l))).mul
    (Holo.const _)

/-- **The complex leaf gate is holomorphic** if its sampled operators are. -/
theorem holo_leafUnit (eM : Pump.Hub n d X × A ≃ P) (τ : Equiv.Perm P)
    {g : E → Fin n → Fin d → (Matrix X X ℂ)ˣ} (h : ∀ l c, Holo V fun z => (g z l c).val) :
    Holo V fun z => (leafUnit eM τ (g z)).val := by
  simp only [leafUnit, Units.val_mul, glReindex_val, glTens_val, reindex_apply]
  exact (Holo.const _).mul (holo_submatrix (holo_kronecker_const (holo_prism h) _) _ _)

/-- A sampled operator is holomorphic if its moving gate is; the seed gate is fixed. -/
theorem holo_sampled {XM XS : Type} [Fintype XM] [DecidableEq XM] [Fintype XS] [DecidableEq XS]
    {gM : E → (Matrix XM XM ℂ)ˣ} (gS : (Matrix XS XS ℂ)ˣ) (h : Holo V fun z => (gM z).val) :
    Holo V fun z => (glTens (gM z, gS)).val := by
  simp only [glTens_val]
  exact holo_kronecker_const h _

end Leaf

section Window

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {t : ℝ} {I J : Type}
  {A C : Branch (Atom I J)}

/-- **The complex window is regular** where its point gates are holomorphic. The other gates, the
projections and the floors are fixed. -/
theorem regular_complexWindow {pt : E → I → (Matrix B.Leg B.Leg ℂ)ˣ}
    (h : ∀ i, Holo V fun z => (pt z i).val) (perm : J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
    (present future : Set B.Leg) (C₁ C₂ q : ℝ) :
    Regular (fun z => complexWindow (t := t) (A := A) (C := C) (pt z) perm r present future C₁ C₂
      q) V where
  gates l := by
    change Holo V fun z => ((complexWindow (t := t) (A := A) (C := C) (pt z) perm r present
      future C₁ C₂ q).V (Window.labels A C l).1).val
    simp only [complexWindow_V]
    generalize (Window.labels A C l).1 = c
    cases c with
    | point i => exact holo_submatrix (h i) r r
    | ref j => exact Holo.const _
    | base => exact Holo.const _
  proj _ := Holo.const _
  floor _ _ _ _ := rfl

end Window

end

end SectionConjecture.LogBound.TraceCharts
