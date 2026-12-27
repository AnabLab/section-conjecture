import SectionConjecture.LogBound.ScalarCopy.Internal
import SectionConjecture.LogBound.SeedEstimates.CirclePattern
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast
import OAI.AlgebraicGeometry.ZilberPink.Availability.GaugeOperations

/-!
# The two numbered bases of one adjusted lattice

Pass a fixed unimodular change to the table coordinates and combine it
with the permutation of the actual stage. A finite-index change belongs
among the preceding arrows with its prescribed anchor (trmark, lines 8–16).
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds
open ScalarCopy.Labels (columns)

variable {m : FI}

/-- Integral coordinates at the display. -/
def tableIntegral [M : World] [Arith M] [IndexWorld M] [Fintype (columns m).E]
    [DecidableEq (columns m).E] (g : GL m.α ℤ) : GL (columns m).E (★ℤ) :=
  asGL ℤ (columns m).E ✧g

theorem tableIntegral_cx (g : GL m.α ℤ) (T : Matrix m m ℂ)
    (eq : g.val.map (Int.castRingHom ℂ) = T) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns m).E] [DecidableEq (columns m).E],
      (((tableIntegral (m := m) g).val.map zReal).map cxMap) =
        asMat ℂ (columns m).E (columns m).E ✧T := by
  eventually M =>
  intro _ _ _
  unfold tableIntegral zReal cxMap
  rw [‡(asGL_val ℤ), ‡(asMat_algebraMap ℤ ℝ), ‡(asMat_algebraMap ℝ ℂ)]
  congr 1
  unfold columns
  transfer +merge
  rw [← eq]
  ext i j
  simp

section
variable [M : World] [Arith M] [IndexWorld M] [Fintype (columns m).E] [DecidableEq (columns m).E]
    {I : Type} [Fintype I] [DecidableEq I]

def toTable (g : GL m.α ℤ) (e : I ≃ (columns m).E) : Matrix (columns m).E I (★ℤ) :=
  (tableIntegral (m := m) g).val * basisMap (★ℤ) e

def fromTable (g : GL m.α ℤ) (e : I ≃ (columns m).E) : Matrix I (columns m).E (★ℤ) :=
  basisMap (★ℤ) e.symm * (tableIntegral (m := m) g)⁻¹.val

omit [DecidableEq I] in
theorem toTable_fromTable (g : GL m.α ℤ) (e : I ≃ (columns m).E) :
    toTable g e * fromTable g e = 1 := by
  rw [toTable, fromTable, Matrix.mul_assoc, ← Matrix.mul_assoc (basisMap (★ℤ) e),
    basisMap_mul_symm e, Matrix.one_mul, Units.mul_inv]

omit [Fintype I] in
theorem fromTable_toTable (g : GL m.α ℤ) (e : I ≃ (columns m).E) :
    fromTable g e * toTable g e = 1 := by
  rw [fromTable, toTable, Matrix.mul_assoc, ← Matrix.mul_assoc _ (tableIntegral (m := m) g).val,
    Units.inv_mul, Matrix.one_mul, basisMap_symm_mul]

omit [Fintype I] [DecidableEq I] in
theorem toTable_cx (g : GL m.α ℤ) (e : I ≃ (columns m).E) :
    ((toTable g e).map zReal).map cxMap =
      (((tableIntegral (m := m) g).val.map zReal).map cxMap) * basisMap (★ℂ) e := by
  rw [toTable, Matrix.map_mul, Matrix.map_mul, basisMap_map, basisMap_map]

end

open FlagInterpolation (Tape push push_mul push_one)

/-- Use this at the root together with the coordinate identity for each sampled flag. -/
theorem toTable_push (g : GL m.α ℤ) (T : Matrix m m ℂ)
    (eq : g.val.map (Int.castRingHom ℂ) = T) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns m).E] [DecidableEq (columns m).E]
      {I : Type} [Fintype I] [DecidableEq I] (e : (columns m).E ≃ I)
      (A : iFlt ℂ (columns m).E) (F : Tape (★ℂ) I),
      F = push (basisMap (★ℂ) e) (asFlt ℂ (columns m).E A) →
      push (((toTable (m := m) g e.symm).map zReal).map cxMap) F =
        asFlt ℂ (columns m).E ✧(push T A) := by
  eventually M =>
  intro _ _ _ I _ _ e A F h
  rw [toTable_cx, h, push_mul, ← push_mul (basisMap (★ℂ) e.symm), basisMap_symm_mul,
    push_one, ‡(tableIntegral_cx (m := m) g T eq), ‡(asFlt_push ℂ)]
  congr 1
  unfold columns
  transfer +merge
  rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
