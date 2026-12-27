import SectionConjecture.LogBound.PlaneAnchor.SectionShift

/-!
# The square period matrix in the descended marking
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

open LimitFrame LimitColumns

/-- Intertwining on both factors of the Hom, with the same scale. -/
structure Residues (F : LinkFrame n) (R : Matrix n n ℂ) (b c : ℂ) : Prop where
  ne : c ≠ 0
  plane : (F.D.val - 1).map φ * F.U.val = c • (F.U.val * R)
  legendre : (F.L.val - 1).map φ * F.V.val = c • (F.V.val * leg b)

variable {G : LinkFrame n} {R : Matrix n n ℂ} {b c : ℂ}

omit [Current] in
/-- Take the square period matrix in the prescribed de Rham section.
Its product with the quotient map is the full rectangular comparison. -/
theorem Residues.period (h : G.Residues R b c) :
    ∃ P : GL n ℂ, P.val = G.value * put ℂ n 1 ∧ G.value = P.val * project R b := by
  obtain ⟨i, hi⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (columns G.sd G.basis G.ne G.fix G.step).onto
  have qi : G.Q * (i * G.g.inv) = 1 := by
    rw [Q, Matrix.mul_assoc, ← Matrix.mul_assoc _ i, hi, Matrix.one_mul, G.g.val_inv]
  have complex : G.Q.map φ * (i * G.g.inv).map φ = 1 := by
    rw [← Matrix.map_mul, qi, Matrix.map_one _ (map_zero _) (map_one _)]
  have unit : IsUnit (G.U.val ⊗ₖ G.V.invᵀ) :=
    G.U.isUnit.kronecker ((isUnit_transpose _).mpr G.V⁻¹.isUnit)
  have kill := kills R b h.ne G.kill_complex
    (LimitComparison.intertwine _ _ _ _ G.V _ _ h.plane h.legendre)
  obtain ⟨P, he, -, hh⟩ := LimitFrame.period R b _ _ complex unit.unit kill
  exact ⟨P, he, hh⟩

variable (A : Family E X L F) (law : SectionLaw n) (hc : Continuous (fun u => (F u).value))
    (h : Strict E₀ E ι.toHom k)
    (J : Rays E₀ ((block X L).toArithmeticSystem.pull k) n)
    (hq : ∀ s, J.q s = (A.M (ι.lift s) (sectionRay h J.a s)).project.map ψ)

include law hc hq in
/-- The square matrix of the de Rham quotient and its rational Betti
frame have exactly the changes of marking of the descended system. -/
theorem Family.period_eq (Z : LocalFrames F)
    (P : S.Mark → GL n ℂ) (hv : ∀ s, (P s).val = (F (ι.lift s)).value * put ℂ n 1)
    (s t : S.Mark) (e : S.loc s = S.loc t) :
    P t = GeneralLinearGroup.map φ (J.system.shift s t e) * P s ∧
      (F (ι.lift t)).g = J.system.shift s t e * (F (ι.lift s)).g := by
  have eq := A.marking law hc h J hq Z s t e
  refine ⟨Units.ext ?_, eq.1⟩
  change (P t).val = (J.system.shift s t e).val.map φ * (P s).val
  rw [hv t, hv s, eq.2, Matrix.mul_assoc]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
