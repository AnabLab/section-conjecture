import SectionConjecture.LogBound.JointPlan.Centres.Frame
import SectionConjecture.LogBound.ShortTranslations.Basis
import SectionConjecture.LogBound.ShortTranslations.Frame
import SectionConjecture.LogBound.ShortTranslations.Monomials

/-!
# The central presentation before imposing zero output

Sections 14, 16, 17 and 19.1. Use one integral matrix for the
inverse image of the matched coefficients on the finite wire and
for the corresponding subspace of the complex column space.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagInterpolation MarkedWires

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI}

/-- Rows of D indexed by the Lie monomial and then by the
monomial in the independent endpoint coordinates. -/
abbrev Coeff (h d R : ℕ) := Request h d × Request h (R - 1)

/-- The forgotten variables, P, and the diagonal D. -/
abbrev Source (L : FI) (h d R : ℕ) := L.α ⊕ Request h d ⊕ Coeff h d R

/-- The basis of the saturated restriction, before projecting away
the central kernel. In the duplicate slots the matrix reads D
literally. Its polynomial projection on the digit band is the one
of the marked family, including its kernel, after one affine change
of the polynomial variables and a unit. -/
structure Presentation (a : Central S K h d) (L : FI) (R : ℕ) where
  basis : Columns (Source L h d R) K ≃+ a.raw
  matrix : Matrix S.source.α (Source L h d R) ℤ
  coordinates : ∀ x, (basis x).val = mv matrix x
  /-- The change from the geometric to the nominated polynomial
  coordinates, one per side and stage, the same at every lift. -/
  frame : ShortTranslations.Frame h K.len
  /-- The raw projection reads the nominated falling factorial coefficients
  of the geometric polynomial `P = ∑ μ, P_μ Z^μ`, whose ordinary monomial
  coefficients `P_μ` are the integer columns: `ShortTranslations.fromMonomial`
  converts them, and the frame then gives `χ^w P(UZ + c)` by
  `ShortTranslations.write_fromMonomial` and `ShortTranslations.Frame.identity`. -/
  polynomial : ∀ x, a.poly (basis x) =
    frame.act d (ShortTranslations.fromMonomial _ h d fun μ => x (.inr (.inl μ)))
  duplicate : Coeff h d R ↪ S.source.α
  diagonal : ∀ z j, matrix (duplicate z) j = if j = .inr (.inr z) then 1 else 0
  independent : Function.Injective (matrix.map (Int.cast : ℤ → ℂ)).mulVec

/-- The ambient list on which both flags are defined. -/
abbrev ListIndex (S : Shape) := S.extra.α ⊕ S.shared.α

namespace Presentation

variable {a : Central S K h d} (e : Presentation a L R)

/-- The polynomial projection vanishes exactly when the geometric
polynomial coordinates do, since the conversion to falling factorials
and the frame act by automorphisms. -/
theorem poly_eq_zero_iff (x : Columns (Source L h d R) K) :
    a.poly (e.basis x) = 0 ↔ (fun μ => x (.inr (.inl μ))) = 0 := by
  rw [e.polynomial, AddEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

/-- Without translation the constant coefficient of the projection is
the geometric one times the unit. On the arc this reads `P(0) = 0`
of `ph` in the integer columns (`Presentations.arcTorsion`). -/
theorem poly_origin (hc : e.frame.c = 0) (x : Columns (Source L h d R) K) :
    a.poly (e.basis x) (DigitBlocks.origin h d) =
      e.frame.χ.val ^ e.frame.weight * x (.inr (.inl (DigitBlocks.origin h d))) := by
  rw [e.polynomial, ← ShortTranslations.constant (e.frame.act d _),
    ShortTranslations.Frame.identity, MvPolynomial.smul_eval,
    ShortTranslations.constant_affine, hc, ShortTranslations.constant,
    ShortTranslations.fromMonomial_origin]

/-- Supply the central coordinates before adjoining I and the
scalar inputs. The forgotten coordinate ranges over the whole fibre. -/
def vector (z : L.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (C : ℂ) (X N : S.inputs.α → ℂ) (O : S.output.α → ℂ) :
    ListIndex S → ℂ :=
  let v := (e.matrix.map (Int.cast : ℤ → ℂ)).mulVec (Sum.elim z (Sum.elim P D))
  Sum.elim (Sum.elim v I) (Sum.elim (fun _ => C) (Sum.elim X (Sum.elim N O)))

/-- The coefficient in each marked scalar slot is precisely the
coefficient used on the moving side. -/
theorem duplicate_apply (z : L.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (C : ℂ) (X N : S.inputs.α → ℂ) (O : S.output.α → ℂ)
    (j : Coeff h d R) :
    e.vector z P D I C X N O (.inl (.inl (e.duplicate j))) = D j := by
  change (e.matrix.map (Int.cast : ℤ → ℂ)).mulVec (Sum.elim z (Sum.elim P D))
      (e.duplicate j) = D j
  simp [Matrix.mulVec, dotProduct, e.diagonal, ite_mul]

/-- The central quotient has the image filtration. Lifts at
different levels may have different kernel coordinates. -/
def image (V : Set (ListIndex S → ℂ)) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (C : ℂ) (X N : S.inputs.α → ℂ)
    (O : S.output.α → ℂ) : Prop :=
  ∃ z, e.vector z P D I C X N O ∈ V

/-- Pull the forgotten variables back through the same integral
presentation, before imposing any scalar restrictions. -/
def kernel (F : Tape ℂ (ListIndex S)) : Tape ℂ L.α := fun i =>
  (F i).comap
    ({ toFun := fun z => e.vector z 0 0 0 0 0 0 0
       map_add' := by
        intro x y
        have h : (Sum.elim (x + y) (Sum.elim (0 : Request h d → ℂ) (0 : Coeff h d R → ℂ))) =
            Sum.elim x (Sum.elim 0 0) + Sum.elim y (Sum.elim 0 0) := by
          ext (j | j | j) <;> simp
        unfold vector
        rw [h, Matrix.mulVec_add]
        funext j
        rcases j with (j | j) | j | j | j | j
        · rfl
        all_goals
          change (0 : ℂ) = _
          exact (add_zero _).symm
       map_smul' := by
        intro c x
        have h : Sum.elim (c • x)
            (Sum.elim (0 : Request h d → ℂ) (0 : Coeff h d R → ℂ)) =
            c • Sum.elim x (Sum.elim 0 0) := by
          ext (j | j | j) <;> simp
        unfold vector
        rw [h, Matrix.mulVec_smul]
        funext j
        rcases j with (j | j) | j | j | j | j
        · rfl
        all_goals
          change (0 : ℂ) = _
          exact (smul_zero (M := ℂ) c).symm } :
        (L.α → ℂ) →ₗ[ℂ] (ListIndex S → ℂ))

/-- The part of B₀ contributed by the raw kernel in §19.1. -/
def rawLength (f : Display S) (m : L.α → ℝ) (r η : ℝ) : ℝ :=
  RankTests.gross m (e.kernel f.active) (e.kernel f.dormant) r η

end Presentation

end
end SectionConjecture.LogBound.JointPlan.Centres
