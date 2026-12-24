import SectionConjecture.LogBound.TorusActions.Scale

/-!
# Torus substitution on the pinned polylogarithm wire

Recover the formal polynomial action from the exact matrix in [S],
`Polylogarithm.Shape.twist`, with the normalization in Lemma `lem:affine`.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open OAI.NumberTheory.Transcendence MvPolynomial Matrix
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open PolyAction

variable {A Q : Type} [CommRing A] [Fintype Q] [DecidableEq Q] {d : ℕ}

variable (s : Shape) (χ : Aˣ) (v : s.Q → A)

/-- The change on the entire wire group at the original weight. -/
def wire (x : s.Wire → A) : s.Wire → A :=
  χ.val ^ s.R • ((s.twist χ v).val *ᵥ x)

/-- A coordinate is translated first and then rescaled by its own weight. -/
theorem wire_entry (x : s.Wire → A) (i : s.Wire) :
    wire s χ v x i = χ.val ^ s.idx i * (s.transMat v *ᵥ x) i := by
  change χ.val ^ s.R * ((s.scaleMat (χ⁻¹).val * s.transMat v) *ᵥ x) i = _
  rw [← mulVec_mulVec, Shape.scaleMat, mulVec_diagonal, ← mul_assoc, reverse]

/-- Normalized marking change on the inputs. -/
def input (x : s.In → A) : s.In → A :=
  fun i => χ.val ^ s.level i * (s.inMat v *ᵥ x) i

/-- No output coordinates are needed to read this input change. -/
theorem input_eq (x : s.Wire → A) :
    wire s χ v x ∘ Sum.inr = input s χ v (x ∘ Sum.inr) := by
  funext i
  rw [Function.comp_apply, wire_entry, Shape.idx_inr, Shape.transMat]
  simp [input, fromBlocks_mulVec]

/-- Each scalar wire transforms by the twist for its index alone. -/
theorem scalar (x : s.In → A) (i : s.S) :
    input s χ v x (.inl i) = χ.val ^ s.index i * x (.inl i) := by
  rw [input, s.inMat_mulVec_inl, s.level_inl]

/-- The torus substitution uses the change of roots in the old generator. -/
def toric (a : A) (w : Q → A) : Q → MvPolynomial Q A :=
  fun i => C a * X i - C (w i)

omit [Fintype Q] [DecidableEq Q] in
/-- Translation followed by scaling, in the order used by the pinned twist. -/
theorem substitute (a : A) (w : Q → A) (P : MvPolynomial Q A) :
    aeval (toric a w) P = aeval (stretch a) (translate (-w) P) := by
  have h : aeval (toric a w) = (aeval (stretch a)).comp (translate (-w)) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, translate_X, map_add, aeval_C, aeval_X, Pi.neg_apply,
      map_neg, add_comm, ← sub_eq_add_neg]
    rfl
  rw [h, AlgHom.comp_apply]

/-- The pinned `Shape.twist`, normalized at the original weight, acts by
the formal substitution χL - v and the twist χ^D on the polynomial. -/
theorem polynomial (x : s.In → A) :
    s.inPoly (input s χ v x) =
      χ.val ^ s.D • aeval (toric χ.val (v ∘ s.sel)) (s.inPoly x) := by
  rw [substitute, ← s.inPoly_inMat, Shape.inPoly, Shape.inPoly, stretch_coeffs, ← map_smul]
  refine congrArg fromCoeffs (funext fun j => ?_)
  change χ.val ^ s.level (Sum.inr j) * _ =
    χ.val ^ s.D * (χ.val ^ j.val.degree * _)
  rw [Shape.level_inr, pow_add, mul_assoc]
  rfl

end
end SectionConjecture.LogBound.TorusActions
