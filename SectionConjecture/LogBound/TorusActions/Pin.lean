import SectionConjecture.LogBound.TorusActions.Twist

/-!
# The marked polynomial input, free of the other coordinates

Restrict the normalized change to the D block in §20, with every
scalar and every output entry allowed to vary.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open OAI.NumberTheory.Transcendence MvPolynomial Matrix
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open PolyAction

variable {A Q : Type} [CommRing A] [Fintype Q] [DecidableEq Q] {d : ℕ}

variable (s : Shape) (χ : Aˣ) (v : s.Q → A)


/-- The full normalized wire change is surjective, with the inverse
taken in the pinned general linear group. -/
theorem onto : Function.Surjective (wire s χ v) := by
  intro z
  let g := s.twist χ v
  refine ⟨g.inv *ᵥ (((χ ^ s.R)⁻¹).val • z), ?_⟩
  change χ.val ^ s.R • (g.val *ᵥ (g.inv *ᵥ _)) = z
  rw [mulVec_mulVec, g.val_inv, one_mulVec, smul_smul, ← Units.val_pow_eq_pow_val,
    Units.mul_inv, one_smul]

/-- Project to the polynomial input coordinates, excluding all the
scalar wires and all the outputs. -/
def pin (x : s.Pin → A) : s.Pin → A := fun i =>
  χ.val ^ (s.D + i.val.degree) * (center s.d (v ∘ s.sel) *ᵥ x) i

/-- This projection is equivariant for the actual change on the
whole wire. In particular the other coordinates are unrestricted. -/
theorem project (x : s.Wire → A) :
    wire s χ v x ∘ Sum.inr ∘ Sum.inr = pin s χ v (x ∘ Sum.inr ∘ Sum.inr) := by
  rw [← Function.comp_assoc, input_eq]
  funext i
  simp [input, pin, Shape.inMat, fromBlocks_mulVec, Function.comp_def]

/-- All polynomial coefficients in the target frame are attained. -/
theorem full : Function.Surjective (pin s χ v) := by
  intro z
  obtain ⟨x, hx⟩ := onto s χ v (Sum.elim 0 (Sum.elim 0 z))
  exact ⟨_, (project s χ v x).symm.trans (by rw [hx]; rfl)⟩

/-- The action on the polynomial input as an automorphism, with the
Tate normalization of the path side. -/
def action [Finite A] : AddAut (s.Pin → A) :=
  AddEquiv.ofBijective
    ({ toFun := pin s χ v
       map_zero' := by ext; simp [pin]
       map_add' := fun x y => by ext; simp [pin, mulVec_add, mul_add] } : (s.Pin → A) →+ (s.Pin → A))
    ⟨Finite.injective_iff_surjective.mpr (full s χ v), full s χ v⟩

/-- Action on the formal polynomial without reference to other inputs. -/
theorem formula (x : s.Pin → A) :
    fromCoeffs (pin s χ v x) =
      χ.val ^ s.D • aeval (toric χ.val (v ∘ s.sel)) (fromCoeffs x) := by
  let z : s.Wire → A := Sum.elim 0 (Sum.elim 0 x)
  change fromCoeffs (pin s χ v (z ∘ Sum.inr ∘ Sum.inr)) = _
  rw [← project, ← Function.comp_assoc, input_eq]
  exact polynomial s χ v (z ∘ Sum.inr)

end
end SectionConjecture.LogBound.TorusActions
