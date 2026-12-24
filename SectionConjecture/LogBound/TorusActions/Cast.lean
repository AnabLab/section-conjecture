import SectionConjecture.LogBound.TorusActions.Pin
import SectionConjecture.LogBound.TorusActions.Change

/-!
# One torus action on the scalar and path sides

Addendum to §20, Proposition `prop:L202` (2). Work with an arbitrary
ordering and arbitrary choice of the coordinates routed to the scalar inputs.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open OAI.NumberTheory.Transcendence MvPolynomial Matrix
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open PolyAction

open PathCoordinates Marking

variable {K : Type} [Field K] {h n : ℕ} [NeZero n] {ζ η : Kˣ}
  (s : Shape) (e : s.Y ≃ Fin h) (χ : (ZMod n)ˣ) (v : s.Q → ZMod n)

/-- The exponents of the coordinate roots in path order. -/
def differences : Records h n := v ∘ s.sel ∘ e.symm

/-- Read the coefficients of a scalar input in the variable
order of the path fibre, as a formal polynomial. -/
def read (x : s.Pin → ZMod n) : MvPolynomial (Fin h) (ZMod n) :=
  rename e (fromCoeffs x)

omit [NeZero n] in
/-- Reordering the variables does not identify distinct coefficient lists. -/
theorem read_injective : Function.Injective (read (n := n) s e) := by
  intro x y hxy
  have he := (rename_injective (R := ZMod n) e e.injective) hxy
  simpa only [coeffVec_fromCoeffs] using congrArg (coeffVec s.d) he

omit [NeZero n] in
/-- The two charts use exactly the same variables even when
the selected scalar coordinates have repeats. -/
theorem reorder (P : MvPolynomial s.Y (ZMod n)) :
    rename e (aeval (toric χ.val (v ∘ s.sel)) P) =
      aeval (toric χ.val (differences s e v)) (rename e P) := by
  have he : (rename e).comp (aeval (toric χ.val (v ∘ s.sel))) =
      (aeval (toric χ.val (differences s e v))).comp (rename e) := by
    apply algHom_ext
    intro i
    simp [toric, differences]
  exact DFunLike.congr_fun he P

/-- Addendum, Proposition `prop:L202` (2). Take the actual division
roots in the two torus charts. Their common Tate generator changes by χ.
Both copies of the coefficient list undergo the path substitution. -/
theorem comparison (hζ : IsPrimitiveRoot ζ n) (hη : IsPrimitiveRoot η n)
    (hχ : η = ζ ^ χ.val.val)
    {y r r' : Points h K} (hr : n • r = y) (hr' : n • r' = y)
    (hv : ∀ i, (r' i).toMul = (r i).toMul * ζ ^ (differences s e v i).val)
    (x : s.Pin → ZMod n) :
    read s e (action s χ v x) =
      χ.val ^ s.D • aeval ((marking hζ r hr).coords (marking hη r' hr')) (read s e x) := by
  change read s e (pin s χ v x) = _
  rw [read, formula, map_smul, reorder, coords hζ hη χ hχ hr hr' (differences s e v) hv]
  rfl

end
end SectionConjecture.LogBound.TorusActions
