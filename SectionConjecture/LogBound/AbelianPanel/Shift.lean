import SectionConjecture.LogBound.AbelianPanel.Additive
import SectionConjecture.LogBound.AbelianPanel.Frame

/-!
# Betti shifts read from the logarithm

Between marks over the same point the relative row changes by the rational
coordinates of a period. The panel comparison forces the shift matrix.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems
open AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma shift_eq (P : Panel 2 H (Unit ⊕ ι)) (s t : H.Mark) (e : H.loc s = H.loc t)
    (M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℚ)
    (h : (P.P t).val = M.map (algebraMap ℚ ℂ) * (P.P s).val) :
    (P.shift s t e).val = M := by
  rw [P.P_eq s t e, Units.val_mul] at h
  have he : (P.shift s t e).val.map (algebraMap ℚ ℂ) = M.map (algebraMap ℚ ℂ) := by
    simpa [Matrix.mul_assoc] using congrArg (fun U => U * (P.P s)⁻¹.val) h
  ext i j
  exact (algebraMap ℚ ℂ).injective (congrArg (fun U : Matrix _ _ ℂ => U i j) he)

/-- A logarithm in a rationally marked Lie algebra, expressed in the period basis. -/
theorem betti_shift {G : AGp (Sp H.E)} {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, G.Lie (base H))}
    (hL : ∀ v, G.exp (base H) (L v) = atMark G Y v)
    (b : Basis ι ℂ (G.Lie (base H))) (m : Basis ι ℚ (G.latticeQ (base H)))
    (P : Panel 2 H (Unit ⊕ ι))
    (hP : ∀ v, (P.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => b.repr (L v) j) 0 (Matrix.of fun i j => b.repr (m i) j))
    (s t : H.Mark) (e : H.loc s = H.loc t) :
    let w : G.latticeQ (base H) := ⟨L t - L s, lattice_le_latticeQ (sub_mem_lattice hL s t e)⟩
    (P.shift s t e).val = Matrix.fromBlocks 1 (Matrix.of fun _ j => m.repr w j) 0 1 := by
  intro w
  apply shift_eq P s t e
  let K : Matrix Unit ι ℚ := Matrix.of fun _ j => m.repr w j
  have hk : (Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) K 0 (1 : Matrix ι ι ℚ)).map (algebraMap ℚ ℂ) =
      Matrix.fromBlocks 1 (K.map (algebraMap ℚ ℂ)) 0 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, apply_ite]
  rw [hP s, hP t, hk, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  congr 1
  ext i j
  have hw := congrArg (fun x : G.latticeQ (base H) => b.coord j x) (m.sum_repr w)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, LinearMap.map_smul_of_tower,
    Basis.coord_apply, Rat.smul_def] at hw
  simp only [Matrix.add_apply, Matrix.of_apply, K, Matrix.mul_apply, Matrix.map_apply,
    eq_ratCast]
  rw [hw]
  change _ = _ + b.repr (L t - L s) j
  rw [map_sub, Finsupp.sub_apply, add_sub_cancel]

section PathCoordinates

variable {K : Type} [CommRing K]

/-- Relative homology coordinates for paths *from the moving point to zero*,
as in trperiod §14.1. Our cohomology basis starts with the boundary class
for the opposite orientation, so the first coordinate in its dual is `-t`. -/
def pathRow (t : K) (x : ι → K) : Unit ⊕ ι → K := Sum.elim (fun _ => -t) x

omit [DecidableEq ι] in
/-- Equation `eq:path` in trperiod §14.1. The periods are rows, so homology
acts on the left. With `Ω = 1` this also gives the subtraction of the shift
under a change of logarithm. -/
theorem path_period {P : Matrix (Unit ⊕ ι) (Unit ⊕ ι) K}
    {Ω : Matrix ι ι K} {L : ι → K}
    (hp : P = Matrix.fromBlocks 1 (Matrix.of fun _ j => L j) 0 Ω)
    (t : K) (x : ι → K) :
    pathRow t x ᵥ* P = pathRow t (x ᵥ* Ω - t • L) := by
  rw [hp, vecMul_fromBlocks]
  have h : (pathRow t x ∘ Sum.inl) ᵥ* (Matrix.of fun (_ : Unit) j => L j) = -(t • L) := by
    ext j
    simp [pathRow, vecMul, dotProduct]
  rw [vecMul_one, vecMul_zero, add_zero, h, add_comm, ← sub_eq_add_neg]
  rfl

/-- The vector evaluated in trperiod `eq:relative`. Thus the symmetric
power evaluates a polynomial at the coordinates of `L - v`. -/
theorem relative_coordinates {P : GL (Unit ⊕ ι) K}
    {Ω : GL ι K} {L : ι → K}
    (hp : P.val = Matrix.fromBlocks 1 (Matrix.of fun _ j => L j) 0 Ω.val)
    (v : ι → K) :
    pathRow 1 (-v) ᵥ* P⁻¹.val = pathRow 1 ((L - v) ᵥ* Ω⁻¹.val) := by
  have h := path_period hp 1 ((L - v) ᵥ* Ω⁻¹.val)
  rw [vecMul_vecMul, Units.inv_mul, vecMul_one, one_smul,
    sub_right_comm, sub_self, zero_sub] at h
  rw [← h, vecMul_vecMul, Units.mul_inv, vecMul_one]

end PathCoordinates

end SectionConjecture.LogBound.AbelianPanel
