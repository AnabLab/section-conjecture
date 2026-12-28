import SectionConjecture.LogBound.SeedEstimates.PlanGraph
import SectionConjecture.LogBound.SeedEstimates.TurnFrames

/-!
# Write an ordinary arrow in the two issued lattices

Trmark 298–318, 372–378. The matrix in the integral frames is
cleared once. This includes the final cold arrow, whose target
frame is prescribed by the marked lattice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds DigitWindows
open Grid Motion

variable {R P : Type} [CommRing R] {φ : P → R →+* ℂ} {i j : FI}
    {U : P → PointComparison i} {V : P → PointComparison j}

namespace Arrow

/-- Only the Betti coordinates are changed. -/
def framed (f : Arrow R i j) (g : GL i.α ℚ) (h : GL j.α ℚ) : Arrow R i j :=
  ⟨f.dr, h.val * f.betti * g⁻¹.val⟩

local notation "up₂" => algebraMap ℤ_[2] ℚ_[2]
local notation "rat₂" => algebraMap ℚ ℚ_[2]
local notation "iz" => Int.castRingHom ℤ_[2]

variable {f : Arrow R i j}
    (g : GL i.α ℚ) (h : GL j.α ℚ)

/-- The same fixed Betti matrix commutes with the two marked turns. -/
theorem framed_turn (q : P) (n : ℤ)
    {x : GL i.α ℤ_[2]} {y : GL j.α ℤ_[2]}
    (hx : liftTurn x = read (frame g) ((U q).move n))
    (hy : liftTurn y = read (frame h) ((V q).move n)) (hf : f.agrees φ U V) :
    (f.framed g h).betti.map rat₂ * (liftTurn x).val =
      (liftTurn y).val * (f.framed g h).betti.map rat₂ := by
  have eq := read_square (turn_square hf q n) (frame g) (frame h)
  rw [← hx, ← hy] at eq
  have same : (f.framed g h).betti.map rat₂ =
      (frame h).val * f.betti.map rat₂ * (frame g)⁻¹.val := by
    rw [Motion.frame, Motion.frame, ← map_inv]
    change (h.val * f.betti * g⁻¹.val).map rat₂ = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [← same] at eq
  exact eq

/-- Keep the very same integer numerator under transport at the two ends. -/
theorem cleared_turn (q : P) (n : ℤ)
    {x : GL i.α ℤ_[2]} {y : GL j.α ℤ_[2]}
    (hx : liftTurn x = read (frame g) ((U q).move n))
    (hy : liftTurn y = read (frame h) ((V q).move n)) (hf : f.agrees φ U V) :
    let C := (f.framed g h).cleared.val.map iz
    C * x.val = y.val * C := by
  intro C
  have eq := framed_turn g h q n hx hy hf
  obtain ⟨d, _, clear⟩ := (f.framed g h).cleared.property
  have cast : C.map up₂ = d • (f.framed g h).betti.map rat₂ := by
    ext a b
    have z := congrArg rat₂ (congrFun (congrFun clear a) b)
    simp only [C, Matrix.map_apply, Matrix.smul_apply, Int.coe_castRingHom,
      map_intCast, map_nsmul] at z ⊢
    exact z
  apply Matrix.map_injective (IsFractionRing.injective ℤ_[2] ℚ_[2])
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, cast, Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg (fun z => d • z) eq

/-- The equality is on the label groups at the requested band. -/
theorem band_turn (q : P) (n : ℤ)
    {x : GL i.α ℤ_[2]} {y : GL j.α ℤ_[2]}
    (hx : liftTurn x = read (frame g) ((U q).move n))
    (hy : liftTurn y = read (frame h) ((V q).move n)) (hf : f.agrees φ U V) (K : Region) :
    let F := copZ K (f.framed g h).cleared.val
    F.comp (copP K x.val) = (copP K y.val).comp F := by
  dsimp only
  rw [← copP_int, ← Band.copP_mul, ← Band.copP_mul]
  apply congrArg (copP K)
  exact cleared_turn g h q n hx hy hf

end Arrow
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
