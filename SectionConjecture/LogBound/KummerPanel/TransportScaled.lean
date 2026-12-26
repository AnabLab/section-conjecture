import SectionConjecture.LogBound.KummerPanel.SectorComparison

/-!
# Reading transport at the original precision

Once the lattice index j is fixed, compare frames at precision j+b.
Equality there on the integral matrices gives the prescribed transport
at precision b on the output coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Matrix LaurentSeries

variable {n : Type} [Fintype n]

theorem map_quotient (b : ℕ) (N X : Matrix n n ℤ_[2]) :
    PadicInt.toZModPow b ∘ quotient N X =
      quotient (N.map (PadicInt.toZModPow b)) (X.map (PadicInt.toZModPow b)) := by
  let f : ℤ_[2] →+* ZMod (2 ^ b) := PadicInt.toZModPow b
  have ht (A : Matrix n n ℤ_[2]) : f (trace A) = trace (A.map f) := by simp [trace]
  funext i
  change f _ = quotient (N.map f) (X.map f) i
  fin_cases i <;> simp [quotient, ht, Matrix.map_mul]

attribute [local instance] hall_smooth

variable {H : Hall} {B : Type} [CommRing B] [DecidableEq n]
  {D : Tab H.A} {f : B →+* D.L} {E : Tab H.A} {g : B →+* E.L}
  {y : H.Aˣ} {z : C(H.Mark, ℂ)} {φ : B →+* ℂ⸨X⸩}
  {b j : ℕ} {N : Matrix n n ℤ_[2]}

local notation "π₀" => PadicInt.toZModPow (p := 2) (j + b)

/-- The two full frames give the stated Kummer transport on the
unscaled coordinates even when the nilpotent has even entries. -/
theorem Panel.transport_scaled
    {hn : N.map π₀ * N.map π₀ = 0} {F : Torsor B (GL n (ZMod (2 ^ (j+b))))}
    {a : CuspFrame φ F (rotation hn 1)} (p : Panel hn F a D f E g y z)
    {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t))
    {X Y : Matrix n n ℤ_[2]} {v w : Fin 2 → ℤ_[2]}
    (hx : quotient N X = (2 ^ j : ℤ_[2]) • v)
    (hy : quotient N Y = (2 ^ j : ℤ_[2]) • w)
    (h : Y.map π₀ = (motion r (fibreTorsor E g F p.second) p.v).val * X.map π₀ *
      ((motion r (fibreTorsor D f F p.first) p.u)⁻¹).val) :
    PadicInt.toZModPow b ∘ w =
      ((intTr (y := y) (z := z) s t r).val.map (PadicInt.toZModPow b)) *ᵥ
        (PadicInt.toZModPow b ∘ v) := by
  let M := (intTr (y := y) (z := z) s t r).val
  have eq : π₀ ∘ quotient N Y = π₀ ∘ (M *ᵥ quotient N X) := by
    rw [map_quotient, h, p.transport, ← map_quotient]
    exact funext fun i => (RingHom.map_mulVec π₀ M _ i).symm
  rw [hx, hy, Matrix.mulVec_smul] at eq
  funext i
  rw [← RingHom.map_mulVec, Function.comp_apply, ← scaled_eq_iff b j]
  exact congrFun eq i

end SectionConjecture.LogBound.KummerPanel
