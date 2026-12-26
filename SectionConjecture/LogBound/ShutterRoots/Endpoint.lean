import SectionConjecture.LogBound.ShutterRoots.Marking

/-!
# One marking at the scalar junction

Proof-OrdinaryRun §§1, 3 and Proof-ScalarJunction. Preserve the
point roots and evaluate all stationary letters in one embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ShutterRoots.Marking

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters VolumeComparison Puiseux
open Coding.OutputJets ShutterMonomials
open scoped Classical
open Groups TorusActions
open ShutterMonomials

variable {K : Type} [Field K] [CharZero K] {N D : ℕ} [NeZero N] {g : EncodingParameters}
  {β θ : K} (a : Marking N D g β θ) (hβ : β ≠ 0) (σ : K →+* ℂ) {V : FI}

omit [NeZero N] in
theorem crown_positive (g : EncodingParameters) : 0 < g.H :=
  pow_pos (Nat.factorial_pos _) _

include hβ in
theorem nonzero : ∀ i, a.X i ≠ 0 := by
  intro i
  suffices a.X i ^ N ≠ 0 from fun h => this (by rw [h, zero_pow (NeZero.ne N)])
  fin_cases i
  · exact a.roots.basis.symm ▸ hβ
  · exact a.roots.binary.trans_ne two_ne_zero
  · exact right_ne_zero_of_mul (a.roots.denominator.trans_ne one_ne_zero)
  · exact a.roots.factorial.trans_ne (Nat.cast_ne_zero.mpr (crown_positive g).ne')

/-- Stationary roots, carried along the specified embedding. -/
def constants (i : Fin 4) : ℂˣ :=
  Units.mk0 _ ((map_ne_zero_iff σ σ.injective).mpr (a.nonzero hβ i))

/-- The root chosen once for the two distinct letters at value two. -/
theorem two : (a.constants hβ σ 1 : ℂ) ^ N = 2 := by
  change σ (a.X 1) ^ N = 2
  rw [← map_pow, a.roots.binary, map_ofNat]

variable (x : V.α → ℂˣ) (u t : ℂˣ)

/-- The point roots, including displaced entries, are carried along
unchanged at the join. -/
def letters : output V → ℂˣ :=
  Sum.elim (Sum.elim x (fun _ => a.constants hβ σ 0))
    ![t, a.constants hβ σ 1, u, a.constants hβ σ 2, a.constants hβ σ 1, a.constants hβ σ 3]

/-- Values at the end of the ordinary transport. -/
def values (j : output V) : ℂˣ := a.letters hβ σ x u t j ^ N

/-- Marking at the common end of the ramp and start of the shutter. -/
def endpoint : TorusActions.Endpoint N (a.values hβ σ x u t) where
  ζ := Units.mk0 _ ((map_ne_zero_iff σ σ.injective).mpr (a.primitive.ne_zero (NeZero.ne N)))
  primitive := IsPrimitiveRoot.coe_units_iff.mp (a.primitive.map_of_injective σ.injective)
  r := a.letters hβ σ x u t
  power _ := rfl

theorem fixed_letter (i : Fin 4) :
    (a.endpoint hβ σ x u t).r (ShutterMonomials.fixed V i) = a.constants hβ σ i := by
  fin_cases i <;> rfl

theorem point (i : V.α) : (a.endpoint hβ σ x u t).r (.inl (.inl i)) = x i := rfl

theorem basis : (a.values hβ σ x u t (.inl (.inr ())) : ℂ) = σ β := by
  change ((a.constants hβ σ 0 ^ N : ℂˣ) : ℂ) = _
  rw [Units.val_pow_eq_pow_val]
  change σ (a.X 0) ^ N = _
  rw [← map_pow, a.roots.basis]

theorem shutter : (a.values hβ σ x u t (.inr 4) : ℂ) = 2 := by
  change ((a.constants hβ σ 1 ^ N : ℂˣ) : ℂ) = _
  rw [Units.val_pow_eq_pow_val]
  exact a.two hβ σ

/-- The physical coordinates satisfy all four normalization identities
required for the shared scalar operations. -/
theorem base : Base D g.H (V := V) (fun j => (a.values hβ σ x u t j : ℂ)) := by
  constructor
  · exact a.shutter hβ σ x u t
  · exact Units.ne_zero _
  · change (D : ℂ) * ((a.constants hβ σ 2 ^ N : ℂˣ) : ℂ) = 1
    rw [Units.val_pow_eq_pow_val]
    change (D : ℂ) * (σ (a.X 2)) ^ N = 1
    rw [← map_pow, ← map_natCast σ, ← map_mul, a.roots.denominator, map_one]
  · change ((a.constants hβ σ 3 ^ N : ℂˣ) : ℂ) = _
    rw [Units.val_pow_eq_pow_val]
    change σ (a.X 3) ^ N = _
    rw [← map_pow, a.roots.factorial, map_natCast]
  · exact crown_positive g

/-- Moving the ramp alone keeps every other marked root fixed. -/
theorem stationary (u' : ℂˣ) (i : output V) (hi : i ≠ .inr 2) :
    (a.endpoint hβ σ x u t).r i = (a.endpoint hβ σ x u' t).r i := by
  rcases i with j | j
  · rfl
  · fin_cases j
    · rfl
    · rfl
    · exact (hi rfl).elim
    · rfl
    · rfl
    · rfl

end
end SectionConjecture.LogBound.ShutterRoots.Marking
