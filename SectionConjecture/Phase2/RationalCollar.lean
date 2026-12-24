import SectionConjecture.Phase2.CollarSplit

/-!
# Splitting on closed collars with rational endpoints

In §4 of *The p-adic section conjecture* the interval for the valuation
of the parameter can have width less than one. A power of the parameter
allows integral endpoints in the rescaled interval.
-/

namespace SectionConjecture.Phase2

open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- For the collars in §4 (`prop:first-stage`), functions regular over the
punctured line for `t ^ r` are regular over the punctured line for `t`. -/
theorem collarRing_pow_le (D : IntermediateField K₀ (Ω F)) (t : K₀) (r : ℕ) :
    collarRing D (t ^ r) ≤ collarRing D t := by
  intro x hx
  refine ⟨hx.1, fun P V hPV ht ↦ hx.2 P V hPV ?_⟩
  rw [IntermediateField.coe_pow, map_pow, ht, one_pow]

/-- Restriction on the collar of §4 (`prop:first-stage`) takes the coordinate
for `t ^ r` to the `r`-th power of the original coordinate. -/
theorem inclusion_collarUnit_pow (D : IntermediateField K₀ (Ω F)) (t : K₀) (ht : t ≠ 0)
    (r : ℕ) :
    Subring.inclusion (collarRing_pow_le D t r)
      (collarUnit D (t ^ r) (pow_ne_zero r ht) : collarRing D (t ^ r)) =
        (collarUnit D t ht : collarRing D t) ^ r :=
  rfl

/-- Splitting on the closed collar of rational depths `[a/r, b/r]` used in
§4 (`prop:first-stage`). The bounds test the value of `t` raised to the
denominator, while the local equations of §3 (`lem:local-normal-form`)
use the coordinate `t` itself. -/
def SplitsOnRationalCollar (p : ℕ) (W : ValuationSubring (Ω F)) (D : IntermediateField K₀ (Ω F))
    (t : K₀) (N : ℕ) {s : ℕ} (e : Fin s → ℕ) : Prop :=
  ∃ ht : t ≠ 0, ∃ r : ℕ, 0 < r ∧
    ∃ a b : ℕ, r * N ≤ a ∧ a < b ∧
      ∀ (C A : Type) [Field C] [CharZero C] [IsAlgClosed C]
        [NormedCommRing A] [CompleteSpace A] [Algebra C A] (f : collarRing D t →+* A),
        (∀ (x : collarRing D t) (n : ℕ),
          (∀ V : ValuationSubring (Ω F), IsCoatom V →
            (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
            V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
            V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
            V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n) →
          ‖f x‖ ≤ (1 / (p : ℝ)) ^ n) →
        Nonempty ((∀ i, AdjoinRoot ((X : A[X]) ^ e i -
            Polynomial.C (f (collarUnit D t ht : collarRing D t)))) ≃ₐ[A]
              ((Σ i, rootsOfUnity (e i) C) → A))

/-- The root estimates for `t ^ (ℓ * j + 1)` in §4 (`prop:first-stage`) split
the full overlap algebra of §3 (`prop:patching`) on a rational collar for `t`
whenever the local indices divide `ℓ`. -/
theorem HasCollarRoot.exists_rational_split {p ℓ j N s : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (h : HasCollarRoot p W D (t ^ (ℓ * j + 1)) ℓ ((ℓ * j + 1) * N))
    (ht : t ≠ 0) (hℓ : 0 < ℓ) (e : Fin s → ℕ) (he : ∀ i, 0 < e i) (hd : ∀ i, e i ∣ ℓ) :
    SplitsOnRationalCollar p W D t N e := by
  obtain ⟨a, b, ha, hb, hs⟩ := h.exists_unit_on_collar (pow_ne_zero _ ht) hℓ
  let r := ℓ * j + 1
  refine ⟨ht, r, Nat.succ_pos _, a, b, ha, hb, ?_⟩
  intro C A _ _ _ _ _ _ f hnorm
  let ι := Subring.inclusion (collarRing_pow_le D t r)
  obtain ⟨q, hq⟩ := hs A (f.comp ι) (by
    intro x n hx
    refine hnorm (ι x) n fun V hV hc h₁ h₂ ↦ ?_
    have hv := hx V hV hc
    rw [IntermediateField.coe_pow, map_pow] at hv
    exact hv h₁ h₂)
  rw [RingHom.comp_apply, inclusion_collarUnit_pow D t ht r, map_pow] at hq
  let u : Aˣ := Units.map f.toMonoidHom (collarUnit D t ht)
  have hqu : q ^ ℓ = u ^ (ℓ * j + 1) := Units.ext hq
  have hroot : (q / u ^ j) ^ ℓ = u := by
    rw [div_pow, div_eq_iff_eq_mul, hqu, pow_succ', ← pow_mul, mul_comm j ℓ]
  exact ⟨collarSplitProduct (q / u ^ j) u e he hd (congrArg Units.val hroot)⟩

end SectionConjecture.Phase2
