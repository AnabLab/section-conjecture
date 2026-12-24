import SectionConjecture.LogBound.TorusActions.Cocycle

/-!
# Choose and specialize the torus roots

Relative torus markings in §20, Addendum `prop:L202`.
The same roots may be transported through every realization of their field.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open PathCoordinates Marking

variable {K : Type} [Field K] {h n : ℕ} {Q : Type} {y : Q → Kˣ}

namespace Endpoint

variable [NeZero n]

/-- Fix the generator and choose all variable roots before making
any relative comparison. -/
theorem choose [IsAlgClosed K] (y : Q → Kˣ) {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ n) :
    ∃ a : Endpoint n y, a.ζ = ζ := by
  have h (i : Q) : ∃ r : Kˣ, r ^ n = y i := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (y i).val (NeZero.pos n)
    have hn : u ≠ 0 := fun e => (y i).ne_zero (by rw [← hu, e, zero_pow (NeZero.ne n)])
    exact ⟨Units.mk0 u hn, Units.ext (by simpa using hu)⟩
  choose r hr using h
  exact ⟨⟨ζ, hζ, r, hr⟩, rfl⟩

/-- Changing the receiving field transports all marked coordinates
and their generator simultaneously. -/
def image {L : Type} [Field L] (f : K →+* L) (a : Endpoint n y) :
    Endpoint n (Units.map f.toMonoidHom ∘ y) where
  ζ := Units.map f.toMonoidHom a.ζ
  primitive := IsPrimitiveRoot.coe_units_iff.mp
    ((IsPrimitiveRoot.coe_units_iff.mpr a.primitive).map_of_injective f.injective)
  r := Units.map f.toMonoidHom ∘ a.r
  power i := by rw [Function.comp_apply, ← map_pow, a.power]; rfl

variable {L : Type} [Field L] (f : K →+* L) (a b : Endpoint n y)

/-- The relative generator in a realization is unchanged. -/
theorem image_ratio : (image f a).ratio (image f b) = a.ratio b := by
  refine Units.ext ((image f a).faithful ?_)
  rw [← generator]
  change Units.map f.toMonoidHom b.ζ =
    (Units.map f.toMonoidHom a.ζ) ^ (a.ratio b).val.val
  rw [a.generator b, map_pow]

/-- One choice of the relative exponents works over both fields. -/
theorem image_offsets : (image f a).offsets (image f b) = a.offsets b := by
  funext i
  apply (image f a).faithful
  apply mul_left_cancel (a := (image f a).r i)
  rw [← root]
  change Units.map f.toMonoidHom (b.r i) =
    Units.map f.toMonoidHom (a.r i) * (Units.map f.toMonoidHom a.ζ) ^ (a.offsets b i).val
  rw [a.root b, map_mul, map_pow]

end Endpoint

end
end SectionConjecture.LogBound.TorusActions
