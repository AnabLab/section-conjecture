import OAI.NumberTheory.ShaAV.Pow.InfKernel
import SectionConjecture.LogBound.Division.Dual
import SectionConjecture.LogBound.Extension.Regular

/-!
# The tangent kernel of multiplication by an integer

For Lemma 12.2, the first coordinate of (12.6) (`eq:pull`),
apply OpenAI/math's `SAV.Infinitesimal.divide_kernel` to the
reduction homomorphism of the dual numbers.
-/

open SAV TrivSqZeroExt

namespace SectionConjecture.LogBound.Division

open AV Vertical.Family

noncomputable section

namespace Infinitesimal

variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : AbVar k}

/-- Two points over any ring in the same chart have the same
coordinates if their images in the group agree. -/
theorem injective {R : Type} [CommRing R] [Algebra k R] (O : OriginChart G)
    {f g : O.R →ₐ[k] R} (h : G.map f (chartPoint O) = G.map g (chartPoint O)) : f = g :=
  specMap_patch_injective O.inclusion (congrArg Additive.toMul h)

/-- Constant term of a dual number. -/
abbrev base (k K : Type) [Field k] [Field K] [Algebra k K] := fstHom k K K

theorem square : RingHom.ker (base k K) ^ 2 = ⊥ := by
  rw [sq]
  apply bot_unique
  apply Ideal.mul_le.mpr
  intro r hr s hs
  have hr' : r = inr r.snd := TrivSqZeroExt.ext hr rfl
  have hs' : s = inr s.snd := TrivSqZeroExt.ext hs rfl
  rw [hr', hs', inr_mul_inr]
  exact Ideal.zero_mem _

/-- Tangent injectivity of multiplication at every base point. -/
theorem cancel [CharZero K] {D : ℕ} (hd : (D : K) ≠ 0) {P Q : G.Point (Dual K)}
    (hp : G.map (base k K) P = G.map (base k K) Q)
    (he : D • P = D • Q) : P = Q := by
  have : CharZero k := (algebraMap k K).charZero
  have hD : 0 < D := Nat.pos_of_ne_zero (fun h => hd (by rw [h, Nat.cast_zero]))
  have hs : Function.Surjective (base k K) := fun x => ⟨inl x, rfl⟩
  have hx : G.map (base k K) (P - Q) = 0 := by rw [map_sub, hp, sub_self]
  exact sub_eq_zero.mp ((SAV.Infinitesimal.divide_kernel G (base k K) hs square hD _
    hx).2 (by rw [smul_sub, he, sub_self]))

end Infinitesimal

end
end SectionConjecture.LogBound.Division
