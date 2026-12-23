import SectionConjecture.LogBound.Radii.Double
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Coordinate double covers in one elementary abelian layer

Lemma C.1 (`lem:onedisk`). The torsor here is already over a whole
closed disk, after gluing across zero. We use the torsor isomorphism
after base change along the cover itself. Neither connectedness of
the cover nor a choice of a component is required.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

/-- One elementary abelian layer, in a basis chosen at this layer. -/
abbrev Binary (n : ℕ) := Fin n → Multiplicative (ZMod 2)

/-- The finite étale cover becomes the trivial torsor over itself. -/
def Torsor (σ : Binary n →* (B ≃ₐ[A] B)) : Prop :=
  ∃ e : (B ⊗[A] B) ≃ₐ[A] (Binary n → B), ∀ x y g,
    e (x ⊗ₜ[A] y) g = x * σ g y

/-- The subalgebra fixed by the kernel of a coordinate character. -/
def factor (σ : Binary n →* (B ≃ₐ[A] B)) (i : Fin n) : Subalgebra A B where
  carrier := {b | ∀ g, g i = 1 → σ g b = b}
  add_mem' := fun hx hy g hg => by rw [map_add, hx g hg, hy g hg]
  mul_mem' := fun hx hy g hg => by rw [map_mul, hx g hg, hy g hg]
  algebraMap_mem' := fun a g _ => (σ g).commutes a

/-- A finite free étale double cover, with no irreducibility requirement. -/
def Double (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  Module.Finite A B ∧ Module.Free A B ∧ Algebra.Etale A B ∧ Module.finrank A B = 2

/-- The affine cover is the fibre product over the base of the specified
coordinate covers. A section is determined by its restrictions. -/
def IsProduct (Q : Fin n → Subalgebra A B) : Prop :=
  ∀ (S : Type) [CommRing S] (r : A →+* S) (t : ∀ i, Q i →+* S),
    (∀ i, Over r (t i)) →
    ∃! g : B →+* S, Over r g ∧ ∀ i (b : Q i), g b.val = t i b

end
end SectionConjecture.LogBound.Radii
