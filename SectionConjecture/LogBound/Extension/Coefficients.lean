import SectionConjecture.LogBound.Extension.Cauchy

/-!
# Finite coefficients for the factorial sequence

In §10 the base k may be an algebraic closure of ℚ inside L, while
the field F over which local completeness is used can be ℚₚ. One
cannot assume k embeds in a finite extension of F. Only finitely many
coefficients from k occur in the two local addition formulas.
-/

open Filter Topology SAV
open scoped TensorProduct Classical

namespace SectionConjecture.LogBound.Vertical

open AV AV.Local

noncomputable section

namespace Coefficients

variable (F : Type) [Field F] {k : Type} [Field k] {L : Type} [NormedField L]
  [Algebra F L] [Algebra k L] {R : Type} [CommRing R] [Algebra k R] {s : Finset R}

/-- The finite coefficient field once the indicated constants are
adjoined. Its degree is finite when L/F is algebraic. -/
abbrev field (S : Finset L) := IntermediateField.adjoin F (S : Set L)

/-- A prescribed constant can always be included. -/
theorem eventually_mem (a : L) : ∀ᶠ S : Finset L in atTop, a ∈ field F S :=
  (eventually_ge_atTop ({a} : Finset L)).mono fun _ h =>
    IntermediateField.subset_adjoin F _ (Finset.singleton_subset_iff.mp h)

/-- An affine chart evaluation defined on the chosen generators. -/
def Defined (s : Finset R) (S : Finset L) (x : R →ₐ[k] L) :=
  ∀ a ∈ s, x a ∈ field F S

/-- A fixed regular function involves only finitely many scalar
coefficients in a presentation in the generators. -/
theorem regular (hs : Algebra.adjoin k (s : Set R) = ⊤) (a : R) :
    ∀ᶠ S : Finset L in atTop, ∀ x : R →ₐ[k] L, Defined F s S x → x a ∈ field F S := by
  have ha : a ∈ Algebra.adjoin k (s : Set R) := by simp [hs]
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact .of_forall fun _ _ hx => hx _ h
  | algebraMap r =>
    filter_upwards [eventually_mem F (algebraMap k L r)] with S h x _
    rwa [AlgHom.commutes]
  | add a b _ _ h h' =>
    filter_upwards [h, h'] with S h₁ h₂ x hx
    rw [map_add]
    exact (field F S).add_mem (h₁ _ hx) (h₂ _ hx)
  | mul a b _ _ h h' =>
    filter_upwards [h, h'] with S h₁ h₂ x hx
    rw [map_mul]
    exact (field F S).mul_mem (h₁ _ hx) (h₂ _ hx)

/-- The coefficients of a regular function of two arguments, with
the choice of constants independent of the arguments. -/
theorem product (hs : Algebra.adjoin k (s : Set R) = ⊤) (a : R ⊗[k] R) :
    ∀ᶠ S : Finset L in atTop, ∀ x y : R →ₐ[k] L,
      Defined F s S x → Defined F s S y → pair x y a ∈ field F S := by
  induction a using TensorProduct.inductionOn with
  | tmul a b =>
    filter_upwards [regular F hs a, regular F hs b] with S ha hb x y hx hy
    rw [pair_tmul]
    exact (field F S).mul_mem (ha x hx) (hb y hy)
  | add a b h h' =>
    filter_upwards [h, h'] with S h₁ h₂ x y hx hy
    rw [map_add]
    exact (field F S).add_mem (h₁ x y hx hy) (h₂ x y hx hy)

end Coefficients

open Coefficients

variable (F : Type) [Field F] {k : Type} [Field k] {L : Type} [NormedField L]
  [Algebra F L] [Algebra k L] {G : AbVar k} {O : OriginChart G} {s : Finset O.R}
  {B : Type} [AddCommGroup B] {π : B →+ G.Point L} {f : B → L}

/-- One finite coefficient list works simultaneously for the
abelian addition formula and the vertical cocycle. -/
theorem Coordinate.closed_add (w : Coordinate O π f) (A : Addition O L)
    (hs : Algebra.adjoin k (s : Set O.R) = ⊤) :
    ∀ᶠ S : Finset L in atTop, ∀ (Y Z : B) (x y : O.R →ₐ[k] L),
      O.toChart.point x = π Y → O.toChart.point y = π Z →
      pair x y A.den ≠ 0 → pair x y w.den ≠ 0 →
      Defined F s S x → Defined F s S y → f Y ∈ field F S → f Z ∈ field F S →
      Defined F s S (A.get (pair x y)) ∧ f (Y + Z) ∈ field F S := by
  choose v n hv using A.repr
  have he : ∀ᶠ S : Finset L in atTop, ∀ a ∈ s, ∀ x y : O.R →ₐ[k] L,
      Defined F s S x → Defined F s S y → pair x y (v a) ∈ field F S :=
    (eventually_all_finset s).mpr fun a _ => product F hs (v a)
  filter_upwards [he, product F hs A.den, product F hs w.den, product F hs w.num]
    with S hva ha hd hn Y Z x y hY hZ hA hw hx hy hfy hfz
  constructor
  · intro a has
    rw [hv a _ hA]
    exact (field F S).div_mem (hva a has x y hx hy) (pow_mem (ha x y hx hy) (n a))
  · have h := (field F S).div_mem (hn x y hx hy) (hd x y hx hy)
    rw [w.defect Y Z x y hY hZ hw, mul_div_cancel_left₀ _ hw] at h
    simpa only [sub_add_cancel] using
      (field F S).add_mem ((field F S).add_mem h hfz) hfy

end
end SectionConjecture.LogBound.Vertical
