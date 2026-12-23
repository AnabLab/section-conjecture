import SectionConjecture.LogBound.Equations.Ambient

/-!
# Ordinary coefficient coordinates for ambient jets

Identify the displacement quotient of Lemma 12.2 (`lem:equations`)
with the array of coefficients of total degree below the cutoff.
The identification works over the algebraic field of a centre and
after passing to any complex embedding.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.JetHeight

open Equations.Jet

noncomputable section

/-- Multi-indices in the ordinary jet of order strictly less than d. -/
abbrev Column (σ : Type) (d : ℕ) := {m : σ →₀ ℕ // m.degree < d}

/-- There are finitely many displacement monomials below the cutoff. -/
theorem finite {σ : Type} [Finite σ] (d : ℕ) : Finite (Column σ d) :=
  (Finsupp.finite_of_degree_lt d).to_subtype

variable {k σ : Type} [Field k] {d : ℕ} [Fintype (Column σ d)]

/-- Polynomial representative with no terms of order at least d. -/
def write : (Column σ d → k) →ₗ[k] MvPolynomial σ k :=
  ∑ i : Column σ d, (monomial i.val).comp (LinearMap.proj i)

/-- All selected coefficients are recovered by reading the representative. -/
theorem read_write (x : Column σ d → k) (i : Column σ d) :
    AddMonoidAlgebra.coeff (write x) i.val = x i := by
  classical
  simp only [write, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    MvPolynomial.coeff_sum, coeff_monomial, Subtype.val_inj]
  simp

/-- Assemble a class in the displacement quotient. -/
def pack : (Column σ d → k) →ₗ[k] Ambient.Space k σ d :=
  (Ambient.proj k σ d).toLinearMap.comp write

/-- Equality in the quotient is equality at every selected index. -/
theorem pack_eq (x : Column σ d → k) (p : MvPolynomial σ k) :
    pack x = Ambient.proj k σ d p ↔ ∀ i, x i = AddMonoidAlgebra.coeff p i.val := by
  change Ideal.Quotient.mk _ (write x) = Ideal.Quotient.mk _ p ↔ _
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_pow_idealOfVars_iff']
  constructor
  · intro h i
    have he := h i.val i.property
    rw [coeff_sub, read_write, sub_eq_zero] at he
    exact he
  · intro h i hi
    rw [coeff_sub, sub_eq_zero]
    exact (read_write x ⟨i, hi⟩).trans (h ⟨i, hi⟩)

/-- The displacement monomials give unique coordinates on the quotient. -/
theorem bijective : Function.Bijective (pack (k := k) (σ := σ) (d := d)) := by
  constructor
  · intro x y h
    funext i
    exact ((pack_eq x (write y)).mp h i).trans (read_write y i)
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ x
    exact ⟨_, (pack_eq (fun i => AddMonoidAlgebra.coeff p i.val) p).mpr (fun _ => rfl)⟩

/-- Read ordinary jet coordinates. -/
def coordinates : Ambient.Space k σ d ≃ₗ[k] (Column σ d → k) :=
  (LinearEquiv.ofBijective _ bijective).symm

/-- The coordinate of a projected polynomial is its actual coefficient. -/
theorem read_proj (p : MvPolynomial σ k) (i : Column σ d) :
    coordinates (Ambient.proj k σ d p) i = AddMonoidAlgebra.coeff p i.val :=
  (pack_eq _ p).mp (coordinates.symm_apply_apply _) i

/-- Dimension of the entire ordinary jet space, before imposing equations. -/
theorem dimension :
    Module.finrank k (Ambient.Space k σ d) = Fintype.card (Column σ d) :=
  (coordinates (k := k) (σ := σ) (d := d)).finrank_eq.trans (Module.finrank_pi _)

end
end SectionConjecture.LogBound.JetHeight
