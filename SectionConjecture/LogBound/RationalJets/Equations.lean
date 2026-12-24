import SectionConjecture.LogBound.Division.Realize

/-!
# Extra endpoint coordinates as independent variables

Lemma 12.2 (`lem:equations`), final uniformity argument. Each coordinate is a fixed rational expression at the division point.
-/

namespace SectionConjecture.LogBound.RationalJets

noncomputable section

open MvPolynomial Module
open Equations.Jet Equations.Jet.Ambient Division.Evaluation

variable {σ τ κ ρ : Type} {i R : ℕ}
variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- The numerators and denominators are fixed independently
of the number of doublings. Distinct labels can carry the same
rational function. -/
structure Data (k σ τ : Type) [Field k] where
  num : τ → MvPolynomial σ k
  den : τ → MvPolynomial σ k

namespace Data

variable (P : Data k σ τ) (f : κ → MvPolynomial σ k)

/-- Polynomial equations on the original variables and the added
independent coordinates. No denominator is cleared through the
iteration of the doubling formula. -/
def graph : κ ⊕ τ → MvPolynomial (σ ⊕ τ) k :=
  Sum.elim (fun a => rename Sum.inl (f a))
    fun j => rename Sum.inl (P.den j) * X (Sum.inr j) - rename Sum.inl (P.num j)

/-- Pointwise form of the new equations over a general algebra. -/
def Solves (x : σ → A) (y : τ → A) : Prop :=
  ∀ j, aeval x (P.den j) * y j = aeval x (P.num j)

/-- The locus where all additional coordinates are defined. -/
def Defined (x : σ → A) : Prop := ∀ j, IsUnit (aeval x (P.den j))

variable {P f} {x : σ → A} {y : τ → A}

/-- Read the old and new equations separately. -/
theorem holds_iff (z : σ ⊕ τ → A) :
    (∀ j, aeval z (P.graph f j) = 0) ↔
      (∀ a, aeval (z ∘ Sum.inl) (f a) = 0) ∧ P.Solves (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  simp only [Sum.forall, graph, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, aeval_X,
    aeval_rename, sub_eq_zero]
  rfl

/-- Add all extra entries while keeping the old tuple unchanged. -/
theorem Solves.extend (hy : P.Solves x y) (hx : ∀ a, aeval x (f a) = 0) :
    ∀ j, aeval (Sum.elim x y) (P.graph f j) = 0 :=
  (holds_iff _).mpr ⟨hx, hy⟩

/-- The equations commute with every map of algebras. -/
theorem Solves.map (hy : P.Solves x y) (φ : A →ₐ[k] B) :
    P.Solves (φ ∘ x) (φ ∘ y) := by
  intro j
  have h := congrArg φ (hy j)
  rwa [map_mul, comp_aeval_apply, comp_aeval_apply] at h

/-- Over the regular locus the new entries are unique, even
in a ring with nonzero nilpotents. -/
theorem Defined.unique (hx : P.Defined x) {z : τ → A} (hy : P.Solves x y)
    (hz : P.Solves x z) : y = z :=
  funext fun j => (hx j).mul_left_cancel ((hy j).trans (hz j).symm)

/-- Choose the regular solution in the target algebra itself. -/
def Defined.values (hx : P.Defined x) (j : τ) : A :=
  ↑(hx j).unit⁻¹ * aeval x (P.num j)

/-- The chosen tuple satisfies the cleared equations. -/
theorem Defined.solves (hx : P.Defined x) : P.Solves x hx.values := by
  intro j
  rw [values, ← mul_assoc]
  exact (congrArg (· * aeval x (P.num j)) (hx j).unit.mul_inv).trans (one_mul _)

end Data

end
end SectionConjecture.LogBound.RationalJets
