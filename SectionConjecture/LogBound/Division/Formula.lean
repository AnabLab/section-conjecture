import SectionConjecture.LogBound.Division.Tuple

/-!
# Formulas for the multiple and the vertical correction

For the repeated doubling in Lemma 12.2 (`eq:pull`), keep the
denominator, the group numerators and the correction numerators
as polynomials in the group entries alone. This leaves the log
coordinates free and their dependence affine.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV Vertical Vertical.Family

noncomputable section

variable {k : Type} [Field k] {σ : Type} {n D : ℕ}

/-- One common denominator and two lists of numerators. -/
structure Formula (k σ : Type) [Field k] (n : ℕ) where
  den : MvPolynomial σ k
  point : σ → MvPolynomial σ k
  shift : Fin n → MvPolynomial σ k

namespace Formula

variable {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {u : σ → O.R} {F : Formula k σ n}

/-- Correctness over *all* algebras on the principal open given
by the denominator, including orders of jets at a centre. -/
structure Computes (s : V.Normalized O) (u : σ → O.R) (D : ℕ) (F : Formula k σ n) : Prop where
  zero : aeval (O.origin ∘ u) F.den ≠ 0
  apply : ∀ {A : Type} [CommRing A] [Algebra k A] (q : O.R →ₐ[k] A),
    let z := q ∘ u
    let b := aeval z F.den
    IsUnit b →
    ∃ (p : O.R →ₐ[k] A) (w : Fin n → A),
      D • G.map q (chartPoint O) = G.map p (chartPoint O) ∧
      V.ι A w = V.map p s.val - D • V.map q s.val ∧
      (∀ j, aeval z (F.point j) = b * p (u j)) ∧
      (∀ j, aeval z (F.shift j) = b * w j)

/-- Identity formula at level zero, D = 1. -/
def identity (k σ : Type) [Field k] (n : ℕ) : Formula k σ n := ⟨1, X, fun _ => 0⟩

theorem computes_identity (s : V.Normalized O) (u : σ → O.R) :
    Computes s u 1 (identity k σ n) where
  zero := by simp [identity]
  apply := by
    intro A _ _ q z b _
    refine ⟨q, 0, ?_, ?_, ?_, ?_⟩ <;> simp [b, z, identity]

/-- The induced map is defined at the origin and gives the
unshifted chart point and zero correction. -/
theorem at_zero (h : Computes s u D F) :
    (∀ j, aeval (O.origin ∘ u) (F.point j) =
      aeval (O.origin ∘ u) F.den * O.origin (u j)) ∧
    (∀ i, aeval (O.origin ∘ u) (F.shift i) = 0) := by
  obtain ⟨p, w, hp, hw, hq, hv⟩ := h.apply O.origin (isUnit_iff_ne_zero.mpr h.zero)
  have he : G.map O.origin (chartPoint O) = 0 := O.point_origin
  have ht : p = O.origin := by
    apply Infinitesimal.injective O
    rw [← hp, he, smul_zero]
  subst p
  rw [s.zero, smul_zero, sub_zero] at hw
  have hz := V.injective k (hw.trans (map_zero _).symm)
  subst w
  exact ⟨hq, fun i => (hv i).trans (mul_zero _)⟩

end Formula

end
end SectionConjecture.LogBound.Division
