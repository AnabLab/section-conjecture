import SectionConjecture.LogBound.Division.Evaluation

/-!
# Rank after the division pullback

For (12.6) in Lemma 12.2 it suffices to present the source
equations in such a way that the chart and the target tuple are
defined in the truncated local ring. The derivative and the
first-order recovery condition then follow from the group law.
-/

open SAV MvPolynomial Module

namespace SectionConjecture.LogBound.Division

open AV Vertical Equations Equations.Jet.Ambient Evaluation

noncomputable section

variable {k : Type} [Field k] [Algebra k ℂ]
  {G : AbVar k} {O : OriginChart G} {σ ρ τ : Type} {n D h i R : ℕ}
  {V : Family G n} {s : V.Normalized O}

/-- Index set for the independent coordinates. -/
abbrev Slots (σ ρ : Type) (n : ℕ) := σ ⊕ ρ ⊕ Fin n

variable {u : σ → O.R} {c a : Slots σ ρ n → ℂ} {g : τ → MvPolynomial (Slots σ ρ n) ℂ}
  {E : Relations.System ℂ (Slots σ ρ n) h}

/-- A point on the graph of (12.6) over the quotient by the given
equations, with the required values at its closed point. -/
structure Graph (s : V.Normalized O) (D : ℕ) (u : σ → O.R) (i : ℕ)
    (c : Slots σ ρ n → ℂ) (g : τ → MvPolynomial (Slots σ ρ n) ℂ)
    (E : Relations.System ℂ (Slots σ ρ n) h) (a : Slots σ ρ n → ℂ) where
  vanish : ∀ j, aeval c (g j) = 0
  X : Tuple O ρ n (Evaluation.Ring i c g)
  Y : Tuple O ρ n (Evaluation.Ring i c g)
  maps : Maps s D X Y
  source : X.entries u = input i c g
  target : residue i vanish ∘ Y.entries u = a
  equations : ∀ j, aeval (Y.entries u) (E.poly j) = 0

namespace Graph

variable (b : Graph s D u i c g E a) (hu : Algebra.adjoin k (Set.range u) = ⊤) (hd : 0 < D)

include b hu hd in
/-- The graph identities imply the full change-of-variables
hypotheses of the rank calculation. -/
theorem change : Nonempty (Change (i + 1) c g E a) := by
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice fun j =>
    Ideal.Quotient.mkₐ_surjective ℂ (Ideal.span (Set.range (rows i c g))) (b.Y.entries u j)
  have hv' : b.Y.entries u = project i c g ∘ v := (funext hv).symm
  have hz (j) : (centre _ i).eval (rows i c g j) = 0 :=
    (Evaluation.eval i c (g j)).trans (b.vanish j)
  have he (j) : (centre _ i).eval (v j) = a j := by
    have ht := congrFun b.target j
    rw [hv'] at ht
    exact ht
  have hy (j) : aeval v (E.poly j) ∈ Ideal.span (Set.range (rows i c g)) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change project i c g (aeval v (E.poly j)) = 0
    rw [comp_aeval_apply]
    have ht := b.equations j
    rw [hv'] at ht
    exact ht
  let x := delta ℂ (Slots σ ρ n) (i + 1)
  have hr := (centre _ i).rigid (rows i c g) hz (by exact_mod_cast hd.ne') u hu
    x v c b.maps b.source hv'
  exact ⟨(centre _ i).pullback x (rows i c g) v E a he hy hr⟩

variable [Fintype σ] [Fintype ρ]

include b hu hd in
/-- The precise rank estimate after division by D. -/
theorem rank (he : E.At a) (hr : i + 1 ≤ R) :
    finrank ℂ (Space ℂ (Slots σ ρ n) (i + 1)) -
      finrank ℂ (span (i + 1) R c g) ≤ (i + 1) ^ (h - 1) :=
  Equations.Jet.Ambient.rank (b.change hu hd).some he hr

/-- The corresponding rank-table slice with substitution along an arc. -/
def smooth (b : Graph s D u i c g E a) (hu : Algebra.adjoin k (Set.range u) = ⊤) (hd : 0 < D)
    (he : E.At a) (hr : i + 1 ≤ R) (arc : Arc (Slots σ ρ n) i) :
    Ranks.Smooth h (i + 1) :=
  Equations.Jet.Ambient.smooth arc (b.change hu hd).some he hr

/-- In this slice the equation rank counts the prescribed rows,
including their monomial multiples through order R−1. -/
theorem equation_rank (he : E.At a) (hr : i + 1 ≤ R) (arc : Arc (Slots σ ρ n) i) :
    (b.smooth hu hd he hr arc).slice.c = finrank ℂ (span (i + 1) R c g) :=
  Equations.Jet.Ambient.equation_rank _ _ _ _

end Graph

end
end SectionConjecture.LogBound.Division
