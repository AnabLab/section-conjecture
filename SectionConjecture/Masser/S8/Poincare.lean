import SectionConjecture.Masser.S8.Poincare.Poincare
import SectionConjecture.Masser.S8.Poincare.HeightMap

/-!
# S8b. Poincaré reducibility and functoriality of heights (Masser 1984, §5)

* `poincare`: an embedded abelian variety over `ℚ̄` contains abelian subvarieties `Bᵢ`
  (closed irreducible subgroups, `ProjGroup.restrict`) with algebraic homomorphisms
  `fᵢ : E → Bᵢ` such that `∑ fᵢ = [n]`, the `Bᵢ` simple and defined over `ℚ̄`, and
  uniformizations inherited from `E`. Poincaré's complete reducibility: Mumford,
  *Abelian Varieties*, §19 Thm 1; Birkenhake–Lange, Thm 5.3.7 (analytic proof via the
  Riemann form, S4a); OAI `Poincare/Torsion.lean` (`exists_projections`). Regularity of
  the projections: `isAlgHom_projection`.
* `exists_height_map_le`, `degree_map_le` (Masser 1984, Lemma 16 and its proof): an
  algebraic map of degree `d` raises heights by at most `d h + O(1)` (Mathlib's
  `Height.logHeight_eval_le`) and degrees by a bounded factor.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

variable {σ : Type} [Fintype σ]

theorem poincare (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar) :
    ∃ (k : ℕ) (B : Fin k → AddSubgroup E.G) (hc : ∀ i, IsClosed (E.ι '' B i))
      (hi : ∀ i, IsIrreducible (E.ι '' B i)) (d n : ℕ) (f : ∀ i, E.G →+ B i),
      0 < n ∧ (∀ x, ∑ i, (f i x : E.G) = n • x) ∧
      ∀ i, (E.restrict (B i) (hc i) (hi i)).IsSimple ∧
        (E.restrict (B i) (hc i) (hi i)).IsDefinedOverQbar ∧
        (Nonempty (Uniformization E) →
          Nonempty (Uniformization (E.restrict (B i) (hc i) (hi i)))) ∧
        E.IsAlgHom (E.restrict (B i) (hc i) (hi i)) d (f i) :=
  S8b.poincare E hE hQ

/-- Regularity of the Poincaré projections: for abelian subvarieties `H, K` with `H + K = E`
and `H ∩ K` finite, a homomorphism `f : E → H` with `f (h + k) = n h` is algebraic.
Proof: the graph of `f` modulo `H ∩ K` maps bijectively onto `E`; in characteristic `0` its
function field is that of `E`, so `f` is rational, and translates make it a complete
system. -/
theorem isAlgHom_projection (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    (H K : AddSubgroup E.G) (hHc : IsClosed (E.ι '' H)) (hHi : IsIrreducible (E.ι '' H))
    (hKc : IsClosed (E.ι '' K)) (hKi : IsIrreducible (E.ι '' K))
    (hHQ : (E.restrict H hHc hHi).IsDefinedOverQbar)
    (hKQ : (E.restrict K hKc hKi).IsDefinedOverQbar)
    (hsup : H ⊔ K = ⊤) (hinf : Finite ↥(H ⊓ K)) (n : ℕ) (hn : 0 < n) (f : E.G →+ H)
    (hf : ∀ h ∈ H, ∀ k ∈ K, (f (h + k) : E.G) = n • h) :
    ∃ d : ℕ, E.IsAlgHom (E.restrict H hHc hHi) d f :=
  S8b.isAlgHom_projection E hE hQ H K hHc hHi hKc hKi hHQ hKQ hsup hinf n hn f hf

theorem exists_height_map_le {τ : Type} [Fintype τ] (E : ProjGroup σ) (E' : ProjGroup τ)
    (d : ℕ) (f : E.G →+ E'.G) (hf : E.IsAlgHom E' d f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E.G, PS.IsAlgPt (E.ι x) →
      PS.IsAlgPt (E'.ι (f x)) ∧ PS.height (E'.ι (f x)) ≤ d * PS.height (E.ι x) + C ∧
        (PS.degree (E'.ι (f x)) : ℝ) ≤ C * PS.degree (E.ι x) :=
  S8b.exists_height_map_le E E' d f hf

end SectionConjecture.Masser
