import SectionConjecture.LogBound.Equations.Jacobian

/-!
# Transporting the diagonal minor to a receiving field

In Lemma 12.2 the centre is first obtained in the graph field and
then used at every embedding. Keep the free subset constant, even
when the embedding acts nontrivially on the coefficients.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Equations.Relations.System

noncomputable section

variable {k L K : Type} [Field k] [CommRing L] [Algebra k L] [Field K]
  {ι : Type} {h : ℕ} (E : System k ι h)

/-- Apply the specified embedding to every polynomial coefficient. -/
def baseChange (φ : k →+* K) : System K ι h where
  free := E.free
  bound := E.bound
  poly i := MvPolynomial.map φ (E.poly i)
  vars i _ hj := E.vars i (vars_map _ _ hj)

/-- Evaluate with the induced coefficient embedding. -/
theorem evaluate (e : L →+* K) (w : ι → L) (p : MvPolynomial ι k) :
    aeval (e ∘ w) (MvPolynomial.map (e.comp (algebraMap k L)) p) = e (aeval w p) := by
  rw [aeval_eq_eval, eval_map, aeval_def, eval₂_comp_left]

/-- The principal open is unchanged at all the embeddings. -/
theorem transfer {w : ι → L} (hw : E.At w) (e : L →+* K) (he : Function.Injective e) :
    (E.baseChange (e.comp (algebraMap k L))).At (e ∘ w) := by
  constructor
  · intro i
    change aeval (e ∘ w) (MvPolynomial.map _ (E.poly i)) = 0
    rw [evaluate]
    exact (congrArg e (hw.vanish i)).trans (map_zero e)
  · intro i
    change aeval (e ∘ w) (pderiv i.val (MvPolynomial.map _ (E.poly i))) ≠ 0
    rw [pderiv_map, evaluate]
    exact fun h => hw.pivot i (he (h.trans (map_zero e).symm))

end
end SectionConjecture.LogBound.Equations.Relations.System
