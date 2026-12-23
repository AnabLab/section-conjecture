import SectionConjecture.LogBound.Equations.Minor
import SectionConjecture.LogBound.Equations.Slice

/-!
# The undivided tuple in Lemma 12.2

Choose the locus equations before the order R, the centres and the
complex embeddings. Here the Taylor rows are computed at the target
of (12.6), before division. The rank calculation after a change of
coordinates is isolated in `Jet.Ambient.rank`.
-/

open SAV Filter Topology MvPolynomial Module

namespace SectionConjecture.LogBound

noncomputable section

namespace Equations.Jet

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {h : ℕ}

/-- Order-d span of the Taylor rows after applying an embedding to
both the coefficients and the centre. -/
def images {τ : Type} (d : ℕ) (e : L →+* ℂ) (w : ι → L) (g : τ → MvPolynomial ι k) :=
  Submodule.span ℂ (Set.range (fun j => Ambient.taylor d (e ∘ w)
    (MvPolynomial.map (e.comp (algebraMap k L)) (g j))))

/-- A single list of rows defined over the original coefficient field,
at any complex embedding. -/
theorem image_rank {E : Relations.System k ι h} {w : ι → L} (hw : E.At w)
    (e : L →+* ℂ) {d R : ℕ} (hr : d ≤ R) :
    finrank ℂ (Ambient.Space ℂ ι d) -
      finrank ℂ (images d e w (equations R E.poly)) ≤ d ^ (h - 1) := by
  let E' := E.baseChange (e.comp (algebraMap k L))
  have he : E'.At (e ∘ w) := E.transfer hw e e.injective
  have eq : images d e w (equations R E.poly) = Ambient.span d R (e ∘ w) E'.poly := by
    unfold images Ambient.span
    congr 2
    funext j
    rw [equations, map_mul, map_monomial, map_one]
    rfl
  rw [eq]
  exact Ambient.rank (Ambient.direct d E' (e ∘ w)) he hr

end Equations.Jet

namespace Counterexample.Original.Charts.Multiple.Ring

open AV Vertical Projection.Geometry Counterexample.Coordinates Equations

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}

/-- For the target of (12.6), one centre works for all embeddings,
cutoffs, and orders. The rows are defined before varying the centres.
Use `tuple_admissible` for a list of embedding and logarithm entries. -/
theorem common (D : s.Ring c) {ι : Type} [Fintype ι] (w : ι → D.S) (hw : D.Admissible w) :
    ∃ E : Relations.System k ι (2 * P.a), E.At (D.S.val ∘ w) ∧
      ∀ (b : c.Prepared o.I.u) (W : Set (D.S → ℂ_[p])),
        W ∈ 𝓝 (completion k p ∘ D.S.val) →
        ∀ᶠ n in atTop, ∃ C : D.Centre b n,
          (b.model.graph n).val ∘ C.eval ∈ W ∧ E.At (C.eval ∘ w) ∧
          ∀ (e : b.model.graph n →+* ℂ) (R d : ℕ), d ≤ R →
            finrank ℂ (Jet.Ambient.Space ℂ ι d) -
              finrank ℂ (Jet.images d e (C.eval ∘ w) (Jet.equations R E.poly)) ≤
                d ^ (2 * P.a - 1) := by
  obtain ⟨E, he, h⟩ := D.equations w hw
  refine ⟨E, he, ?_⟩
  intro b W hW
  filter_upwards [h b W hW] with n hn
  obtain ⟨C, hc, ho⟩ := hn
  exact ⟨C, hc, ho, fun e _ _ hr => Jet.image_rank ho e hr⟩

end Counterexample.Original.Charts.Multiple.Ring
end
end SectionConjecture.LogBound
