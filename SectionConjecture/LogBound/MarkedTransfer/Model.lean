import SectionConjecture.LogBound.MarkedTransfer.Reevaluate
import SectionConjecture.LogBound.Specialization.Model
import SectionConjecture.LogBound.SpecializedProjection.Tests

/-!
# Re-evaluation on the principal open

Section 12 and Lemma 12.2. Only the original closed tuple
is provided by the unmarked graph. Apply uniqueness on the
open to the remaining coordinates.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  (H : D.ListOnOpen z α K e)

/-- The original entries generate the base of specialization. -/
theorem inputs {k R J : Type} [Field k] [Field R] [Algebra k R] (x : J → R) :
    Algebra.adjoin k (Set.range (Specialization.input k x)) = ⊤ := by
  apply top_unique
  intro v _
  exact Specialization.lift (a := x) le_rfl (r := v) v.property

/-- Once the input is known at the new representative, the
principal open in Lemma 12.2 forces the values of any prescribed
finite list of further model entries. The coefficient condition
is independent of the closed point. -/
theorem model (t : Finset D.S) :
    ∃ W : Finset k, ∀ (ψ : k →+* ℂ_[p]), (∀ a ∈ W, ψ a = algebraMap k ℂ_[p] a) →
      ∀ (f : D.S →ₐ[k] k) (g : D.S →ₐ[k] ℂ_[p]), D.restrict g H.avoid ≠ 0 →
        (∀ b, ψ (f (D.inputSlot b)) = g (D.inputSlot b)) → ∀ v ∈ t, ψ (f v) = g v := by
  classical
  have : Algebra.FiniteType k D.S := (Subalgebra.fg_iff_finiteType D.S).mp D.fg
  let b := (Set.finite_range D.inputSlot).toFinset
  obtain ⟨W, hW⟩ := reevaluate (k := k) (M := ℂ_[p]) (b ∪ t)
  refine ⟨W, fun ψ hw f g hg h v hv => ?_⟩
  obtain ⟨g', h'⟩ := hW ψ hw f
  have he : D.restrict g' = D.restrict g := by
    apply AlgHom.ext_of_adjoin_eq_top (inputs (k := k) (c.entries o))
    rintro _ ⟨i, rfl⟩
    exact (h' _ (Finset.mem_union_left t ((Set.finite_range _).mem_toFinset.mpr
      (Set.mem_range_self i)))).trans (h i)
  have eq : g' = g := (H.extends_point _ hg).unique he rfl
  exact (h' v (Finset.mem_union_right b hv)).symm.trans (DFunLike.congr_fun eq v)

end
end SectionConjecture.LogBound.MarkedTransfer
