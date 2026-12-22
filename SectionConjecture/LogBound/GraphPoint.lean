import SectionConjecture.LogBound.AffineModel
import SectionConjecture.LogBound.Specialization

/-!
# The abelian coordinate on the image graph

A chosen list of coordinates may be part of a much larger tuple. We
descend its approximation to the function field of the image graph,
including all the relations of the original local point. A fixed
principal neighbourhood suffices for the locally closed condition.
-/

open Filter SAV MvPolynomial IntermediateField

namespace SectionConjecture.LogBound.Approximation.Model

open AV

noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]}
  {k : Type} [Field k] [Algebra k ℂ_[p]] (M : Model k x)

/-- The function field of the image graph after extending constants to k.
Restriction of scalars records its original k-algebra structure. -/
def graph (n : ℕ) : IntermediateField k ℂ_[p] :=
  (adjoin (adjoin k (Set.range M.centres.base))
    (Set.range (M.centres.point n))).restrictScalars k

/-- Coordinates in the graph field, without choosing a new embedding. -/
def coord (n : ℕ) (i : ι) : M.graph n :=
  ⟨M.point n i, subset_adjoin (adjoin k (Set.range M.centres.base)) _ ⟨.inl i, rfl⟩⟩

variable {G : AbVar k} {C : Chart G} {L : Type} [Field L] [Algebra k L]
  {σ : Type} (v : σ → C.R) (j : σ → ι) (e : L →ₐ[k] ℂ_[p]) (f : C.R →ₐ[k] L)

omit [Fintype ι] in
/-- Both comparisons of evaluation maps used to descend a tuple. -/
theorem eval_source (h : ∀ a, x (j a) = e (f (v a))) (P : MvPolynomial σ k) :
    aeval x (rename j P) = e (f (aeval v P)) := by
  rw [aeval_rename, comp_aeval_apply, comp_aeval_apply]
  rw [show x ∘ j = (fun a => e (f (v a))) from funext h]

theorem eval_target (n : ℕ) (j : σ → ι) (P : MvPolynomial σ k) :
    aeval (M.point n) (rename j P) = (M.graph n).val (aeval (M.coord n ∘ j) P) := by
  rw [aeval_rename, comp_aeval_apply]
  rfl

/-- All large indices supply a point in the original locally closed
locus over the graph field, on the selected chart with the specified
coordinates. This gives the point denoted by y_L in §11 (`sec:kummer2`). -/
theorem on_locus {U : Set G.sch.left} (hU : IsLocallyClosed U) (hf : image (C.point f) ∈ U)
    (hv : Algebra.adjoin k (Set.range v) = ⊤)
    (h : ∀ a, x (j a) = e (f (v a))) :
    ∀ᶠ n in atTop, ∃ g : C.R →ₐ[k] M.graph n, image (C.point g) ∈ U ∧
      RingHom.ker f ≤ RingHom.ker g ∧ ∀ a, g (v a) = M.coord n (j a) := by
  obtain ⟨r, hr, hu⟩ := Chart.principal hU f hf
  have hπ : Function.Surjective (aeval (R := k) v) := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hv
    exact hv
  obtain ⟨P, rfl⟩ := hπ r
  have hne : aeval x (rename j P) ≠ 0 := by
    rw [eval_source v j e f h]
    exact (map_ne_zero_iff e e.injective).mpr hr
  filter_upwards [M.equations, M.principal_open hne] with n hn ho
  have hi : RingHom.ker (f.comp (aeval v)) ≤
      RingHom.ker (aeval (R := k) (M.coord n ∘ j)) := by
    intro Q hQ
    apply RingHom.mem_ker.mpr
    apply (M.graph n).val.injective
    rw [map_zero]
    change (M.graph n).val (aeval (M.coord n ∘ j) Q) = 0
    rw [← M.eval_target n j Q]
    refine hn (rename j Q) ?_
    rw [eval_source v j e f h, show f (aeval v Q) = 0 from hQ, map_zero]
  obtain ⟨g, hg, he⟩ := Chart.lift_specialization (aeval v) hπ f _ hi
  refine ⟨g, hu _ g hg ?_, hg, fun a => ?_⟩
  · rw [he]
    intro hz
    apply ho
    rw [M.eval_target n j P, hz, map_zero]
  · simpa only [aeval_X, Function.comp_apply] using he (X a)

end
end SectionConjecture.LogBound.Approximation.Model
