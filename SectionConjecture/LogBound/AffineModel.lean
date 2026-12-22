import SectionConjecture.LogBound.SheetField

/-!
# An affine approximation model in §11

The chosen family carries the equation ideal over the algebraic base, a
fixed independent parameter list, and finite extensions over the parameter
field. It also respects any fixed Zariski open containing the original
tuple. This step is before choosing a Kummer projection or counting points.
-/

open Filter Topology MvPolynomial IntermediateField

namespace SectionConjecture.LogBound.Approximation

noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]}

namespace Centres

variable (s : Centres x)

theorem base_local (hx : ∀ i, x i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]))
    (j : Fin s.m) : s.base j ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]) := by
  let e := algebraMap (PadicAlgCl p) ℂ_[p]
  change enlarged x s.b s.t (s.idx j) ∈ _
  cases s.idx j with
  | none =>
    exact ⟨algebraMap ℚ_[p] (PadicAlgCl p) s.t,
      (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p] s.t).symm⟩
  | some l =>
    obtain ⟨z, hz⟩ := hx l
    refine ⟨(p : PadicAlgCl p) ^ s.b * z, ?_⟩
    change e _ = (p : ℂ_[p]) ^ s.b * x l
    rw [map_mul, map_pow, map_natCast, ← hz]

/-- If the inputs were local, so are the coordinates on the distinguished
sheet. This is an assertion about the algebraic closure before completion. -/
theorem point_local (hx : ∀ i, x i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]))
    (n : ℕ) (i : ι) : s.point n i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]) := by
  have hi := s.point_algebraic (PadicAlgCl p) (s.base_local hx) n i
  have h : s.point n i ∈ algebraicClosure (PadicAlgCl p) ℂ_[p] :=
    mem_algebraicClosure_iff.mpr hi
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure (PadicAlgCl p) ℂ_[p]), IntermediateField.mem_bot] at h
  exact h

end Centres

variable {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- The finite tuple together with a sequence of distinguished centres
eventually lying on its full k-locus. -/
structure Model (k : Type) [Field k] [Algebra k ℂ_[p]] (x : ι → ℂ_[p]) where
  params : Finset k
  centres : Centres (appended x params)
  equations : ∀ᶠ n in atTop, ∀ P : MvPolynomial ι k, aeval x P = 0 →
    aeval (centres.point n ∘ Sum.inl) P = 0

theorem model_nonempty (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [Algebra k ℂ_[p]] (x : ι → ℂ_[p]) : Nonempty (Model k x) := by
  obtain ⟨s, c, hc⟩ := full_locus k x
  exact ⟨⟨s, c, hc⟩⟩

namespace Model

variable (M : Model k x)

/-- Centre in the original coordinates. -/
def point (n : ℕ) : ι → ℂ_[p] := M.centres.point n ∘ Sum.inl

theorem converges (i : ι) : Tendsto (fun n => M.point n i) atTop (𝓝 (x i)) :=
  M.centres.converges (.inl i)

theorem eval_converges (P : MvPolynomial ι k) :
    Tendsto (fun n => aeval (M.point n) P) atTop (𝓝 (aeval x P)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact tendsto_const_nhds
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, aeval_X]; exact hp.mul (M.converges i)

theorem principal_open {P : MvPolynomial ι k} (h : aeval x P ≠ 0) :
    ∀ᶠ n in atTop, aeval (M.point n) P ≠ 0 :=
  (M.eval_converges P).eventually (isOpen_ne.mem_nhds h)

theorem appended_local [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hx : ∀ i, x i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])) :
    ∀ i, appended x M.params i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]) := by
  rintro (j | a)
  · exact hx j
  · have ha : IsAlgebraic ℚ (algebraMap k ℂ_[p] a) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (a : k)).algebraMap
    have hh : algebraMap k ℂ_[p] a ∈ algebraicClosure (PadicAlgCl p) ℂ_[p] :=
      mem_algebraicClosure_iff.mpr (ha.tower_top (PadicAlgCl p))
    rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure (PadicAlgCl p) ℂ_[p]),
      IntermediateField.mem_bot] at hh
    exact hh

theorem point_local [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (hx : ∀ i, x i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p])) (n : ℕ) (i : ι) :
    M.point n i ∈ Set.range (algebraMap (PadicAlgCl p) ℂ_[p]) := by
  exact M.centres.point_local (M.appended_local hx) n (.inl i)

end Model

end

end SectionConjecture.LogBound.Approximation
