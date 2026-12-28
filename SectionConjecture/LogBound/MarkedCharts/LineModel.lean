import SectionConjecture.LogBound.MarkedCharts.AdaptedBottom
import SectionConjecture.LogBound.MarkedCharts.MovingSections

/-!
# One model of the moving line for every vertex

Keep the prescribed sections as functions, including the cusp itself
(trmark 175–209). Only the ordinary vertices use the constant lift from
the zero section. The level and its bottom torsor can be chosen afterwards.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open Polynomial

variable {k E T J : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* T} {q : T →+* E}
  {N : PuncturedLineData T} {c : T} {w : J → E}

/-- One neighbourhood and line for all vertices and all levels. -/
structure LineModel (f : MvPolynomial (Fin g) k →+* E) (p : E[X] →+* T)
    (q : T →+* E) (N : PuncturedLineData T) (c : T) (w : J → E) where
  A : RationalChart f
  D : MovingChart A p q
  line : PuncturedLineData D.R
  aux_eq : D.incl line.aux = N.aux
  holes_eq : D.incl '' (line.holes : Set D.R) = N.holes
  cusp : D.R
  cusp_eq : D.incl cusp = c
  lift : J → A.R
  lift_eq : ∀ j, A.incl (lift j) = w j

/-- Descend the prescribed moving line, a named cusp and the vertices.
Retain the prescribed number field and both finite lists in this model. -/
theorem exists_lineModel_over [Algebra.IsAlgebraic ℚ k] [Nontrivial T] [Finite J]
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (hf : f.Etale) (hp : p.Etale) (he : q.comp p = evalRingHom 0)
    (N : PuncturedLineData T) (c : T) (w : J → E)
    (s : Set E) (hs : s.Finite) (t : Set T) (ht : t.Finite) :
    ∃ M : LineModel f p q N c w, F₀ ≤ M.A.F ∧
      s ⊆ Set.range M.A.incl ∧ t ⊆ Set.range M.D.incl := by
  obtain ⟨A, D, hF, hA, hD⟩ := exists_movingChart_over F₀ f hf p hp q he
    (s ∪ Set.range w) (hs.union (Set.finite_range _))
    (insert c (t ∪ lineEntries N)) ((ht.union (lineEntries_finite N)).insert c)
  obtain ⟨r, hr⟩ := hD (.inl rfl)
  obtain ⟨L, ha, hh⟩ := descendLine D.incl D.inj N (fun _ h => hD (.inr (.inr h)))
  choose l hl using fun j => hA (show w j ∈ s ∪ Set.range w from .inr ⟨j, rfl⟩)
  exact ⟨⟨A, D, L, ha, hh, r, hr, l, hl⟩, hF, fun _ h => hA (.inl h),
    fun _ h => hD (.inr (.inl h))⟩

/-- Descend the prescribed moving line, a named cusp and the vertices.
Extra finite lists on both rings can be retained in the same model. -/
theorem exists_lineModel [Algebra.IsAlgebraic ℚ k] [Nontrivial T] [Finite J]
    (hf : f.Etale) (hp : p.Etale) (he : q.comp p = evalRingHom 0)
    (N : PuncturedLineData T) (c : T) (w : J → E)
    (s : Set E) (hs : s.Finite) (t : Set T) (ht : t.Finite) :
    ∃ M : LineModel f p q N c w, s ⊆ Set.range M.A.incl ∧ t ⊆ Set.range M.D.incl := by
  obtain ⟨M, _, hA, hD⟩ := exists_lineModel_over ⊥ hf hp he N c w s hs t ht
  exact ⟨M, hA, hD⟩

namespace LineModel

variable (M : LineModel f p q N c w)

theorem cusp_specializes : M.D.toSpread M.cusp = q c := by
  rw [M.D.toSpread_eq, RingHom.comp_apply, M.cusp_eq]

theorem cusp_mem (hc : c ∈ N.holes) : M.cusp ∈ M.line.holes := by
  obtain ⟨z, hz, he⟩ := M.holes_eq.symm ▸ (show c ∈ (N.holes : Set T) from hc)
  exact M.D.inj (he.trans M.cusp_eq.symm) ▸ hz

theorem holes_specialize :
    M.D.toSpread '' (M.line.holes : Set M.D.R) = q '' (N.holes : Set T) := by
  rw [M.D.toSpread_eq, RingHom.coe_comp, Set.image_comp, M.holes_eq]

open scoped Classical in
/-- Use the named cusp whenever the vertex is its central reading. -/
def centre (j : J) : M.D.R :=
  if w j = q c then M.cusp else M.D.ψ (C (M.lift j))

theorem centre_eq (j : J) : M.D.toSpread (M.centre j) = w j := by
  unfold centre
  split
  · exact M.cusp_specializes.trans (by symm; assumption)
  · rw [M.D.toSpread_ψ, eval_C, M.lift_eq]

theorem centre_cusp {j : J} (h : w j = q c) : M.centre j = M.cusp := by
  simp [centre, h]

/-- The incidence condition only involves the original readings and vertices. -/
theorem eq_of_hole (h : ∀ j, ∀ x ∈ N.holes, q x = w j → x = c)
    {j : J} {i : M.D.R} (hi : i ∈ M.line.holes) (he : M.D.toSpread i = w j) :
    i = M.centre j ∧ M.centre j = M.cusp := by
  have hm : M.D.incl i ∈ (N.holes : Set T) := by rw [← M.holes_eq]; exact ⟨i, hi, rfl⟩
  rw [M.D.toSpread_eq, RingHom.comp_apply] at he
  have hc := h j _ hm he
  have hj := M.centre_cusp (he.symm.trans (congrArg q hc))
  exact ⟨(M.D.inj (hc.trans M.cusp_eq.symm)).trans hj.symm, hj⟩

end LineModel

/-- Apply the construction after opening at the separation factors. -/
theorem MovingSections.exists_model [Algebra.IsAlgebraic ℚ k] [Nontrivial E] [Finite J]
    {L : PuncturedLineData E} (S : MovingSections q L)
    (hf : f.Etale) (hp : p.Etale) (he : q.comp p = evalRingHom 0)
    (c : T) (w : J → E) :
    Nonempty (LineModel f (S.ι.comp p) S.ev S.line (S.ι c) w) := by
  have : Nontrivial S.R := S.ev.domain_nontrivial
  obtain ⟨M, _⟩ := exists_lineModel hf (S.etale hp) (S.zero he) S.line (S.ι c) w
    ∅ Set.finite_empty ∅ Set.finite_empty
  exact ⟨M⟩

end SectionConjecture.LogBound.MarkedCharts
