import SectionConjecture.LogBound.TraceCharts.OverSpread
import SectionConjecture.LogBound.TorusCharts.SpreadLine
import SectionConjecture.LogBound.TorusCharts.ListedHoles
import SectionConjecture.LogBound.MarkedCharts.LineModel

/-!
# A marked bottom over the translated cover

Trmark 175–209, 226–231. On the actual cover use the descended étale
neighbourhood, the prescribed moving punctures and the same cusp at all
the cusp vertices. The chart of the bottom is fixed before the torsor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open TorusCharts SAV AV Vertical MarkedCharts Polynomial

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T} {c : T}

omit [CharZero k] in
/-- A hole can be equal to a vertex on the spread only at the named
cusp, and then the original moving section is the named cusp itself. -/
theorem only_cusp (hB : Nonempty B.Fibre) (hc : c ∈ Q.holes)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P (q c)) :
    ∀ j, ∀ x ∈ Q.holes, q x = C.w j → x = c := by
  intro j x hx he
  have hy : q x ∈ (P.holes : Set B.ring) := by rw [← hQ]; exact ⟨x, hx, rfl⟩
  obtain ⟨hyc, _⟩ := (h j _ hy).resolve_right fun hl => C.ne_of_listed hB hl he.symm
  by_contra hn
  have hu := (Q.sep _ hx _ hc hn).map (B.M.e.comp q)
  exact hu.ne_zero (by rw [RingHom.comp_apply, map_sub, hyc, sub_self, map_zero])

/-- The actual descended bottom with all vertex centres over one cover.
The supplied bottom torsor lives on this same descended line. -/
def modelOverSpread (M : LineModel B.spreadChart p q Q c C.w)
    (hB : Nonempty B.Fibre) (hc : c ∈ Q.holes)
    (hQ : q '' (Q.holes : Set T) = P.holes) (h : C.Listed P (q c))
    {G₀ : Type} [Group G₀] [Finite G₀] (F₀ : Torsor M.line.B G₀) :
    OverSpread (M.D.bottom M.line M.cusp F₀) (M.D.coords M.line M.cusp F₀) C where
  toSpread := M.D.toSpread
  sigma := M.D.sigma M.line M.cusp F₀
  centre := M.centre
  centre_eq := M.centre_eq
  vertex := by
    intro j
    by_cases hi : M.centre j ∈ M.line.holes
    · exact .inl (M.eq_of_hole (only_cusp hB hc hQ h) hi (M.centre_eq j)).2
    · exact .inr hi
  avoid := by
    intro j i hi hn
    have hm : M.D.toSpread i ∈ (P.holes : Set B.ring) := by
      rw [← hQ, ← M.holes_specialize]
      exact ⟨i, hi, rfl⟩
    refine (h j _ hm).resolve_left fun e => hn ?_
    exact (M.eq_of_hole (only_cusp hB hc hQ h) hi (e.1.trans e.2.symm)).1

/-- One model works at every level and for every bottom torsor supplied
afterwards. The zero section and all centres are those of this model. -/
theorem exists_overSpread [Algebra.IsAlgebraic ℚ k] [Finite J] [Nontrivial B.ring]
    (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    (hp : p.Etale) (he : q.comp p = evalRingHom 0)
    (S : MovingSections q P) (c : T) (hc : c ∈ S.holes) (h : C.Listed P (q c)) :
    ∃ M : LineModel B.spreadChart (S.ι.comp p) S.ev S.line (S.ι c) C.w,
      M.cusp ∈ M.line.holes ∧
      ∀ (G₀ : Type) [Group G₀] [Finite G₀] (F₀ : Torsor M.line.B G₀),
        (M.D.coords M.line M.cusp F₀).Adapted ∧
        ∃ X : OverSpread (M.D.bottom M.line M.cusp F₀) (M.D.coords M.line M.cusp F₀) C,
          X.toSpread = M.D.toSpread ∧ X.centre = M.centre := by
  obtain ⟨M⟩ := S.exists_model B.spreadChart_etale hp he c C.w
  have hc' : S.ι c ∈ (S.line.holes : Set S.R) := by
    rw [S.line_holes]
    exact ⟨c, hc, rfl⟩
  have hl : C.Listed P (S.ev (S.ι c)) := by rw [S.ev_ι]; exact h
  exact ⟨M, M.cusp_mem hc', fun _ _ _ F₀ => ⟨M.D.adapted _ _ _,
    modelOverSpread M hB hc' S.ev_holes hl F₀, rfl, rfl⟩⟩

end SectionConjecture.LogBound.TraceCharts
