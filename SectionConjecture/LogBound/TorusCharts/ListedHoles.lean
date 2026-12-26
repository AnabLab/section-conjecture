import SectionConjecture.LogBound.TorusCharts.FixedSections
import SectionConjecture.LogBound.MarkedCharts.LineTests

/-!
# Installing the puncture list at the vertices

Trmark 175–186. Append all pairs of a vertex and a hole of the central
line, except for the named cusp at an endpoint fixed at that cusp.
The interpolated vertices on the resulting cover then satisfy exactly
the incidence condition needed to construct the marked charts.
-/

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre.Paths

open Vertical AV PeriodBounds.MarkedSystems

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R}

/-- Every vertex sees every hole, with the possible exception of a
vertex at the named cusp. -/
def OnCover.Listed (C : D.OnCover s z σ) (P : PuncturedLineData B.ring) (c : B.ring) : Prop :=
  ∀ j, ∀ y ∈ P.holes, (y = c ∧ C.w j = c) ∨ ∃ h, D.puncture h = (j, y)

/-- A listed pair cannot have equal readings on the spread. -/
theorem OnCover.ne_of_listed (C : D.OnCover s z σ) (hB : Nonempty B.Fibre)
    {j : J} {y : B.ring} (h : ∃ i, D.puncture i = (j, y)) : C.w j ≠ y := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x⟩ := hB
  have hu := (C.puncture i).map ((C.P.fibreEquiv B.ring).symm x).toRingHom
  rw [hi] at hu
  intro he
  exact hu.ne_zero (by simp [he])

variable (D) (P : PuncturedLineData B.ring) (c : B.ring) (w₀ : J → B.ring)

/-- Only fixed cusp endpoints may skip a puncture test. -/
abbrev Extra := {a : J × ↥P.holes // ¬ (a.2.val = c ∧ a.1 ∉ D.move ∧ w₀ a.1 = c)}

/-- The tests on the prescribed fixed endpoints, expressed on the original fibre. -/
def FixedClear : Prop :=
  ∀ x : B.Fibre, ∀ j ∉ D.move, ∀ y ∈ P.holes,
    (y = c ∧ w₀ j = c) ∨ D.fixed x j ≠ x y

/-- At the cusp all the other tests follow from separation. For ordinary
fixed endpoints it suffices to install the endpoint differences as units. -/
theorem fixedClear_of_units (hc : c ∈ P.holes)
    (h₀ : ∀ x : B.Fibre, ∀ j ∉ D.move, x (w₀ j) = D.fixed x j)
    (hu : ∀ j ∉ D.move, w₀ j = c ∨ ∀ y ∈ P.holes, IsUnit (w₀ j - y)) :
    D.FixedClear P c w₀ := by
  intro x j hj y hy
  have h : (y = c ∧ w₀ j = c) ∨ IsUnit (w₀ j - y) := by
    rcases hu j hj with h | h
    · by_cases he : y = c
      · exact .inl ⟨he, h⟩
      · exact .inr (by rw [h]; exact P.sep _ hc _ hy (Ne.symm he))
    · exact .inr (h _ hy)
  refine h.imp_right fun he => ?_
  rw [← h₀ x j hj]
  apply sub_ne_zero.mp
  exact (map_sub x.toRingHom _ _ ▸ (he.map x.toRingHom).ne_zero)

/-- Retain all previous constraints and add the punctures of this line. -/
def withLine (hc : D.FixedClear P c w₀) : B.Paths J I (H ⊕ D.Extra P c w₀) where
  move := D.move
  fixed := D.fixed
  region := D.region
  opens := D.opens
  inhabited := D.inhabited
  edge := D.edge
  distinct := D.distinct
  adjacent := D.adjacent
  puncture := Sum.elim D.puncture (fun a => (a.val.1, a.val.2.val))
  separate := by
    intro x h hj
    cases h with
    | inl h => exact D.separate x h hj
    | inr a =>
      exact (hc x _ hj _ a.val.2.property).resolve_left fun e => a.property ⟨e.1, hj, e.2⟩

/-- Translate with literal fixed functions. No extra conditions are
imposed on the movable vertices before choosing them. -/
theorem translate_line [IsAlgClosed k] [CharZero k] [Finite J] [Fintype I] [Fintype H]
    (hc : D.FixedClear P c w₀) (σ : k →+* ℂ) (s : V.family.Normalized O) (z : ι → O.R)
    (hz : Algebra.adjoin k (Set.range z) = ⊤)
    (h₀ : ∀ x : B.Fibre, ∀ j ∉ D.move, x (w₀ j) = D.fixed x j) :
    ∃ C : (D.withLine P c w₀ hc).OnCover s z σ,
      (∀ j ∉ D.move, C.w j = w₀ j) ∧ C.Listed P c := by
  classical
  let := Fintype.ofFinite (D.Extra P c w₀)
  obtain ⟨C, _, hfix, _⟩ := (D.withLine P c w₀ hc).translate_fixed σ s z hz w₀ h₀
  refine ⟨C, hfix, fun j y hy => ?_⟩
  by_cases h : y = c ∧ j ∉ D.move ∧ w₀ j = c
  · exact .inl ⟨h.1, (hfix j h.2.1).trans h.2.2⟩
  · exact .inr ⟨.inr ⟨(j, ⟨y, hy⟩), h⟩, rfl⟩

end SectionConjecture.LogBound.TorusCharts.Centre.Paths
