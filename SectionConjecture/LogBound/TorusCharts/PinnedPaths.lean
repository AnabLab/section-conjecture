import SectionConjecture.LogBound.TorusSelection.SeedPrefix

/-!
# Keeping the actual interpolated sections of a composite seed

Trmark 163–220. The tour has already been interpolated in the
rational chart of the ordered presentation. Install its sections as
fixed vertices on the joint translation, together with every edge
difference and every puncture difference as tests. This retains the
functions and the original graph on the new pullback.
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


namespace OnCover

variable (C : D.OnCover s z σ)

/-- A test remembers its source vertex, even if several test values coincide. -/
def constraints : I ⊕ H → J × B.ring :=
  Sum.elim (fun i => ((D.edge i).1, C.w (D.edge i).2)) D.puncture

/-- The old edge and puncture units imply separation over every point
of the original fibre. Use the inverse of `C.P.fibreEquiv` to read
the unit on that same fibre. No generic position assumption on pairs
of nonadjacent vertices is available. -/
theorem constraints_ne (x : B.Fibre) (i : I ⊕ H) :
    x (C.w (C.constraints i).1) ≠ x (C.constraints i).2 := by
  have test (a b : B.ring) (unit : IsUnit (C.P.fromSpread B.ring (a - b))) :
      x a ≠ x b := by
    let y := (C.P.fibreEquiv B.ring).symm x
    have h : IsUnit ((C.P.fibreEquiv B.ring y).toRingHom (a - b)) :=
      unit.map y.toRingHom
    have hy : C.P.fibreEquiv B.ring y = x := (C.P.fibreEquiv B.ring).apply_symm_apply x
    rw [hy, map_sub] at h
    exact sub_ne_zero.mp h.ne_zero
  cases i with
  | inl i => exact test _ _ (C.edge i)
  | inr i => exact test _ _ (C.puncture i)

/-- Only the old moving vertices change status. Their names and
coordinates are those of the old graph. -/
def pinned : B.Routes J Empty (I ⊕ H) where
  start := Empty.elim
  finish := Empty.elim
  fixed := C.w
  puncture i := (C.constraints i).2
  avoid j i := (C.constraints i).1 = j
  separate x j i h := h ▸ C.constraints_ne x i
  atC x j := σ (x (C.w j))
  path _ a := nomatch a
  cont _ a := nomatch a
  source _ a := nomatch a
  target _ a := nomatch a
  patches _ a := nomatch a
  cover _ a := nomatch a

/-- No new interpolation on the pinned vertices. -/
def pinnedBoxes (ε : ℝ) : PathBoxes C.pinned.path C.pinned.patches ε (0 + 2) where
  t i := if i = 0 then 0 else 1
  first := by simp
  last := by simp [Fin.ext_iff]
  mono := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by
        intro h
        subst j
        exact hi (le_antisymm hij (Fin.zero_le _))
      simp [hi, hj]
  z _ a := nomatch a
  r _ a := nomatch a
  positive _ a := nomatch a
  small _ a := nomatch a
  patch _ a := nomatch a
  arc _ a := nomatch a

def pinnedValue : Routes.Vertex J Empty 0 → B.ring :=
  Sum.elim C.w (fun p => nomatch p.1)

variable (ε : ℝ)

/-- Supply both fixed-section conditions of `SeedInput`. A test
in `Listed` is a right summand of `constraints`. Use
`constraints_ne` for it, retaining the cusp exception exactly. -/
theorem pinned_clear {P : PuncturedLineData B.ring} {c : B.ring}
    (listed : C.Listed P c) :
    (C.pinned.diagram (C.pinnedBoxes ε)).FixedClear P c C.pinnedValue ∧
      ∀ x : B.Fibre, ∀ j ∉ (C.pinned.diagram (C.pinnedBoxes ε)).move,
        x (C.pinnedValue j) = (C.pinned.diagram (C.pinnedBoxes ε)).fixed x j := by
  constructor
  · intro x j _ y hy
    rcases j with j | ⟨a, _⟩
    · change (y = c ∧ C.w j = c) ∨ x (C.w j) ≠ x y
      rcases listed j y hy with cusp | ⟨i, hi⟩
      · exact Or.inl cusp
      · have sep := C.constraints_ne x (Sum.inr i)
        change x (C.w (D.puncture i).1) ≠ x (D.puncture i).2 at sep
        rw [hi] at sep
        exact Or.inr sep
    · exact nomatch a
  · intro x j _
    rcases j with j | ⟨a, _⟩
    · rfl
    · exact nomatch a

/-- Reopen the original diagram on the joint pullback. Recover
endpoint and interior from their statements on every original lift
using the two fibre equivalences. For each edge and puncture, read
the corresponding test at its source using `fixed`. The result is
on the new cover with exactly the old functions. -/
theorem restore
    (R : (C.pinned.diagram (C.pinnedBoxes ε)).OnCover s z σ)
    (fixed : ∀ j, R.w (.inl j) = C.w j) :
    ∃ R' : D.OnCover s z σ, R'.P = R.P ∧ R'.w = C.w := by
  have lift_end (x : B.Fibre) (j : J) (hj : j ∉ D.move) : x (C.w j) = D.fixed x j := by
    obtain ⟨y, rfl⟩ := (C.P.fibreEquiv B.ring).surjective x
    exact C.endpoint y j hj
  have lift_int (x : B.Fibre) (j : J) (hj : j ∈ D.move) : σ (x (C.w j)) ∈ D.region x j := by
    obtain ⟨y, rfl⟩ := (C.P.fibreEquiv B.ring).surjective x
    exact C.interior y j hj
  have test (j : J) (t : I ⊕ H) (ht : (C.constraints t).1 = j) :
      IsUnit (R.P.fromSpread B.ring (C.w j - (C.constraints t).2)) := by
    rw [← fixed j]
    exact R.puncture (.inr ⟨(j, t), ht⟩)
  exact ⟨⟨C.w, R.P, R.presentation, fun x j hj => lift_end (R.P.fibreEquiv B.ring x) j hj,
    fun x j hj => lift_int (R.P.fibreEquiv B.ring x) j hj,
    fun i => test (D.edge i).1 (.inl i) rfl, fun h => test (D.puncture h).1 (.inr h) rfl⟩,
    rfl, rfl⟩

end OnCover
end SectionConjecture.LogBound.TorusCharts.Centre.Paths

end
