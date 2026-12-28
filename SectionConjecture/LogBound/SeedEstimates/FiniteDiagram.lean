import SectionConjecture.LogBound.SeedEstimates.RelationIssue

/-!
# The finite relation before observation

Trmark 298–318 and basischange 70–105. Form the relation on the two
ends of the issued diagram by the four operations of the source recipe.
Each step covers the target and is single-valued wherever defined.
The charts can therefore be chosen before any analytic measurement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open DigitWindows
open scoped Grid Alphabet

/-- A partially defined additive function covering the output. -/
structure FiniteDiagram (A B : PairedData) where
  holds : A.W → B.W → Prop
  zero : holds 0 0
  sub : ∀ {x y u v}, holds x y → holds u v → holds (x - u) (y - v)
  onto : ∀ y, ∃ x, holds x y
  unique : ∀ y, holds 0 y → y = 0

namespace FiniteDiagram

variable {A B C D E : PairedData}

/-- A seed in its nominated coordinates. -/
def single (A : PairedData) : FiniteDiagram A A where
  holds := Eq
  zero := rfl
  sub h k := congrArg₂ (· - ·) h k
  onto y := ⟨y, rfl⟩
  unique _ e := e.symm

/-- The cold summand covers the whole target, even if the numerator
is not surjective at the issued level. -/
def row (r : FiniteDiagram A B) (f : B.W →+ C.W) : FiniteDiagram (A.prod C) C where
  holds x z := ∃ v, r.holds x.1 v ∧ f v + x.2 = z
  zero := ⟨0, r.zero, by simp⟩
  sub := by
    rintro x y u v ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p - q, r.sub hp hq, by rw [map_sub]; exact sub_add_sub_comm ..⟩
  onto z := ⟨(0, z), 0, r.zero, by simp⟩
  unique := by
    rintro z ⟨p, hp, rfl⟩
    simp [r.unique _ hp]

/-- The hot summand records the entire argument of the arrow. -/
def col (r : FiniteDiagram A B) (f : C.W →+ B.W) : FiniteDiagram (C.prod A) C where
  holds x z := x.1 = z ∧ r.holds x.2 (f z)
  zero := ⟨rfl, by simpa using r.zero⟩
  sub := by
    rintro x y u v ⟨rfl, hp⟩ ⟨rfl, hq⟩
    exact ⟨rfl, by rw [map_sub]; exact r.sub hp hq⟩
  onto z := by
    obtain ⟨x, h⟩ := r.onto (f z)
    exact ⟨(z, x), rfl, h⟩
  unique _ h := h.1.symm

/-- The output order is the one supplied by the merge of the two bands. -/
def sum (r : FiniteDiagram A B) (s : FiniteDiagram C D)
    (m : B.W × D.W →+ E.W) (hm : Function.Surjective m) :
    FiniteDiagram (A.prod C) E where
  holds x z := ∃ v w, r.holds x.1 v ∧ s.holds x.2 w ∧ m (v, w) = z
  zero := ⟨0, 0, r.zero, s.zero, m.map_zero⟩
  sub := by
    rintro x y u v ⟨p, q, hp, hq, rfl⟩ ⟨p', q', hp', hq', rfl⟩
    exact ⟨p - p', q - q', r.sub hp hp', s.sub hq hq', map_sub m (p, q) (p', q')⟩
  onto z := by
    obtain ⟨⟨p, q⟩, rfl⟩ := hm z
    obtain ⟨x, h⟩ := r.onto p
    obtain ⟨u, k⟩ := s.onto q
    exact ⟨(x, u), p, q, h, k, rfl⟩
  unique := by
    rintro z ⟨p, q, hp, hq, rfl⟩
    rw [r.unique _ hp, s.unique _ hq]
    exact m.map_zero

/-- Read the root in the display coordinates, without a new source. -/
def display (r : FiniteDiagram A B) (w : C.W →+ B.W) (hw : Function.Injective w) :
    FiniteDiagram A C where
  holds x y := r.holds x (w y)
  zero := by rw [map_zero]; exact r.zero
  sub h k := by rw [map_sub]; exact r.sub h k
  onto y := r.onto (w y)
  unique y h := hw ((r.unique _ h).trans w.map_zero.symm)

/-- The two maps and the charts are fixed by the finite instruction alone. -/
theorem issue (r : FiniteDiagram A B) :
    ∃ (C : PairedData) (q : A.W →+ C.W) (j : B.W →+ C.W) (φ : DigitWindows.Pattern A.X B.X),
      Function.Surjective q ∧ Function.Injective j ∧
        (∀ x y, r.holds x y ↔ q x = j y) ∧ IssuedCharts.Presents A B C q j φ := by
  let H : AddSubgroup (A.W × B.W) :=
    { carrier := {z | r.holds z.1 z.2}
      zero_mem' := r.zero
      neg_mem' := by
        intro x h
        change r.holds (-x.1) (-x.2)
        simpa using r.sub r.zero h
      add_mem' := by
        intro x y h k
        change r.holds (x.1 + y.1) (x.2 + y.2)
        simpa using r.sub h (r.sub r.zero k) }
  exact IssuedCharts.of_relation A B H r.onto r.unique

end FiniteDiagram
end SectionConjecture.LogBound.SeedEstimates.M5
