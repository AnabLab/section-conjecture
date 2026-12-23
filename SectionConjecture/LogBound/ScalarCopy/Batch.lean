import SectionConjecture.LogBound.ScalarCopy.Bundle

/-!
# The scalar inclusion for a weighted family

Lemma 17.3. The entire ensemble is chosen using the first register.
The second register inherits the grid, exponents and the averaging
measure. Local side conditions can be retained when choosing the family.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows Shear Register

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]
variable {f : ∀ j, B j →+ A j} {I J : FI}

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]

open PadCalculus Availability Active
variable {u v : ℕ → ℕ} {c : ℕ}

namespace Labels

/-- A finite weighted sample presented by grids on the first list.
Indices beyond the support repeat arbitrary entries. -/
structure Batch [M : World] [Arith M] [BandRules M]
    (p : Labels f I J) (u : ℕ → ℕ) (i : ★ ℕ) (c : ℕ) where
  [fi : Finite (columns I).E]
  [fj : Finite (columns J).E]
  grids : ℕ → p.Full u i c
  n : ℕ
  weight : Fin n → ℝ
  nonneg : ∀ j, 0 ≤ weight j
  total : ∑ j, weight j = 1

variable {p : Labels f I J}

section
variable [M : World] [Arith M] [BandRules M] {i : ★ ℕ} (s : p.Batch u i c)

/-- Read the same sampled family on both lists. -/
def Batch.bundle : Bundle A B u i :=
  let _ := s.fi
  let _ := s.fj
  ⟨fun j => (s.grids j).point, s.n, s.weight, s.nonneg, s.total⟩

/-- There is no dependence on the requested subgroup or the time. -/
theorem Batch.arrow (h : p.Commutes i) (j : ℕ) :
    Arr (twiceMap f i) (s.bundle.points j).Y (s.bundle.points j).X := by
  let _ := s.fi
  let _ := s.fj
  exact (s.grids j).arrow h
end

variable {U : Ultrafilter (Stage u v c)} (hU : Tendsto Stage.world U.toFilter World.good)
variable {P : Product A B u v c}

/-- An ensemble is measured on these labels at almost every stage. -/
def Drawn (p : Labels f I J) (P : Product A B u v c) (U : Ultrafilter (Stage u v c)) :=
  ∀ᶠ q in U.toFilter, ∃ s : Batch (M := q.world) p u q.i c,
    let : World := q.world
    piece P q = s.bundle

include hU in
/-- The morphism needed to apply the product calculation to every flag. -/
theorem Drawn.compatible (d : p.Drawn P U) :
    ∀ᶠ q in U.toFilter, P.Compatible f q := by
  filter_upwards [d, hU.eventually p.commutes] with q h e
  let : World := q.world
  obtain ⟨s, hs⟩ := h
  intro j
  change Arr _ ((piece P q).points j.val).Y ((piece P q).points j.val).X
  rw [show piece P q = s.bundle from hs]
  exact s.arrow (e q.i) _

/-- Assemble the first-list choices without losing any further
joint condition on the stage data, for instance a finite set of
cost inequalities. -/
theorem select (p : Labels f I J)
    (ok : ∀ q : Stage u v c, Batch (M := q.world) p u q.i c → Prop)
    (h : ∀ᶠ q in U.toFilter, ∃ s, ok q s) :
    ∃ P : Product A B u v c, p.Drawn P U ∧
      ∀ᶠ q in U.toFilter, ∃ s : Batch (M := q.world) p u q.i c,
        let : World := q.world
        ok q s ∧ piece P q = s.bundle := by
  have e : ∀ᶠ q in U.toFilter, ∃ b : Bundle (M := q.world) A B u q.i,
      ∃ s : Batch (M := q.world) p u q.i c,
        let : World := q.world
        ok q s ∧ b = s.bundle := by
    filter_upwards [h] with q hq
    let : World := q.world
    obtain ⟨s, hs⟩ := hq
    exact ⟨s.bundle, s, hs, rfl⟩
  obtain ⟨P, a⟩ := selections (fun q b =>
    let : World := q.world
    ∃ s, ok q s ∧ b = s.bundle) e
  refine ⟨P, ?_, a⟩
  filter_upwards [a] with q hq
  obtain ⟨s, _, eq⟩ := hq
  exact ⟨s, eq⟩

end Labels

end
end SectionConjecture.LogBound.ScalarCopy
