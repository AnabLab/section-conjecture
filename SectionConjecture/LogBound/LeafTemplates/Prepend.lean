import SectionConjecture.LogBound.LeafTemplates.Display

/-!
# Prepending one heated digit

Proof-TemplateProducts §4. Undo exactly the tuple permutation of
the template product when appending the rest of the digits.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds TapTemplates ValuedProducts
open AdmissibleGate AdmissibleGate.PermTrace
open scoped Alphabet

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι}
    {X Y Z : Safe C.mood}

variable {u : List ℝ} (x : ℝ)

private theorem cons {D : Fin u.length → Safe C.mood} :
    Exchange (C.ghz X 0 x ⊠ templates C D u.get)
      (templates C (Fin.cons X D) (x :: u).get) := by
  have h : Exchange (C.ghz ((Fin.cons X D : Fin (u.length + 1) → Safe C.mood) 0) 0 x ⊠
      templates C (Fin.tail (Fin.cons X D : Fin (u.length + 1) → Safe C.mood)) u.get)
      (templates C (Fin.cons X D) (x :: u).get) := by
    rw [templates]
    exact ⟨_, rfl⟩
  rw [Fin.cons_zero, Fin.tail_cons] at h
  exact h

/-- A template of width `x` adds one warm register. -/
theorem Prefixes.digit (h : X.Warm) : Prefixes (C.ghz X 0 x) [x] := by
  intro Y y v hy
  obtain ⟨D, B, hd, he⟩ := hy
  refine ⟨Fin.cons X D, B, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact h
    | succ j => simpa only [Fin.cons_succ] using hd j
  · exact (((cons (C := C) (X := X) (u := v) (D := D) x).symm.prod
      (Exchange.refl (hallO C B))).trans (Exchange.assoc ..)).trans ((Exchange.refl _).prod he)

end
end SectionConjecture.LogBound.LeafTemplates
