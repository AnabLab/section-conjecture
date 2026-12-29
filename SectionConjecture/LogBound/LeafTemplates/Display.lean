import SectionConjecture.LogBound.LeafTemplates.Exchange

/-!
# Templates with a trailing origin

Proof-TemplateProducts §§3–4. Keep all passive registers in one
origin. The list of widths is ordered, so the same positions can
later be used in the receiver and in the digit chords.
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

/-- A product of templates with the given widths, in some row
coordinates and with an extra origin for all unused factors. -/
def Displays (x : Hall C X) (u : List ℝ) : Prop :=
  ∃ (D : Fin u.length → Safe C.mood) (B : Safe C.mood), (∀ j, (D j).Warm) ∧
    Exchange (templates C D u.get ⊠ hallO C B) x

variable {x : Hall C X} {y : Hall C Y} {u v : List ℝ}

theorem Displays.move (h : Displays x u) (e : Exchange x y) : Displays y u := by
  obtain ⟨D, B, hd, he⟩ := h
  exact ⟨D, B, hd, he.trans e⟩

theorem Displays.origin (C : PriceSystem ι) (X : Safe C.mood) : Displays (hallO C X) [] := by
  let D : Fin 0 → Safe C.mood := Fin.elim0
  refine ⟨D, X, fun j => Fin.elim0 j, ?_⟩
  let e : ∀ i, (row D ◇ X) i ≃ X i :=
    fun _ => (Equiv.ofUnique _ PUnit.{1}).prodCongr (Equiv.refl _) |>.trans (Equiv.punitProd _)
  refine ⟨e, ?_⟩
  change run (AdmissibleGate.perm e) (hallO C (row D) ⊠ hallO C X) = _
  rw [← Hall.hallO_pair, run_perm_hallO]

/-- All origin factors can be retained, without adding a digit. -/
theorem Displays.extra (h : Displays x u) (Y : Safe C.mood) :
    Displays (x ⊠ hallO C Y) u := by
  obtain ⟨D, B, hd, he⟩ := h
  refine ⟨D, B ◇ Y, hd, ?_⟩
  rw [Hall.hallO_pair]
  exact (Exchange.unassoc ..).trans (he.prod (Exchange.refl _))

/-- A point contributes its ordered list to any later tensor product. -/
def Prefixes (x : Hall C X) (u : List ℝ) : Prop :=
  ∀ ⦃Y : Safe C.mood⦄ ⦃y : Hall C Y⦄ ⦃v : List ℝ⦄, Displays y v → Displays (x ⊠ y) (u ++ v)

theorem Prefixes.finish (h : Prefixes x u) : Displays x u := by
  have h' := (h (Displays.origin C unitR)).move (Exchange.right x)
  rwa [List.append_nil] at h'

theorem Prefixes.origin (C : PriceSystem ι) (X : Safe C.mood) : Prefixes (hallO C X) [] :=
  fun _ _ _ h => (h.extra X).move (Exchange.swap ..)

theorem Prefixes.prod (h : Prefixes x u) (k : Prefixes y v) :
    Prefixes (x ⊠ y) (u ++ v) := by
  intro Z z w hz
  rw [List.append_assoc]
  exact (h (k hz)).move (Exchange.unassoc ..)

theorem Prefixes.permute (h : Prefixes x u) (e : ∀ i, X i ≃ Y i) :
    Prefixes (run (AdmissibleGate.perm e : X ⇝ Y) x) u :=
  fun _ _ _ k => (h k).move (Exchange.prod ⟨e, rfl⟩ (Exchange.refl _))

end
end SectionConjecture.LogBound.LeafTemplates
