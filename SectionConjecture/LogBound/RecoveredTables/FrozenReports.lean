import SectionConjecture.LogBound.RecoveredTables.FixedLengths
import SectionConjecture.LogBound.MarkedCatalogue.BlockCopies

/-!
# Reports on fixed lengths

Proof-PrescribedRows §§8–9. Lengths may be chosen before the
order and the strike. A bound on the issued length alone already
bounds every physical length on the same cloud.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.WindowCopies

noncomputable section

open Filter

variable {A : Type} [Fintype A] {h d N : ℕ} {U : Ultrafilter ℕ}

/-- Each positive physical length divides the length on the issued list. -/
theorem le_length {len : A → ℕ} (hp : ∀ a, 0 < len a) (a : A) :
    len a ≤ length len :=
  Nat.le_of_dvd (positive hp) (Finset.dvd_prod_of_mem len (Finset.mem_univ a))

/-- Choose the lengths before any subsequent cell selection. -/
theorem fixed_of_issued (len : ℕ → Request h d → A → ℕ) (C : ℕ)
    (hb : ∀ᶠ i in U, ∀ ν, (∀ a, 0 < len i ν a) ∧ length (len i ν) ≤ C) :
    ∃ L : Request h d → A → ℕ, (∀ ν a, 0 < L ν a) ∧ ∀ᶠ i in U, len i = L := by
  refine fixed len (hb.mono fun i hi ν => (hi ν).1) ?_
  intro ν a
  exact ⟨C, hb.mono fun i hi => (le_length (hi ν).1 a).trans (hi ν).2⟩

variable {len L : A → ℕ}

/-- A choice of chart indices for the issued length, made from the
physical lengths and independent of the sample. -/
def issued (hp : ∀ a, 0 < L a) (hm : length L = N) (a : A) : WindowCopies N (L a) :=
  hm ▸ common hp a

/-- Use the same enumeration after transporting the two lengths. -/
theorem block_issued (hl : len = L) (hp : ∀ a, 0 < len a) (hp' : ∀ a, 0 < L a)
    (hm : length len = N) (hm' : length L = N) (a : A) (b : Signed.Block (len a)) :
    (hm ▸ (common hp a).block b : Signed.Block N) =
      (issued hp' hm' a).block (congrFun hl a ▸ b) := by
  subst L
  subst N
  rfl

end
end SectionConjecture.LogBound.WindowCopies
