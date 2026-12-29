import SectionConjecture.LogBound.RecoveredTables.StableKeys
import SectionConjecture.LogBound.MarkedCatalogue.WindowCopies

/-!
# A common table length before the phase

Proof-PrescribedRows §§8–9. Fix a replica and its cloud. The
numbers of physical windows are bounded separately for each
request and alternative. Freeze these finitely many counts on
the cloud itself. Every later choice of phase, menu and cell
consistent with these lengths gives the same table lengths.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter JointPlan Volume Sampling RowLaws RecoveredTables

namespace WindowCopies

variable {h d : ℕ} {A : Type} [Fintype A] {U : Ultrafilter ℕ}

/-- Fix the physical lengths simultaneously, before any successful
cell or strike menu has been chosen. -/
theorem fixed (len : ℕ → Request h d → A → ℕ)
    (hp : ∀ᶠ i in U, ∀ ν a, 0 < len i ν a)
    (hb : ∀ ν a, ∃ B, ∀ᶠ i in U, len i ν a ≤ B) :
    ∃ L : Request h d → A → ℕ, (∀ ν a, 0 < L ν a) ∧ ∀ᶠ i in U, len i = L := by
  have hc (ν) (a) : ∃ m, ∀ᶠ i in U, len i ν a = m := by
    obtain ⟨B, hB⟩ := hb ν a
    have ht : ∀ᶠ i in U, ∃ m ∈ Set.Iic B, len i ν a = m :=
      hB.mono fun i hi => ⟨_, hi, rfl⟩
    obtain ⟨m, _, hm⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic B)).mp ht
    exact ⟨m, hm⟩
  choose L hL using hc
  have he : ∀ᶠ i in U, len i = L := by
    filter_upwards [eventually_all.mpr fun ν => eventually_all.mpr (hL ν)] with i hi
    exact funext fun ν => funext (hi ν)
  obtain ⟨i, hi, rfl⟩ := (hp.and he).exists
  exact ⟨_, hi, he⟩

/-- On a fixed alternative use this index order on the original
charts. Their lengths can be known only up to equality with the
frozen lengths. -/
def charts {L : A → ℕ} (hp : ∀ a, 0 < L a) (a : A) {n : ℕ} (hn : n = L a) :
    WindowCopies (length L) n :=
  hn.symm ▸ common hp a

end WindowCopies

namespace RecoveredTables.Menu.Cell

variable {Bm : Model} {h d N q : ℕ} {v : RowLaws.Batch Bm h N q} {r : Reports v}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome} {m j : ℕ} {σ : ℝ}
  {M : Menu r sel u d m j σ} {A : Type} [Fintype A]

/-- The same lengths work on every later cell. It is enough to
identify the lengths on the successful tail for this phase. -/
theorem fixed_length (e : M.Cell) {L : Request h d → A → ℕ}
    {len : ℕ → Request h d → A → ℕ} (hf : ∀ᶠ i in u.cloud, len i = L)
    (hm : ∀ᶠ i in u.cloud, u.ok m i j → ∀ ν, M.length i ν = WindowCopies.length (len i ν)) :
    e.n = fun ν => WindowCopies.length (L ν) := by
  obtain ⟨i, hi, hl, ho⟩ := ((show ∀ᶠ i in u.cloud, i ∈ e.S from e.mem).and (hf.and hm)).exists
  exact funext fun ν => (e.length i hi ν).symm.trans
    ((ho (M.ok i (e.live hi)) ν).trans (congrArg (fun f => WindowCopies.length (f ν)) hl))

end RecoveredTables.Menu.Cell
end
end SectionConjecture.LogBound
