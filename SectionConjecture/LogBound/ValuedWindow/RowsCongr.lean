import SectionConjecture.LogBound.ValuedWindow.Joint

/-!
# Carry the row witnesses over to an eventually equal block

`blueprint/Proof-PrescribedRows.md` §12 (at commit 28b700a1) and issue #1952.
A lookup obtained by registering a raw trial observes the same blocks on the
successful tail of the cloud ultrafilter. Every field of `Rows` that mentions
the blocks is an eventual statement, so the rows carry over, with the same
actual values, receiver samples and reading functions.
-/

namespace SectionConjecture.LogBound.ValuedWindow

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel Schanuel.Presentation Schanuel.Pairing PadicSchanuel.LocalWeights Filter

variable {α : Type} {u v : Term α} {n : ℕ} {p : ℝ}
  {l h d j : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Hubs.Lists l h d U ok} {w : ∀ i ν, UnitGrid.Torus l (L.dim i ν)}
  {ν : Request h d} {k : Test} {b b' : ℕ → Signed.Block n}

variable [HasFullValueGroup] [ValuedLatticeLaws] [Presentation.Sound]
  {β : Type} {x y : Term β} {m : ℝ}
  {a : Fin n → Reading u v p} {c : Fin n → WindowPrice.Reading x y m} {t z : ℝ}

/-- Carry the row witnesses over to a block sequence that agrees with `b`
on the cloud ultrafilter. The actual values, the receiver samples and the
reading functions are unchanged. The complex samples, the matched rows, the
one-sided H comparison and the two bounds are restricted to the tail on
which the blocks agree.
See `blueprint/Proof-PrescribedRows.md` §12 (at commit 28b700a1) and #1952. -/
def Rows.congrBlock (R : Rows L j w ν k b a c t z) (hb : b =ᶠ[U] b') :
    Rows L j w ν k b' a c t z where
  actual := R.actual
  receiver := R.receiver
  source f := by
    obtain ⟨g, hg, hs⟩ := R.source f
    exact ⟨g, hg, by filter_upwards [hs, hb] with i hi he; rwa [← he]⟩
  ordinary hk f := by
    filter_upwards [R.ordinary hk f, hb] with i hi he
    rwa [← he]
  upper hk := by
    filter_upwards [R.upper hk, hb] with i hi he
    rwa [← he]
  negative f := by
    filter_upwards [R.negative f, hb] with i hi he
    rwa [← he]
  finite f := by
    obtain ⟨C, hC⟩ := R.finite f
    exact ⟨C, by filter_upwards [hC, hb] with i hi he; rwa [← he]⟩
  infinite f := by
    obtain ⟨C, hC⟩ := R.infinite f
    exact ⟨C, by filter_upwards [hC, hb] with i hi he; rwa [← he]⟩

/-- The carried rows have the same actual values.
See `blueprint/Proof-PrescribedRows.md` §12 (at commit 28b700a1) and #1952. -/
@[simp]
theorem Rows.congrBlock_actual (R : Rows L j w ν k b a c t z) (hb : b =ᶠ[U] b') :
    (R.congrBlock hb).actual = R.actual :=
  rfl

/-- Rows exist for one block sequence exactly when they exist for another
one that agrees with it at the successful indices of the cloud ultrafilter.
The first condition of `Chosen` puts the successful indices in the ultrafilter.
See `blueprint/Proof-PrescribedRows.md` §12 (at commit 28b700a1) and #1952. -/
theorem Rows.nonempty_congr (hu : L.Chosen j w) (hb : ∀ᶠ i in U, ok i j → b i = b' i) :
    Nonempty (Rows L j w ν k b a c t z) ↔ Nonempty (Rows L j w ν k b' a c t z) :=
  have he : b =ᶠ[U] b' := (hu.and hb).mono fun _ hi => hi.2 hi.1.1
  ⟨fun ⟨R⟩ => ⟨R.congrBlock he⟩, fun ⟨R⟩ => ⟨R.congrBlock he.symm⟩⟩

end
end SectionConjecture.LogBound.ValuedWindow
