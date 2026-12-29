import SectionConjecture.LogBound.LeafColumns.Phase

/-!
# Running the collected leaf along a phase sequence

Trwindow 209–221. The through-cloud phase at page i is used
at every shot of a tensor product. The determinant condition is
inherited from the rating of each tag.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

variable [Digit] {ι : Type} {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X]
    {p : Pile} (K : ArithmeticPlans ι)
open Filter HodgeBounds.FourierGates

variable {L : Type} [Field L] (F : Pod ι) (ℓ : PrescribedBranch L) (σ : L →+* ℂ)
    (g : K.GateEvaluation P (Fleet Bool L))
open LeafGates

/-- Action on an entire leaf, allowing a different phase on every page. -/
def follow (a : SeedLeaf P X p) (t : ι → Spin) : ArithmeticPlans.Action F.C (K.table X p) :=
  LeafPlacement.motion K (fun j => ℓ.play F.b σ t _ (g j)) a

variable {F ℓ σ K g}

omit [Digit] in
theorem shot_tracks {Y : Reg ι} {A : Fleet Bool L Y} {c : ℝ}
    (h : ∀ᶠ i in F.b.U, ℓ.Sturdy σ (F.b.t i) c (A i)) :
    Tracks F (X := Y.safe F.C.mood) (fun t => ℓ.play F.b σ t Y A) := by
  filter_upwards [h, pilot_reads (F := F) h] with i hi hi' t
  have hp := pilot_spec (m := F.C.mood) (p := fun j => ℓ.port σ (t j))
    (A := A) (h.mono fun j hj => (hj (t j)).1) (hi (t i)).1.qualified
  refine ⟨hp.2.1.trans (hi' (t i)).mat, hp.2.2.trans (hi' (t i)).back, ?_⟩
  have he : (ℓ.play F.b σ t Y A).mat i = (ℓ.port σ (t i)).evalM (A i).val := hp.2.1
  rw [he]
  exact (hi (t i)).2

theorem tracks (h : Rates K F ℓ σ g) (a : SeedLeaf P X p) :
    Tracks F (follow K F ℓ σ g a) := by
  induction a with
  | known =>
    unfold follow
    simp only [LeafPlacement.motion]
    exact Tracks.identity ..
  | shot j e =>
    obtain ⟨_, hj⟩ := h j
    unfold follow
    simp only [LeafPlacement.motion]
    exact Tracks.rows (shot_tracks (F := F) hj) _
  | tensor a b ha hb =>
    unfold follow
    simp only [LeafPlacement.motion]
    exact (ha.tensor hb).rows _
  | perm e a ha =>
    unfold follow
    simp only [LeafPlacement.motion]
    exact ha.rows _

end
end SectionConjecture.LogBound.LeafColumns
