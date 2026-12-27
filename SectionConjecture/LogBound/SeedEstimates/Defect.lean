import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DefectBounds

/-!
# Self-defect simultaneously in all block states

Proof-SeedSquare. A cap and the two vanishing self-defects along
each sequence of labels give uniform estimates over all labels.
The labels include both phases and the full sector data. Testing
each fixed phase in isolation would give no common threshold.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open LimitStates Schanuel.MovingFlags

private theorem uniform_choices {α : Type*} {l : Filter α} {X : α → Type*}
    (hx : ∀ i, Nonempty (X i)) {P : ∀ i, X i → Prop}
    (h : ∀ x : ∀ i, X i, ∀ᶠ i in l, P i (x i)) :
    ∀ᶠ i in l, ∀ v, P i v := by
  classical
  have sel (i) : ∃ v, P i v → ∀ x, P i x := by
    by_cases hi : ∀ x, P i x
    · exact ⟨(hx i).some, fun _ => hi⟩
    obtain ⟨x, hbad⟩ := not_forall.mp hi
    exact ⟨x, fun hv => (hbad hv).elim⟩
  choose x fx using sel
  exact (h x).mono fx

variable [Digit] [Arena.Facts] {α : Type*} {A : Batch α} {K : LogScale A.U}
    {B : Type} [Fintype B] {ι : B → Type}
    {R : α → B → ℕ → Type} {Θ : α → Type}
    {T η : ℝ} {song : ∀ i, Θ i → BlockStates ι (R i) (A.arena i)}

/-- Apply the macroscopic criterion for liveness to an arbitrary
choice of phase, region and grade on a fixed block. Only the
outer block index is intersected over a finite set. -/
theorem eventually_still (tr : A.Trace K) (hη : 0 < η)
    (hθ : ∀ i, Nonempty (Θ i)) (hR : ∀ i b, Nonempty (R i b 0))
    (live : ∀ b (θ : ∀ i, Θ i) (r : α → Region) (g : ∀ i, R i b (r i).len),
      let x : Raw A (fun i => ι b × Bool → Word (r i)) := fun i => song i (θ i) b (r i) (g i)
      Raw.Caps 0 T x ∧ x.Live) :
    ∀ᶠ i in A.U, ∀ θ, (song i θ).Still T (η * Real.log (K.height i)) := by
  classical
  let X (b : B) (i : α) := Θ i × Σ r : Region, R i b r.len
  have hx (b i) : Nonempty (X b i) :=
    ⟨(hθ i).some, Region.point 0, by simpa using (hR i b).some⟩
  have hb (b) : ∀ᶠ i in A.U, ∀ x : X b i, Arena.Tame 0 T (η * Real.log (K.height i))
      (song i x.1 b x.2.1 x.2.2) := by
    apply uniform_choices (hx b)
    intro x
    exact (DigitWindows.tame_iff tr).mpr
      (live b (fun i => (x i).1) (fun i => (x i).2.1) (fun i => (x i).2.2)) η hη
  filter_upwards [eventually_all.mpr hb] with i hi θ b r g
  exact hi b ⟨θ, r, g⟩

end
end SectionConjecture.LogBound.SeedEstimates
