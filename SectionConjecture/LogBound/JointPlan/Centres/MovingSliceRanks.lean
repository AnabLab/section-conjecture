import SectionConjecture.LogBound.JointPlan.Centres.MovingRanks
import SectionConjecture.LogBound.PeriodFlags.JetCoordinateCuts

/-!
# The dimension of a moving slice from the central target

Read the entire pair of coordinates P,D at once. Its image on the
preliminary slice is the target cut. The kernel is the fourth stage
of the moving chain, independently of the chosen preliminary mode.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Matrix Module
open SectionConjecture.LogBound.PeriodFlags (Ix jetCut mem_jetCut)

variable {W : FI} {h d R : ℕ} {band : CentralBand} (a : WireSide W h d R band)

private def readPair : (W.α → ℂ) →ₗ[ℂ] (Ix h d R → ℂ) :=
  (LinearMap.funLeft ℂ ℂ (fun j => Sum.inr j)).comp
    (a.basis.project.map (Int.cast : ℤ → ℂ)).mulVecLin

private theorem readPair_vector (z : a.source.forgotten.α → ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) :
    a.readPair (a.basis.movingVector z P D) = Sum.elim P D := by
  rw [readPair, LinearMap.comp_apply, Matrix.mulVecLin_apply, a.basis.project_movingVector] <;> rfl

set_option maxHeartbeats 400000 in
theorem movingIntersection_target (F : BlockFrame W.α) (T : Tape ℂ (Ix h d R))
    (read : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ F.tape r) ↔ Sum.elim P D ∈ T r)
    (r q : ℤ) (m : Preliminary) (hq : (a.movingChain q : Set (W.α → ℂ)) = a.movingSlice m) :
    a.movingIntersection F r q = finrank ℂ (a.forgottenTape F r) +
      finrank ℂ (T r ⊓ jetCut h d R m : Submodule ℂ (Ix h d R → ℂ)) := by
  let L := F.tape r ⊓ a.movingChain q
  have mem (x : W.α → ℂ) : x ∈ a.movingChain q ↔
      ∃ z P D, x = a.basis.movingVector z P D ∧ P ∈ m.polySpace h d := by
    change x ∈ (a.movingChain q : Set (W.α → ℂ)) ↔ _
    rw [hq] <;> rfl
  have image : L.map a.readPair = T r ⊓ jetCut h d R m := by
    ext x
    rw [Submodule.mem_inf, mem_jetCut]
    constructor
    · rintro ⟨w, ⟨hw, hm⟩, rfl⟩
      obtain ⟨z, P, D, rfl, hp⟩ := (mem w).mp hm
      rw [a.readPair_vector]
      exact ⟨(read r P D).mp ⟨z, hw⟩, hp⟩
    · rintro ⟨hx, hp⟩
      have e : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by
        funext i
        cases i <;> rfl
      obtain ⟨z, hz⟩ := (read r (x ∘ Sum.inl) (x ∘ Sum.inr)).mpr (by rw [e]; exact hx)
      exact ⟨_, ⟨hz, (mem _).mpr ⟨z, x ∘ Sum.inl, x ∘ Sum.inr, rfl, hp⟩⟩,
        (a.readPair_vector z (x ∘ Sum.inl) (x ∘ Sum.inr)).trans e⟩
  have ker : L ⊓ LinearMap.ker a.readPair = F.tape r ⊓ a.movingChain 4 := by
    ext x
    change (x ∈ F.tape r ∧ x ∈ a.movingChain q) ∧ a.readPair x = 0 ↔
      x ∈ F.tape r ∧ x ∈ (a.movingChain 4 : Set (W.α → ℂ))
    rw [mem, a.movingChain_four]
    constructor
    · rintro ⟨⟨hx, z, P, D, rfl, _⟩, e⟩
      rw [a.readPair_vector] at e
      have hp : P = 0 := funext fun i => congrFun e (.inl i)
      have hd : D = 0 := funext fun i => congrFun e (.inr i)
      exact ⟨hx, z, by rw [hp, hd]⟩
    · rintro ⟨hx, z, rfl⟩
      refine ⟨⟨hx, z, 0, 0, rfl, Submodule.zero_mem _⟩, ?_⟩
      rw [a.readPair_vector]
      funext i
      cases i <;> rfl
  have dim := RankTests.rank_loss L a.readPair
  rw [image, ker] at dim
  rw [← a.movingIntersection_four F r]
  change finrank ℂ L = finrank ℂ (F.tape r ⊓ a.movingChain 4 : Submodule ℂ _) + _
  omega

/-- A common kernel dimension and the three ordinary target dimensions
suffice. No location, logarithm or auxiliary extension is used. -/
theorem movingIntersection_target_eq (F G : BlockFrame W.α) (T U : Tape ℂ (Ix h d R))
    (read : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ F.tape r) ↔ Sum.elim P D ∈ T r)
    (read' : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ G.tape r) ↔ Sum.elim P D ∈ U r)
    (hk : ∀ r, finrank ℂ (a.forgottenTape F r) = finrank ℂ (a.forgottenTape G r))
    (dim : ∀ m r, finrank ℂ (T r ⊓ jetCut h d R m : Submodule ℂ (Ix h d R → ℂ)) =
      finrank ℂ (U r ⊓ jetCut h d R m : Submodule ℂ (Ix h d R → ℂ)))
    (r q : ℤ) (lo : 1 ≤ q) (hi : q ≤ 4) :
    a.movingIntersection F r q = a.movingIntersection G r q := by
  have aux (m : Preliminary) (e : (a.movingChain q : Set (W.α → ℂ)) = a.movingSlice m) :
      a.movingIntersection F r q = a.movingIntersection G r q := by
    rw [a.movingIntersection_target F T read r q m e,
      a.movingIntersection_target G U read' r q m e, hk, dim]
  interval_cases q
  · exact aux .full a.movingChain_one
  · exact aux .constant a.movingChain_two
  · exact aux .zero a.movingChain_three
  · rw [a.movingIntersection_four, a.movingIntersection_four, hk]

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
