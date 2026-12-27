import SectionConjecture.LogBound.LeafGates.Coordinates

/-!
# From the ratings of the shots to the two matrices of a leaf

Trmean 37–109, trmark 119–145. Use the same phase and page
throughout a product. Intersect only the events of the tags that
occur in the leaf, without requiring finiteness of the tag type.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafGates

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

/-- Uniform rating of each tag separately, as supplied by `SignalAt.rates`.
The cost may depend on the tag. -/
def Rates : Prop :=
  ∀ j, ∃ c : ℝ, ∀ᶠ i in F.b.U, ℓ.Sturdy σ (F.b.t i) c (g j i)

/-- One action per tag at the given phase. -/
def play (θ : Spin) : K.GateEvaluation P (ArithmeticPlans.Action F.C) :=
  fun j => ℓ.play F.b σ (fun _ => θ) _ (g j)

variable {K F ℓ σ g}

omit [Digit] in
/-- At every rated page the totalized pilot reads the unit and its inverse. -/
theorem pilot_reads {Y : Reg ι} {A : Fleet Bool L Y} {c : ℝ}
    (h : ∀ᶠ i in F.b.U, ℓ.Sturdy σ (F.b.t i) c (A i)) :
    ∀ᶠ i in F.b.U, ∀ θ : Spin, Reads (ℓ.port σ θ) (A i)
      ((ℓ.play F.b σ (fun _ => θ) Y A).mat i) ((ℓ.play F.b σ (fun _ => θ) Y A).back i) := by
  filter_upwards [h] with i hi θ
  have t := pilot_spec (m := F.C.mood) (p := fun _ => ℓ.port σ θ)
    (A := A) (h.mono fun _ h' => (h' θ).1) (hi θ).1.qualified
  exact ⟨t.1.1.abs, t.1.2.abs, t.2.1.symm, t.2.2.symm⟩

/-- All phases at once, with the same index throughout each leaf. -/
theorem collect_reads (h : Rates K F ℓ σ g) (a : SeedLeaf P X p) :
    ∀ᶠ i in F.b.U, ∀ θ : Spin, Reads (ℓ.port σ θ) (collect K i (fun j => g j i) a)
      ((motion K (play K F ℓ σ g θ) a).mat i) ((motion K (play K F ℓ σ g θ) a).back i) := by
  induction a with
  | known =>
    exact Filter.Eventually.of_forall fun _ _ => by rw [collect, motion]; exact Reads.one
  | shot j e =>
    obtain ⟨c, hc⟩ := h j
    filter_upwards [pilot_reads (F := F) hc] with i hi θ
    rw [collect, motion]
    exact onRows_reads _ _ _ (hi θ)
  | tensor a b ha hb =>
    filter_upwards [ha, hb] with i hi hj θ
    rw [collect, motion]
    exact onRows_reads _ _ _ ((hi θ).tensor (hj θ))
  | perm e a ha =>
    filter_upwards [ha] with i hi θ
    rw [collect, motion]
    exact onRows_reads _ _ _ (hi θ)

end
end SectionConjecture.LogBound.LeafGates
