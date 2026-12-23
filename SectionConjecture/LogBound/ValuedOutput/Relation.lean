import SectionConjecture.LogBound.Output.Direct
import SectionConjecture.LogBound.ValuedStack.Outputs
import SectionConjecture.LogBound.ValuedPivot.Display

/-!
# One solution relation for the two valued outputs

Lemma 22.2 (`lem:pivot`) at p. We use the original four-input
matrix. The two baseline scores and the repeated leaf coordinates
are retained in both port placements.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedOutput

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open scoped Classical

open Pivot Stack Stack.Window Schanuel.Pairing

variable [HasFullValueGroup]

open Output (image image_sol back)

variable {α X : Type} [Fintype X] [DecidableEq X]
  {B : Bank X} {t : ℝ} {A C : Branch α}

variable (T : Window B t A C) (L : Bool → (Matrix X X ℂ)ˣ) (Z : Matrix X X ℂ)

/-- Baseline at the specified score, before projection. -/
def baseline (b : Bool) : PP X := B.W.gen.pp.shiftₚ t (T.floor b)

/-- The unique output of an assigned baseline. -/
def value (b : Bool) (v : B.Leg → ℂ) : X → ℂ :=
  (HasFullValueGroup.exp (T.floor b / t) : ℂ) • (B.W.gen.mat *ᵥ v)

/-- A baseline is evaluated exactly at its column score. -/
theorem baseline_sol (b : Bool) (v : B.Leg → ℂ) (x : X → ℂ) :
    (baseline T b).Sol v x ↔ value T b v = x := by
  unfold baseline PP.shiftₚ
  rw [PP.sol_push]
  simp only [PP.sol_pp, dilation_mulVecₚ, exists_eq_left']
  rfl

/-- Values of the two terms on the indicated leaf ports. -/
def assigned (u : Cols A C → B.Leg → ℂ) (j : A.L ⊕ C.L) : X → ℂ :=
  T.sources.valueₚ t (labels A C j) (u (.inl j))

/-- The same relation on synchronized inputs for both placements. -/
def relation (u : Cols A C → B.Leg → ℂ) (z : Bool × X → ℂ) : Prop :=
  ∃ x y, A.Sol (assigned T u ∘ Sum.inl) x ∧ C.Sol (assigned T u ∘ Sum.inr) y ∧
    T.evaluate L Z x y (fun b => value T b (u (.inr b))) = z

/-- A realization on the specified ports with this exact solution relation. -/
structure Realizes (p : PP (Bool × X)) where
  slots : Slots B.W.gen.portLayout p.portLayout (Cols A C)
  sol : ∀ v z, p.Sol v z ↔ relation T L Z (fun j => v ∘ slots.pick j) z

private theorem leaf_eq (v : B.Port (Cols A C) → ℂ) :
    T.originalsₚ v = assigned T (fun j => v ∘ B.pin j) := by
  funext j
  change (T.V (labels A C j).1).val *ᵥ
    ((HasFullValueGroup.exp ((labels A C j).2 / t) : ℂ) • (B.W.gen.mat *ᵥ (v ∘ B.pin (.inl j)))) =
    (HasFullValueGroup.exp ((labels A C j).2 / t) : ℂ) •
      (((T.V (labels A C j).1).val * B.W.gen.mat) *ᵥ (v ∘ B.pin (.inl j)))
  rw [mulVec_smul, mulVec_mulVec]

/-- Realization on the compact matrix with synchronized labels. -/
def compact : Realizes T L Z (T.fullₚ L Z) where
  slots := placement B (Cols A C)
  sol v z := by
    erw [T.full_solₚ, leaf_eq]
    rfl

private def baseSlots :
    Slots B.W.gen.portLayout ((baseline T false).sum (baseline T true)).portLayout Bool :=
  let E := Slots.append (baseline T false) (baseline T true)
    (Slots.single B.W.gen.portLayout) (Slots.single B.W.gen.portLayout)
  let e : Bool ≃ Unit ⊕ Unit := Equiv.boolEquivPUnitSumPUnit
  { pick := E.pick ∘ e
    inj := E.inj.comp (e.prodCongr (Equiv.refl B.Leg)).injective
    loc b := E.loc (e b) }

variable (D : ValuedDisplay T.sources t A) (E : ValuedDisplay T.sources t C)

/-- In the second placement the two operand presentations need only
have the pointwise solution rules on their own original ports. -/
def separate : PP (Bool × X) :=
  image T L Z D.pp E.pp (baseline T false) (baseline T true)

/-- Realization on the independent sum followed by the final linear image. -/
def tagged : Realizes T L Z (separate T L Z D E) where
  slots := Slots.append (D.pp.sum E.pp) ((baseline T false).sum (baseline T true))
    (Slots.append D.pp E.pp D.slots E.slots) (baseSlots T)
  sol v z := by
    unfold separate
    erw [image_sol]
    simp only [D.sol, E.sol]
    constructor
    · rintro ⟨x, y, f, hx, hy, hf, hg, he⟩
      let a := v ∘ back D.pp E.pp (baseline T false) (baseline T true)
      have h : (fun b => value T b (a ∘ (baseSlots T).pick b)) = f := by
        funext b
        cases b
        · exact (baseline_sol T false (a ∘ (baseSlots T).pick false) _).mp hf
        · exact (baseline_sol T true (a ∘ (baseSlots T).pick true) _).mp hg
      rw [← h] at he
      exact ⟨x, y, hx, hy, he⟩
    · rintro ⟨x, y, hx, hy, he⟩
      let a := v ∘ back D.pp E.pp (baseline T false) (baseline T true)
      exact ⟨x, y, fun b => value T b (a ∘ (baseSlots T).pick b), hx, hy,
        (baseline_sol T false (a ∘ (baseSlots T).pick false) _).mpr rfl,
        (baseline_sol T true (a ∘ (baseSlots T).pick true) _).mpr rfl, he⟩

end
end SectionConjecture.LogBound.ValuedOutput
