import SectionConjecture.LogBound.PeriodBoxes.Coordinates
import SectionConjecture.LogBound.ReceiverCost.Ground

/-!
# One box width for all marked closed samples

Proposition 12.1 (`prop:two`) and the initial draw of Section 23.8.
The conditional ground law is fixed before the count of good labels.
-/

namespace SectionConjecture.LogBound.PeriodBoxes

noncomputable section

open SAV OAI.NumberTheory.Transcendence
open MeasureTheory ProbabilityTheory
open PeriodBounds PeriodBounds.ReturnBounds PeriodBounds.ExactCosts Arith
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark Topology Filter JointPlan ReceiverCost AffinePackets
open scoped Classical

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {h : ℕ}
  {W : Set ((model A).pt (base F ℂ))}

/-- Coordinates and an inner box at the fixed ground embedding. -/
structure Box (A : AbVar F) (h : ℕ) (W : Set ((model A).pt (base F ℂ))) where
  c : Coordinates A h
  q : ℕ
  small : ∀ x, box q (c.loc x) → points A ℂ x ∈ W

/-- Fix the box even before the division levels and sample fields. -/
theorem chooseBox {a : ℕ} (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞))
    (hw : W ∈ 𝓝 0) : Nonempty (Box A (2 * a) W) := by
  obtain ⟨c⟩ := available ha
  obtain ⟨q, hq⟩ := c.inside hw
  exact ⟨c, q, hq⟩

variable [NumberField F] {K ι : Type} [Field K] [Algebra F K]
  {L E : IntermediateField F K} {T : Tower} {x : ι → K}
  {G : Graph E x L} {D : Generic A L h T.n} {B : D.Charts}
  (w : Box A h W) (P : G.Points B) (s : Sample E (G.model B))
  [Algebra F s.L] [IsScalarTower F E s.L]
  (z : Records h T.n)

/-- Location of each alternative. The value on unrelated ground
embeddings will never be used. -/
def Box.loc (σ : s.L →+* ℂ) (u : Records h T.D) : UnitAddTorus (Fin h) :=
  if he : σ.comp (algebraMap F s.L) = algebraMap F ℂ then
    w.c.values P s z ⟨σ, fun b => DFunLike.congr_fun he b⟩ u
  else 0

/-- Working event before imposing any of the private tests. -/
def accepted (u : Records h T.D) (σ : s.L →+* ℂ) : Prop :=
  ∃ t : s.L →ₐ[F] ℂ, t.toRingHom = σ ∧
    points A ℂ (A.map t (P.divisionList s z u)) ∈ W

variable [IsAlgClosed K] [NeZero T.D]

/-- Under the fixed ground law the same field and the same shift
give the full fibre and the correct point at each accepted label. -/
theorem Box.ready {a : ℕ}
    (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞)) (hh : h = 2 * a) :
    ∀ᵐ σ ∂ProbabilityTheory.cond (sky s.L none)
      (extending (algebraMap F s.L) (algebraMap F ℂ)).set,
      Fibre T.D (w.loc P s z σ) ∧
      ∀ u, box w.q (w.loc P s z σ u) → accepted (W := W) P s z u σ := by
  filter_upwards [extending_eq (algebraMap F s.L) (algebraMap F ℂ)] with σ hσ
  let t : s.L →ₐ[F] ℂ := ⟨σ, fun b => DFunLike.congr_fun hσ b⟩
  have he : w.loc P s z σ = w.c.values P s z t := by
    funext u
    rw [Box.loc, dite_eq_left hσ]
  rw [he]
  exact ⟨w.c.fibre P s z t ha hh, fun u hu => ⟨t, rfl, w.small _ hu⟩⟩

end
end SectionConjecture.LogBound.PeriodBoxes
