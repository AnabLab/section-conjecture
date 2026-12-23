import SectionConjecture.LogBound.Matched.Law
import SectionConjecture.LogBound.RowMean.Projection

/-!
# The full matched mean at a receiver

Section 23.5, equation (23.1) and the negative term in (23.3).
Use the prescribed phase pool at p and pay for bad embeddings
before passing to the individual receiver law.
-/

namespace SectionConjecture.LogBound.RowTests

noncomputable section

open OAI.NumberTheory.Transcendence
open VolumeComparison MeasureTheory
open Filter Topology
open SectionConjecture.LogBound.Volume

open Schanuel.ThermalPrice PeriodBounds PeriodBounds.ExactCosts Arith
open VolumeComparison.Puiseux
open scoped EmbeddingLaw

open Schanuel.Presentation PadicSchanuel.LocalWeights
open VolumeComparison.PriceSelection RowMean
attribute [local instance] primes_fact

variable {J K F : Type} [Fintype J] [Field K] [NumberField K]
  {e : J → ℕ+} {s : GrowthBudget K e} {d : Level} {N Z A : ℝ} {S : J → ℝ}
  [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {V : Set RPlace}
  (i : K →+* F) (r : Roof F V)
  {n : ℕ} {M : Fin n → PortLayout} {Y : Fin n → Finset ℝ} {Q C : Fin n → Type}
  [∀ j, Fintype (Q j)] [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
  (T : ∀ j, VolumeComparison.Test (M j) (Y j) (Q j) (C j) J K)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

variable [HasFullValueGroup] {p : Nat.Primes}

/-- Matched receiver entries, both for the common tests and
the negative internal row. The pool and its slot assignments
are prescribed before the choice of marking. -/
theorem receiver (hn : 0 < n) (hr : ∀ j, (T j).TestBound d N S s)
    (hp : some p ∈ V) (ha : 1 ≤ A) (g : Fountain p.val)
    {slot : J → ℕ} (hs : Function.Injective slot) (wind : J → ℕ+)
    {x : J → ℂ_[p.val]} {W : J → ℝ} (hrd : Rounded S A d.k W)
    (hx : ∀ j, ‖x j‖ = rad e W j)
    {w : ∀ j, C j → ℂ_[p.val]}
    (hw : ∀ j, (T j).Scored (.frost .full) (A * d.lam)
      (A * (d.R / d.k)) (g.deluge.ι ∘ w j))
    {σ : Ω → (K →+* completedAt p)} {π : Fin n → Ω → Slip F p (A * d.lam)}
    (hπ : ∀ j, MeasurePreserving (π j) μ
      ((r.sheet _ (mul_pos (zero_lt_one.trans_le ha) d.lam_pos)).joint p hp))
    (he : ∀ j z, (π j z).1.comp i = σ z) (hz : 1 ≤ Z) :
    Fund μ (cost {z | safe s d S A p (σ z)}
      (fun z => |score d.R (fun j => (T j).ice i p g.deluge.lift
          (g.swirl slot wind x) (g.deluge.ι ∘ w j) (π j z)) -
        score d.R (fun j => (T j).target r.bench i e d.lam S)|) Z)
      (5 * Z * s.rate d N S A) := by
  have ha' := zero_lt_one.trans_le ha
  let D := r.sheet _ (mul_pos ha' d.lam_pos)
  have hσ := (sky_pull p i).comp (D.joint_fst p hp)
  have hS := (hr ⟨0,hn⟩).depth
  have hm := RowMean.measurable s d S A hσ.measurable
  refine RowMean.joint (s := s) (d := d) (v := some p)
    (f := fun j => (T j).ice i p g.deluge.lift (g.swirl slot wind x) (g.deluge.ι ∘ w j))
    (a := fun j => (T j).target r.bench i e d.lam S)
    hσ hS ha'.le hn hπ he ?_ hz
  intro j
  exact Matched.finiteMean i (hr j) g wind r hp ha hs hrd hx (hw j) hm
    (fun _ h => (RowMean.valid hS ha'.le h).1)


end
end SectionConjecture.LogBound.RowTests
