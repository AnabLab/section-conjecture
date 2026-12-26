import SectionConjecture.LogBound.LeafTemplates.Realization

/-!
# One varying phase through all factors of a moving leaf

Trwindow 209–221, trmean 37–109. On selected pages specialize a
sequence by its value at that page. Keep a common event for all
sequences, both readings and the absolute determinant.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open HodgeBounds VolumeComparison Groups Matrix LeafPlacement
open scoped Alphabet Kronecker

open Filter Topology HodgeBounds.FourierGates LeafGates

variable {ι : Type} {F : Pod ι} {X Y : Safe F.C.mood}

/-- Uniform agreement on selected pages, with no exceptional phase. -/
def Tracks (F : Pod ι) {X : Safe F.C.mood} (f : (ι → Spin) → Mov X X) : Prop :=
  ∀ᶠ i in F.b.U, ∀ t : ι → Spin,
    (f t).mat i = (f (fun _ => t i)).mat i ∧
    (f t).back i = (f (fun _ => t i)).back i ∧
    ‖((f t).mat i).det‖ = 1

variable {f : (ι → Spin) → Mov X X} {g : (ι → Spin) → Mov Y Y}

theorem Tracks.identity (F : Pod ι) (X : Safe F.C.mood) :
    Tracks F (fun _ => Mov.ident X) := by
  refine Filter.Eventually.of_forall fun i _ => ⟨rfl, rfl, ?_⟩
  change ‖(1 : Matrix (X i) (X i) ℂ).det‖ = 1
  rw [det_one, norm_one]

theorem Tracks.tensor (h : Tracks F f) (k : Tracks F g) :
    Tracks F (fun t => (f t).par (g t)) := by
  filter_upwards [h, k] with i hi ki t
  have p := hi t
  have q := ki t
  refine ⟨congrArg₂ (fun A B => A ⊗ₖ B) p.1 q.1,
    congrArg₂ (fun A B => A ⊗ₖ B) p.2.1 q.2.1, ?_⟩
  change ‖((f t).mat i ⊗ₖ (g t).mat i).det‖ = 1
  simp only [det_kronecker, norm_mul, norm_pow, p.2.2, q.2.2, one_pow, one_mul]

theorem Tracks.rows {A B : Reg ι} {m : (ι → Spin) → ArithmeticPlans.Action F.C A}
    (h : Tracks F m) (e : ∀ i, A i ≃ B i) :
    Tracks F (fun t => onRows (B := B) e (m t)) := by
  filter_upwards [h] with i hi t
  obtain ⟨p, q, d⟩ := hi t
  simp only [onRows_mat, onRows_back, det_reindex_self, d]
  exact ⟨congrArg _ p, congrArg _ q, trivial⟩

end
end SectionConjecture.LogBound.LeafColumns
