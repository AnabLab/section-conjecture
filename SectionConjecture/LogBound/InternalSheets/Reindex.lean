import SectionConjecture.LogBound.InternalSheets.Sheets

/-!
# Continuation permutes the full list of lifts, markings and windows

Lemma 22.4 (`lem:fixed5`), proof of (a), with Lemma 20.1(1) (`lem:frames`) and
Proposition `prop:cyclic`(d) of the addendum. A marking over a lift is a frame of the
finite fibre there, that is, any identification of the fibre with a fixed standard set. The
index runs over all of them. Continuation along a period permutes the lifts, transports each
fibre to the fibre over the continued lift, and so acts on frames by composition. That gives
one permutation of the whole index (`reindex`), built from the three constituent bijections.
No frame is fixed: a chart that only knew one frame per lift could not express this
transition.
-/

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open Filter Topology Set
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot Trace
open scoped Classical

/-- The full index of Lemma 22.4: a lift, a marking over it (a frame of its fibre) and a
window. -/
abbrev Index (Lift : Type) (Fib : Lift → Type) (Std Win : Type) : Type :=
  Σ q : Lift, (Fib q ≃ Std) × Win

variable {Lift : Type} {Fib : Lift → Type} {Std Win : Type}

/-- A change of frame by a bijection of fibres acts on all frames by composition. -/
def reframe {F F' : Type} (φ : F ≃ F') : (F ≃ Std) ≃ (F' ≃ Std) :=
  φ.equivCongr (Equiv.refl Std)

@[simp]
theorem reframe_apply {F F' : Type} (φ : F ≃ F') (γ : F ≃ Std) :
    reframe φ γ = φ.symm.trans γ := by
  ext x
  rfl

/-- Proposition `prop:cyclic`(d): comparing two frames over the same lift does not depend on
a common change of frame. -/
theorem reframe_compare {F F' : Type} (φ : F ≃ F') (a b : F ≃ Std) :
    (reframe φ a).symm.trans (reframe φ b) = a.symm.trans b := by
  ext x
  simp

/-- The permutation of the full index from the three constituent bijections: the
permutation `σ` of the lifts, the transport `φ q` of the fibre over each lift `q` to the
fibre over `σ q`, acting on frames by composition, and the permutation `ρ` of the windows. -/
def reindex (σ : Equiv.Perm Lift) (φ : ∀ q, Fib q ≃ Fib (σ q)) (ρ : Equiv.Perm Win) :
    Equiv.Perm (Index Lift Fib Std Win) :=
  Equiv.sigmaCongr σ fun q => Equiv.prodCongr (reframe (φ q)) ρ

@[simp]
theorem reindex_apply (σ : Equiv.Perm Lift) (φ : ∀ q, Fib q ≃ Fib (σ q)) (ρ : Equiv.Perm Win)
    (q : Lift) (γ : Fib q ≃ Std) (w : Win) :
    reindex σ φ ρ ⟨q, γ, w⟩ = ⟨σ q, ((φ q).symm.trans γ, ρ w)⟩ := by
  simp [reindex, Equiv.sigmaCongr]

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}
  {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}

/-- Marked charts on the full index whose transitions are continuations: along each
period the data at the continued lift, the continued frame and the corresponding window
agree with the data before continuation. -/
def Charts.ofContinuation (V : S → Set (Space g)) (nhds : ∀ x : S, V x ∈ 𝓝 x.val)
    (sub : ∀ x, V x ⊆ S) (W : S → Index Lift Fib Std Win → Space g → Window B t A C)
    (regular : ∀ a i, Regular (W a i) (V a))
    (cont : ∀ (a b : S) (x : Space g) (n : Fin (2 * g) → ℤ), x ∈ V a →
      x + period Λ n ∈ V b → ∃ (σ : Equiv.Perm Lift) (φ : ∀ q, Fib q ≃ Fib (σ q))
        (ρ : Equiv.Perm Win), ∀ i, Agree (W a i x) (W b (reindex σ φ ρ i) (x + period Λ n))) :
    Charts B t A C (Index Lift Fib Std Win) Λ S where
  V := V
  nhds := nhds
  sub := sub
  W := W
  regular := regular
  perm a b x n hx hy := by
    obtain ⟨σ, φ, ρ, h⟩ := cont a b x n hx hy
    exact ⟨reindex σ φ ρ, h⟩

end
end SectionConjecture.LogBound.InternalSheets
