import SectionConjecture.LogBound.Fibres.Complete
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# One change of marking across all complete fibres

For (12.3) choose a most frequent record among all labelled points
over all retained parameter values. Left multiplication by a label
realizing a translation carries this entire set to the new record.
This works for all requested translations with the same original shift.
-/

open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Fibres

noncomputable section

variable {E T F ι : Type} [Field E] [CommRing T] [Algebra E T] [Field F]
  {s : Sample E T} {a : Set (ι → F)} {coord : ι → T} {e : E →+* F}

/-- A largest fibre, in multiplicative form to avoid rounding. -/
theorem most_frequent {I W : Type} [Finite I] [Nonempty W] [Finite W] (f : I → W) :
    ∃ z : W, Nat.card I ≤ Nat.card W * Nat.card {i : I // f i = z} := by
  classical
  let _ := Fintype.ofFinite W
  let g (w : W) := Nat.card {i : I // f i = w}
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
  refine ⟨z, ?_⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simpa only [Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul, g] using
    Finset.sum_le_card_nsmul Finset.univ g (g z) hz

namespace Representatives

variable {R : Representatives s a coord e} {H W : Type}

/-- One affine point per label at each complete base value. -/
structure Lifts (R : Representatives s a coord e) (H : Type) where
  point : R.reps → H → T →+* F
  «over» : ∀ i g, (point i g).comp (algebraMap E T) = e
  base : ∀ i g, point i g ∘ coord = lift s i.val ∘ coord
  distinct : ∀ i, Function.Injective (point i)

namespace Lifts

variable (B : R.Lifts H)

theorem occurs (i : R.reps) (g : H) :
    ∃ τ : s.L →+* F, lift s τ = B.point i g :=
  R.all_lifts i.val i.property _ (B.over i g) (B.base i g)

/-- The embedding selected by an affine lift of the prescribed sample. -/
def embedding (p : R.reps × H) : s.L →+* F := (B.occurs p.1 p.2).choose

theorem realizes (p : R.reps × H) :
    lift s (B.embedding p) = B.point p.1 p.2 := (B.occurs p.1 p.2).choose_spec

theorem injective : Function.Injective B.embedding := by
  rintro ⟨i,g⟩ ⟨j,h⟩ heq
  have he : B.point i g = B.point j h :=
    (B.realizes (i, g)).symm.trans ((congrArg (lift s) heq).trans (B.realizes (j, h)))
  have hij : i = j := Subtype.ext (R.distinct i.property j.property
    ((B.base i g).symm.trans ((congrArg (fun t : T →+* F => t ∘ coord) he).trans (B.base j h))))
  subst j
  rw [B.distinct i he]

variable [Group H] [AddCommGroup W] [MulAction H W] (seed : R.reps → W)

/-- Embeddings in the given record class. -/
def event (w : W) : Set (s.L →+* F) :=
  {τ | ∃ p : R.reps × H, p.2 • seed p.1 = w ∧ B.embedding p = τ}

variable [Finite H] [Finite W] [Finite (s.L →+* F)]

/-- A single shift for every translation in the label action. The
initial records of the lifts may vary from one base value to another. -/
theorem uniform :
    ∃ z : W, ∀ w : W, (∃ u : H, ∀ y : W, u • y = y + w) →
      Nat.card R.reps * Nat.card H ≤ Nat.card W * Nat.card (B.event seed (z + w)) := by
  let f := fun p : R.reps × H => p.2 • seed p.1
  obtain ⟨z, hz⟩ := most_frequent f
  rw [Nat.card_prod] at hz
  refine ⟨z, ?_⟩
  rintro w ⟨u, hu⟩
  let shift : R.reps × H → R.reps × H := fun p => (p.1, u * p.2)
  have hs : Function.Injective shift := by
    intro x y h
    have hh := Prod.mk.inj h
    exact Prod.ext hh.1 (mul_left_cancel hh.2)
  let send : {p // f p = z} → B.event seed (z + w) := fun p =>
    ⟨B.embedding (shift p.val), shift p.val, by
      change (u * p.val.2) • seed p.val.1 = _
      rw [mul_smul, hu]
      exact congrArg (· + w) p.property, rfl⟩
  refine hz.trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective send ?_))
  intro p q hpq
  exact Subtype.ext (hs (B.injective (congrArg Subtype.val hpq)))

end Lifts
end Representatives

end
end SectionConjecture.LogBound.Fibres
