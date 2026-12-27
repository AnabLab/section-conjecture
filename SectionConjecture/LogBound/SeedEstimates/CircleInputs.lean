import SectionConjecture.LogBound.SeedEstimates.SamplePages

/-!
# Ordering the moving sources

trmark 7–64. Each leaf is a single grade or an anchor. Joining
two source lists produces exactly the ordered product needed by
the sum and graph constructions, with one common reordering at
all points, temperatures and phases.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.SamplePages

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open OAI.AlgebraicGeometry.ZilberPink Grid
open HodgeBounds Arena Circuit BundleLabels
open scoped Alphabet

variable {B : Type} {I : B → Type} {R : B → ℕ → Type}
    {a : Arena} (T : ℝ) (song : BlockStates I R a)

/-- A single block reads exactly the selected feed. -/
theorem one_input {C : Type} [Finite C] {r : Region} (x : Block I R C r) :
    run (AddEquiv.funUnique Unit (panel C r)).toEquiv
      ((sources (W := fun _ : Unit => C) (K := fun _ => r) (fun _ => x)).emit T song) =
      x.feed.emit T song := by
  apply label_injective
  unfold Sources.emit
  rw [label_run, label_packPi, Fintype.prod_unique]
  rfl

variable {J L : Type} [Finite J] [Finite L]
    {W : J ⊕ L → Type} [∀ j, Finite (W j)] {K : J ⊕ L → Region}
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : (∀ j, panel (W (.inl j)) (K (.inl j))) ≃+ X)
    (f : (∀ l, panel (W (.inr l)) (K (.inr l))) ≃+ Y)

/-- The input order for combining the two lists. -/
def order : (∀ j, panel (W j) (K j)) ≃+ X × Y :=
  let split : (∀ j, panel (W j) (K j)) ≃+
      (∀ j, panel (W (.inl j)) (K (.inl j))) × (∀ l, panel (W (.inr l)) (K (.inr l))) :=
    { toEquiv := Equiv.sumPiEquivProdPi (fun j => panel (W j) (K j))
      map_add' := fun _ _ => rfl }
  split.trans (e.prodCongr f)

/-- Flattening the source list commutes with pairing the emitted values. -/
theorem pair_inputs (v : ∀ j, Block I R (W j) (K j)) :
    run (order e f).toEquiv ((sources v).emit T song) =
      run e.toEquiv ((sources (W := fun j => W (.inl j)) (K := fun j => K (.inl j))
        (fun j => v (.inl j))).emit T song) ⊠
      run f.toEquiv ((sources (W := fun l => W (.inr l)) (K := fun l => K (.inr l))
        (fun l => v (.inr l))).emit T song) := by
  unfold Sources.emit
  erw [packPi_sum (I := J) (J := L)]
  erw [run_seq (X := a.S) (Equiv.sumPiEquivProdPi (fun j => panel (W j) (K j)))
    (e.prodCongr f).toEquiv, run_inv', run_par]

end
end SectionConjecture.LogBound.SeedEstimates.SamplePages
