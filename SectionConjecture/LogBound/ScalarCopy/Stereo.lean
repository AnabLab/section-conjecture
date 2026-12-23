import SectionConjecture.LogBound.Shear.Product

/-!
# The paired word coordinates of the scalar sublist

Section 16 and Lemma 17.3. Apply the same map to each of
the two copies. The Boolean tag is false for the real coordinates
and true for the imaginary coordinates.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.ScalarCopy

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open DigitWindows

variable {A B I J : Type} [AddCommGroup A] [AddCommGroup B] {K : Region}

/-- Read a labelled pair in the complex word coordinates of the band. -/
def stereo (f : A →+ Columns I K) : A × A →+ CTag I K where
  toFun x y := if y.2 then f x.2 y.1 else f x.1 y.1
  map_zero' := by funext ⟨j, b⟩; cases b <;> simp
  map_add' x z := by funext ⟨j, b⟩; cases b <;> simp

/-- This operation preserves the full label set. -/
theorem stereo_bij (f : A ≃+ Columns I K) : Function.Bijective (stereo f.toAddMonoidHom) := by
  constructor
  · intro x y h
    exact Prod.ext (f.injective (funext fun i => congrFun h (i, false)))
      (f.injective (funext fun i => congrFun h (i, true)))
  · intro x
    refine ⟨(f.symm (fun i => x (i, false)), f.symm (fun i => x (i, true))), ?_⟩
    funext ⟨i, b⟩
    cases b <;> simp [stereo]

variable [Fintype J] [DecidableEq J]

/-- The band's integral matrix acts by extension by zero in
each of the two sets of coordinates. -/
theorem right_apply (x : CTag J K) (j : I ⊕ J) (b : Bool) :
    copZ K (matInr I J ℤ) x (j, b) =
      Sum.elim (0 : I → Word K) (fun l => x (l, b)) j := by
  rw [copZ_apply, mv_dbl]
  cases j <;> simp [mv_apply, matInr, Matrix.one_apply, ite_smul]

/-- If the ordinary inclusion has the indicated coordinate form,
the paired square commutes before testing any subgroups. -/
theorem square (f : B →+ A) (p : A →+ Columns (I ⊕ J) K) (q : B →+ Columns J K)
    (h : ∀ x, p (f x) = Sum.elim (0 : I → Word K) (q x)) :
    (stereo p).comp (f.prodMap f) = (copZ K (matInr I J ℤ)).comp (stereo q) := by
  ext x ⟨j, b⟩
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, right_apply]
  cases b <;> simp [stereo, h]

end
end SectionConjecture.LogBound.ScalarCopy
