import SectionConjecture.LogBound.PriceChange.FixedRegister
import SectionConjecture.LogBound.PriceChange.DigitRead

/-!
# The original points on the padded digit coordinates

Trmean 53–88, trwindow 209–221 and addendum Proposition 38 (W3),
(W4) and uniformity. The spare factor already present in a fixed
display is the first digit, of width zero. Keep the actual pre-gate
points and the original coordinate permutation at every price system.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit FlagTests
open LeafLinks ValuedProducts TapTemplates AdmissibleGate.PermTrace

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι}

namespace FixedDigits

variable {X : Reg ι} {g : ℕ} (d : FixedDigits X g)

/-- The point of the prescribed display, in its existing padded
coordinates. The original spare is retained as a zero-width digit.
This equality applies at the receiver as well as at infinity. -/
theorem padded_point (L : FlagTemplateLaws C) (u : Fin g → ℝ) :
    d.point C u =
      run (AdmissibleGate.perm
        (X := row (fun j => (d.padded j).safe C.mood)) (Y := X.safe C.mood)
        (fun i => (d.order i).symm))
        (templates C (fun j => (d.padded j).safe C.mood) (Fin.cons 0 u)) := by
  let D := fun j => (d.D j).safe C.mood
  let B := d.B.safe C.mood
  let F := fun j => (d.padded j).safe C.mood
  let e (i : ι) : (B ◇ row D) i ≃ row F i := Fin.consEquiv fun j => F j i
  have he : run (AdmissibleGate.perm (X := row F) (Y := B ◇ row D)
      fun i => (e i).symm) (templates C F (Fin.cons 0 u)) =
      hallO C B ⊠ templates C D u := by
    rw [templates, Fin.cons_zero, Fin.tail_cons]
    change run _ (run (AdmissibleGate.perm (X := B ◇ row D) (Y := row F) e)
      (C.ghz B 0 0 ⊠ templates C D u)) = _
    rw [L.ghz_zero]
    exact run_inv (X := Hall C) (AdmissibleGate.perm (X := B ◇ row D) (Y := row F) e) _
  have h := congrArg (fun x => run
    (AdmissibleGate.perm (X := row D ◇ B) (Y := X.safe C.mood) d.π) (run swapG x)) he
  rw [run_swap, ← run_seq, ← run_seq, perm_swapG, perm_seq, perm_seq] at h
  exact h.symm

end FixedDigits

namespace DigitLayout

variable {I J R : Type} {X M Y : Reg ι}
    {v : I × J → List ℝ} {r : R → List ℝ}
    {a : DigitLayout X M Y v r} {pick : R}
    {x : I × J → UniformPoint (X.prod Y)} {ref : UniformPoint (X.prod Y)}

/-- Read the original uniform input on the padded coordinates at
any price. The layout and its selected reference precede this price;
no new point or coordinate witness is chosen here. -/
theorem Represents.padded_columns (h : a.Represents x pick ref)
    (L : FlagTemplateLaws C) (l : (I × J) ⊕ R) :
    UniformPoint.insert M (Sum.elim x a.y l) C =
      run (AdmissibleGate.perm
        (X := row (fun j => ((a.digits l).padded j).safe C.mood))
        (Y := (X.prod (M.prod Y)).safe C.mood)
        (fun i => ((a.digits l).order i).symm))
        (templates C (fun j => ((a.digits l).padded j).safe C.mood)
          (Fin.cons 0 (Sum.elim v r l).get)) := by
  rw [← h.2 C L l]
  exact (a.digits l).padded_point L _

/-- The matched physical moving/scalar points and the retained
reference use the same padded coordinates in the original hall.
This is the receiver counterpart of `Matches.columns`. -/
theorem Matches.padded_columns
    {x₀ : I → Hall C (X.safe C.mood)} {y₀ : J → Hall C (Y.safe C.mood)}
    {z : Hall C ((X.prod Y).safe C.mood)} (h : a.Matches x₀ y₀ pick z)
    (L : FlagTemplateLaws C) (l : (I × J) ⊕ R) :
    interposeHall (X := X.safe C.mood) (Y := Y.safe C.mood) (M.safe C.mood)
        (Sum.elim (fun i => x₀ i.1 ⊠ y₀ i.2) (fun j => a.y j C) l) =
      run (AdmissibleGate.perm
        (X := row (fun j => ((a.digits l).padded j).safe C.mood))
        (Y := (X.prod (M.prod Y)).safe C.mood)
        (fun i => ((a.digits l).order i).symm))
        (templates C (fun j => ((a.digits l).padded j).safe C.mood)
          (Fin.cons 0 (Sum.elim v r l).get)) := by
  rw [← h.2 l]
  exact (a.digits l).padded_point L _

end DigitLayout

end
end SectionConjecture.LogBound.PriceChange
