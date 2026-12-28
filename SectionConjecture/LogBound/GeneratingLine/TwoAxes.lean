import SectionConjecture.LogBound.GeneratingLine.Formula

/-!
# Coordinates for simultaneous cusp directions

Use two extra coordinates with tangent one. Each original cusp
coordinate is a product of the first extra coordinate and a unit
starting at one. Horizontal coordinates are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes

variable {I F : Type}

abbrev left : Bool ⊕ I := Sum.inl false
abbrev right : Bool ⊕ I := Sum.inl true

def center [One F] (c : I → F) : Bool ⊕ I → F :=
  Sum.elim (fun _ => 1) c

def jet [Zero F] [One F] (z : I → Bool) (v : I → F) : Bool ⊕ I → F :=
  Sum.elim (fun _ => 1) fun i => if z i then 0 else v i

def up [Zero F] [One F] (z : I → Bool) (b : I → F) : Bool ⊕ I → F :=
  Sum.elim (fun _ => 0) fun i => if z i then 1 else b i

def collapse [Mul F] (z : I → Bool) (y : Bool ⊕ I → F) (i : I) : F :=
  if z i then y left * y (.inr i) else y (.inr i)

theorem collapse_up [MonoidWithZero F] (z : I → Bool) {b : I → F}
    (hb : ∀ i, z i = true → b i = 0) : collapse z (up z b) = b := by
  funext i
  cases h : z i with
  | true => simp [collapse, left, up, h, hb i h]
  | false => simp [collapse, up, h]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TwoAxes
