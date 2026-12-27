import SectionConjecture.LogBound.AbelianPanel.Frame

/-!
# The zero and moving sections after base change
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} (Y : G.pt (Sp.pt (algebraMap H.E H.A)))

/-- Label the zero section by `none` and the moving section by `some ()`. -/
def abelianMarks : Option Unit → (SFT.base (Sp H.A) ⟶ overHall G)
  | none => sectionOf G 0
  | some _ => sectionOf G Y

variable {K : Type} [CommRing K] (t : H.A →+* K)

/-- The two labelled sections after base change. -/
def fieldMarks (i : Option Unit) :
    SFT.base (Sp K) ⟶ (overHall G).baseChange (Sp.map t) :=
  (SFT.Cart.base (Sp.map t)).liftMap ((overHall G).cart _) (abelianMarks Y i)

lemma fieldMarks_comm (i : Option Unit) :
    (SFT.Cart.base (Sp.map t)).Comm ((overHall G).cart (Sp.map t))
      (fieldMarks Y t i) (abelianMarks Y i) :=
  SFT.Cart.comm_liftMap _ _ _

end SectionConjecture.LogBound.AbelianPanel
