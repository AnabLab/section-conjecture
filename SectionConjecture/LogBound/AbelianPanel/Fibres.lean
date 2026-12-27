import SectionConjecture.LogBound.AbelianPanel.Paths
import SectionConjecture.LogBound.AbelianPanel.FormTransport

/-!
# Changes of base for two-section cones
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Cell SFT

namespace SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {S T : Scheme.{0}} {u : S ⟶ T} {X : SFT S} {Z : SFT T}
    {x : Option Unit → (SFT.base S ⟶ X)} {t : Option Unit → (SFT.base T ⟶ Z)}
    (a : SFT.Cart u X Z) (h : ∀ i, (SFT.Cart.base u).Comm a (x i) (t i))

include h in
lemma comm_diff :
    (Along.singleCart (SFT.Cart.base u)).Comm (Along.singleCart a) (diff x) (diff t) := by
  apply Along.comm_iff_hom.mpr
  simp only [diff, singleZ_sub, singleZ_of, bchMap, mapMap_sub, Preadditive.sub_comp,
    Preadditive.comp_sub]
  exact congrArg₂ (· - ·) (Along.comm_singleCart (h (some ()))).hom
    (Along.comm_singleCart (h none)).hom

/-- The change of base preserving the two marked sections in their given order. -/
def along : Along (cell x) (cell t) u :=
  Along.cone _ _ _ _ (comm_diff a h)

lemma along_isCart : (along a h).IsCart :=
  (Along.isCart_singleCart _).cone (Along.isCart_singleCart _) (comm_diff a h)

/-- The boundary of a constant pulls back to the boundary of the same constant. -/
lemma pullB_boundary (R : Type) [CommRing R] {s : S.pt ℂ} {s' : T.pt ℂ}
    (e : u.pt s = s') (r : R) :
    (along a h).pullB R 1 e (δB s' R (diff t) (show (0 : ℤ) + 1 = 1 from rfl)
        (unitB s' R r)) =
      δB s R (diff x) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R r) := by
  rw [along, ← Along.δB_pullB, Along.pullB_unitB]

end SectionConjecture.LogBound.AbelianPanel.TwoMarks
