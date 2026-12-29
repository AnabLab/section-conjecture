import SectionConjecture.LogBound.AbelianPanel.Cone
import OAI.NumberTheory.Transcendence.MixedTate.AV.XCellBetti

/-!
# Betti frames for the cone of two sections

Use the same cone and connecting morphism as in de Rham cohomology.
The frame consists of the boundary of the constant one and lifts of a
prescribed absolute Betti basis.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {B : SchFT H.A} (s₀ s₁ : SFT.base (Sp H.A) ⟶ B)
    (x : (Sp H.A).pt ℂ)

/-- The right hand map of the Betti sequence. -/
abbrev restrictB := pullB x ℚ 1 (inCone (difference s₀ s₁))

/-- The left hand map of the Betti sequence. -/
abbrev boundaryB := δB x ℚ (difference s₀ s₁) (show (0 : ℤ) + 1 = 1 from rfl)

/-- A Betti basis adapted to the two-section extension. -/
theorem betti_basis {ι : Type} (b : Basis Unit ℚ ((single B).HB x ℚ 0))
    (a : Basis ι ℚ ((single B).HB x ℚ 1)) :
    ∃ d : Basis (Unit ⊕ ι) ℚ ((pointsCell s₀ s₁).HB x ℚ 1),
      d (.inl ()) = boundaryB s₀ s₁ x (unitB x ℚ 1) ∧
      ∀ i, restrictB s₀ s₁ x (d (.inr i)) = a i := by
  let pt := (Basis.singleton Unit ℚ).map (unitB x ℚ)
  have : Nonempty ((SFT.base (Sp H.A)).pt x) := ⟨SFT.basePt _⟩
  have : Subsingleton (Betti.cohom ℚ ((SFT.base (Sp H.A)).pt x) 1) :=
    Betti.cohom_subsingleton_contractible (by decide)
  have h := (singleB x ℚ 1 (SFT.base _)).injective.subsingleton
  obtain ⟨hinj, hex, hsur⟩ := exact_coeff s₀ s₁ ℚ (Betti.via (SFT.anFunctor x) ℚ) pt b h
  obtain ⟨d, hd, ha⟩ := adapted_basis (boundaryB s₀ s₁ x) (restrictB s₀ s₁ x)
    hinj hex hsur pt a
  exact ⟨d, by simpa only [pt, Basis.map_apply, Basis.singleton_apply] using hd, ha⟩

/-- A mark over the number field, viewed on the ground scheme. -/
lemma seat_over (H : Hall) (v : H.Mark) : (toE H).pt (H.seat (H.loc v)) = base H := by
  change (Sp.map (algebraMap H.E H.A)).pt (Sp.pt (H.eval v)) = _
  rw [Sp.map_pt, Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext (H.loc v).commutes)

variable {G : AGp (Sp H.E)}

/-- Transport of a fixed Betti basis to a mark of the constant family. -/
def constantBetti {i : ℤ} {ι : Type} (v : H.Mark)
    (b : Basis ι ℚ ((single G.alg).HB (base H) ℚ i)) :
    Basis ι ℚ ((single (overHall G)).HB (H.seat (H.loc v)) ℚ i) :=
  b.map ((Along.isCart_singleCart (G.alg.cart (toE H))).pullBEquiv ℚ i (seat_over H v))

/-- Apply the Betti cone sequence to the zero and moving sections. -/
theorem abelian_betti {ι : Type} (h : G.AbVar)
    (Y : G.pt (Sp.pt (algebraMap H.E H.A))) (v : H.Mark)
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)) :
    ∃ d : Basis (Unit ⊕ ι) ℚ
        ((pointsCell (sectionOf G 0) (sectionOf G Y)).HB (H.seat (H.loc v)) ℚ 1),
      d (.inl ()) = boundaryB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc v))
        (unitB (H.seat (H.loc v)) ℚ 1) ∧
      ∀ i, restrictB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc v)) (d (.inr i)) =
        constantBetti v a i := by
  have := AGp.ExpTheory.assembled
  have := (h.toGood.exp_surjective (base H)).pathConnectedSpace (G.continuous_exp (base H))
  let b := (Basis.singleton Unit ℚ).map
    (Betti.constEquiv (G.pt (base H)) ℚ ℚ ≪≫ₗ (G.singlePt (base H) ℚ 0).symm)
  exact betti_basis _ _ _ (constantBetti (G := G) v b) (constantBetti v a)

end SectionConjecture.LogBound.AbelianPanel
