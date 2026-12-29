import SectionConjecture.LogBound.PlaneAnchor.AffineReadings

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Opposite Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

/-- Independent affine restrictions give a lower bound on the size of
any marking, before identifying the label set of the projective frame. -/
theorem AffineReadings.card_le [Comparison]
    {H : Hall} {X U : Cell (SchFT H.A)} {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    (j : U ⟶ X) (m : Marking H n X 1) (s : H.Mark)
    (Y : SchFT ℂ) [Smooth Y.π] [IsAffine Y.X]
    (v : Cell.Along (Cell.single Y) U (Sp.map (H.eval s)))
    (z : I → X.HN 1) (w : I → ((NΓ ℂ).obj (op Y)).E 1)
    (rep : ∀ k, (Cell.single Y).fromN 1 (v.pullN 1 (Cell.pullN 1 j (z k))) =
      Y.formsD 1 (((NΓ ℂ).obj (op Y)).cl (w k)))
    (hi : LinearIndependent ℂ fun k => ((NΓ ℂ).obj (op Y)).cl (w k)) :
    Fintype.card I ≤ Fintype.card n := by
  have h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s) :=
    hol_pt_comp (RingHom.id_comp _)
  have hp (k : I) : v.pullB ℂ 1 h
      (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j (X.periodN (H.eval s) 1 (z k))) =
        (Cell.single Y).period (RingHom.id ℂ) 1
          (Y.formsD 1 (((NΓ ℂ).obj (op Y)).cl (w k))) := by
    rw [← IteratedPeriods.periodN_pullN_vertical, ← rep k]
    exact Cell.Along.pullB_periodN_complex v _
  have hz : LinearIndependent ℂ fun k => X.periodN (H.eval s) 1 (z k) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => Fintype.linearIndependent_iff.mp hi c ?_
    apply AffineReadings.formsD_injective Y 1
    apply (Cell.single Y).injective_period (RingHom.id ℂ) 1
    have e := congrArg (fun x => v.pullB ℂ 1 h (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j x)) hc
    simpa only [map_sum, map_smul, map_zero, hp] using e
  obtain ⟨b, -⟩ : FormsBasis ℂ (X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ ∘ m.b s) := cast_basis (m.b s)
  exact b.card_le_card_of_linearIndependent hz

end SectionConjecture.LogBound.PlaneTest
