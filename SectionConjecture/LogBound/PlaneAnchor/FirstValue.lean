import SectionConjecture.LogBound.PlaneAnchor.ChartRepresentative
import SectionConjecture.LogBound.PlaneAnchor.ConjugateLifts

/-!
# Choose the first finite chart value before passing to the pointed component
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.ZilberPink Tangent
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Smoothing

/-- The class on the face is the first chart value for any retained
component through the chosen point. The same class on this same affine
chart will be used for the conjugate lift. -/
theorem first_value {S J : Hall} {F : Edge S.A J.A} {x : S.Pt}
    {M : SchFT F.A} [IsProper M.π] {X : SchFT S.A}
    (a : SFT.Cart (Sp.map F.base) X M)
    (l : (Cell.single X).Leg (S.port x)) {N : ℕ} [NeZero N]
    (v : l.cell.Het (ZMod N) 1) :
    ∃ (B : Type) (_ : CommRing B) (f : F.A →+* B) (_ : Etale (Sp.map f))
        (u : B →+* ℂ) (_ : u.comp f = x.toRingHom.comp F.base)
        (z : ((Cell.single M).bch (Sp.map f)).Het (ZMod N) 1),
      ∀ C : EtaleEdgeChart F f x.toRingHom u,
        C.faceSquare.value (Cell.Along.singleCart a)
          (C.faceLift (y := x) (.id ℂ) rfl) l z = v := by
  obtain ⟨B, i, g, ig, y, e, z, h⟩ := chart_representative a l v
  obtain ⟨f, rfl⟩ : ∃ f, Sp.map f = g := ⟨Sp.pre g, Sp.map_pre g⟩
  obtain ⟨u, rfl⟩ : ∃ u, Sp.map u = y := ⟨Sp.pre y, Sp.map_pre y⟩
  change Sp.map u ≫ Sp.map f = Sp.map x.toRingHom ≫ Sp.map F.base at e
  rw [← Sp.map_comp, ← Sp.map_comp] at e
  have hu := congrArg Sp.pre e
  simp only [Sp.pre_map] at hu
  refine ⟨B, i, f, ig, u, hu, z, fun C => ?_⟩
  exact h C.faceSquare _ (C.faceLift_fac (y := x) (.id ℂ) rfl)

end SectionConjecture.LogBound.PlaneAnchor.Transport
