import SectionConjecture.LogBound.PlaneAnchor.RestoreClass
import SectionConjecture.LogBound.PlaneAnchor.SweptFinite
import SectionConjecture.LogBound.PlaneAnchor.CollapseTower

/-!
# Return the finite collapse map to the original endpoint

The smooth leg moves along a path in the punctured family. The pinches on
the two smooth fibres use the same central fibre and the same exterior and
neck coordinates. Test the transported class on the original marked loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops.Same

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence Betti IteratedPeriods.Etale
open CollapseTower
open scoped unitInterval

variable [ArtinKit] {S T : Scheme.{0}} {A : SFT S} {Z : SFT T}
    {s s' : S.pt ℂ} {z : T.pt ℂ}
    {B O G OC OJ : Type} [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [TopologicalSpace (Option G)] [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    {near : C(O, A.pt s)} {near' : C(O, A.pt s')}
    {neck : C(Option G × I × Circle, A.pt s)}
    {neck' : C(Option G × I × Circle, A.pt s')}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : A.pt s} {x' : A.pt s'}
    {L : Loops B near neck t c j join x} {L' : Loops B near' neck' t c j join x'}
    (same : L.Same L')
    {old : C(O, Z.pt z)} {cone : C(Option G × I × Circle, Z.pt z)}
    {node : C(Option G, Z.pt z)}
    (P : Pinch old near cone neck node t) (P' : Pinch old near' cone neck' node t)
    {b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ (A.pt s') 1)} (D : Descent P'.f b)

include same in
/-- Return the collapse of any central class. Only the far endpoint
needs the integral basis used for dyadic detection. -/
theorem restore_level (h : Function.Injective (extendH ℤ ℚ (A.pt s') 2))
    (dual : ∀ i l, loopValue (L'.based i) (D.d l) = if l = i then 1 else 0)
    (ready : CompatibleCohomology (Cell.single A)) (γ : Path s s')
    (M : Motion (fun a : A.X.pt ℂ => A.π.pt a) γ
      ⟨Subtype.val, continuous_subtype_val⟩ ⟨Subtype.val, continuous_subtype_val⟩
      near near' neck neck')
    (l : (Cell.single Z).Leg (Arch.toGeomPt z))
    (r : (Cell.single A).Leg (Arch.toGeomPt s))
    (r' : (Cell.single A).Leg (Arch.toGeomPt s')) (n : ℕ)
    (v : l.cell.Het (ZMod (2 ^ n)) 1) :
    ready.transportHet (2 ^ n) 1 r r' (Arch.path (.id _) (.mk γ))
        (level l r P.f 1 (2 ^ n) v) =
      level l r' P'.f 1 (2 ^ n) v := by
  apply (reading_bijective r' (2 ^ n) 1).injective
  rw [reading_level]
  refine same.restore_dyadic P P' D h dual M n (reading_level l r P.f 1 (2 ^ n) v) ?_
  intro a a' p q F hf hp hq closed
  exact swept_finite A ready γ r r' (2 ^ n) (level l r P.f 1 (2 ^ n) v)
    p q F hf hp hq closed

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops.Same
