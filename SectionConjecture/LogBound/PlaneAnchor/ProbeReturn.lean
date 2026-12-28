import SectionConjecture.LogBound.PlaneAnchor.ChartValues
import SectionConjecture.LogBound.PlaneAnchor.RestoreLevel

/-!
# Restore one endpoint of a lifted chart

First compare on the short segment, then follow the tail in the
punctured family. All levels use the same pinch at the original mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Probe

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence Cell Betti IteratedPeriods.Etale
open CollapseTower
open scoped unitInterval

variable [ArtinKit] {S V W : Scheme.{0}} {U : S.EtChart} {A : SFT S} {γ : C(I, S.pt ℂ)}
    {X : SFT V} {Y : SFT W} {x : V.pt ℂ} {y y' : W.pt ℂ}
    {f : V ⟶ S} {g : W ⟶ S} {a : SFT.Cart f X A} {b : SFT.Cart g Y A}
    {h₀ : f.pt x = γ 0} {h₁ : g.pt y = γ 1}
    {B O G OC OJ T : Type} [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [TopologicalSpace T] [TopologicalSpace (Option G)] [Fintype G] [DecidableEq G]
    [Fintype B] [DecidableEq B]
    {near : C(O, Y.pt y)} {near' : C(O, Y.pt y')}
    {neck : C(Option G × I × Circle, Y.pt y)}
    {neck' : C(Option G × I × Circle, Y.pt y')}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {u : Y.pt y} {u' : Y.pt y'}
    {L : Loops B near neck t c j join u} {L' : Loops B near' neck' t c j join u'}
    {old : C(O, X.pt x)} {cone : C(Option G × I × Circle, X.pt x)}
    {node : C(Option G, X.pt x)}
    {P : Pinch old near cone neck node t} {P' : Pinch old near' cone neck' node t}
    {basis : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ (Y.pt y') 1)}

/-- The class on the lifted punctured chart returns to the collapse of
the corresponding central class at the original mark. The route can be
specified independently and identified with the path by `cut_return`. -/
theorem return_value (D : Probe P A γ (b.an h₁) (a.an h₀) T)
    (q : U.left ⟶ Sp ℚ) [IsSFT q]
    (lift : ∀ t, (Arch.toGeomPt (γ t)).Lift U.hom)
    (hl : Continuous (fun t => (⟨(lift t).hom⟩ : U.left.pt ℂ)))
    (C : ChartSquare U f) (F : ChartSquare U g)
    (s : (Arch.toGeomPt x).Lift C.v) (r : (Arch.toGeomPt y).Lift F.v)
    (hs : s.hom ≫ C.w = (lift 0).hom) (hr : r.hom ≫ F.w = (lift 1).hom)
    (same : L.Same L') (d : Loops.Descent P'.f basis)
    (h : Function.Injective (extendH ℤ ℚ (Y.pt y') 2))
    (dual : ∀ i l, loopValue (L'.based i) (d.d l) = if l = i then 1 else 0)
    (ready : CompatibleCohomology (Cell.single Y))
    (route : EtPath (Arch.toGeomPt y) (Arch.toGeomPt y'))
    (β : Path y y') (hβ : route = Arch.path (.id _) (.mk β))
    (M : Motion (fun a : Y.X.pt ℂ => Y.π.pt a) β
      ⟨Subtype.val, continuous_subtype_val⟩ ⟨Subtype.val, continuous_subtype_val⟩
      near near' neck neck')
    (l : (Cell.single X).Leg (Arch.toGeomPt x))
    (m : (Cell.single Y).Leg (Arch.toGeomPt y))
    (m' : (Cell.single Y).Leg (Arch.toGeomPt y'))
    (n : ℕ) (z : ((Cell.single A).bch U.hom).Het (ZMod (2 ^ n)) 1) :
    ready.transportHet (2 ^ n) 1 m m' route (F.value (Along.singleCart b) r m z) =
      level l m' P'.f 1 (2 ^ n) (C.value (Along.singleCart a) s l z) := by
  rw [D.values q lift hl C F s r hs hr l m z, hβ]
  exact same.restore_level P P' d h dual ready β M l m m' n _

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Probe
