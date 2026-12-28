import SectionConjecture.LogBound.PlaneAnchor.ChartLeg
import SectionConjecture.LogBound.PlaneAnchor.ChartProbe
import SectionConjecture.LogBound.PlaneAnchor.CollapseTower

/-!
# Chart classes at the two ends of a radial probe

Use the same auxiliary chart over each endpoint family at every mark.
Its section has two descriptions. It is preserved along a path upstairs,
and on each radial segment its readings are related by collapse.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Cell IteratedPeriods.Etale
open scoped unitInterval

variable {S V W : Scheme.{0}}

/-- One chart over an endpoint model, mapped into the ambient étale chart. -/
structure ChartSquare (U : S.EtChart) (p : V ⟶ S) where
  base : Scheme.{0}
  v : base ⟶ V
  w : base ⟶ U.left
  comm : w ≫ U.hom = v ≫ p

namespace ChartSquare

variable {U : S.EtChart} {p : V ⟶ S} (C : ChartSquare U p)
    {A : Cell (SFT S)} {D : Cell (SFT V)} (d : Along D A p)
    {x x' : V.pt ℂ} (s : (Arch.toGeomPt x).Lift C.v) (l : D.Leg (Arch.toGeomPt x))

/-- Restriction of the ambient class, first to the auxiliary chart, then to the leg. -/
def value {N : ℕ} (z : (A.bch U.hom).Het (ZMod N) 1) : l.cell.Het (ZMod N) 1 :=
  ((D.isCart_bc C.v).lift l.arrow s.hom s.fac).pullHet (ZMod N) 1
    (((A.isCart_bc U.hom).lift ((D.bc C.v).comp d) C.w C.comm).pullHet (ZMod N) 1 z)

/-- Moving to another mark uses only the path on the auxiliary chart. -/
theorem move (ready : LisseCohomology D)
    (s' : (Arch.toGeomPt x').Lift C.v) (l' : D.Leg (Arch.toGeomPt x'))
    (q : EtPath s.up s'.up) {N : ℕ} [NeZero N] (z : (A.bch U.hom).Het (ZMod N) 1) :
    ready.transportHet N 1 l l' (s.pushPath s' q) (C.value d s l z) = C.value d s' l' z :=
  ready.transportHet_pushPath N 1 l l' (D.isCart_bc C.v) s s' q _
    ((D.isCart_bc C.v).lift_base l.arrow s.hom s.fac) _
    ((D.isCart_bc C.v).lift_base l'.arrow s'.hom s'.fac) _

/-- Read the same class against the specified point of the ambient chart. -/
theorem read [ArtinKit] {y : S.pt ℂ} (e : p.pt x = y)
    (t : (Arch.toGeomPt y).Lift U.hom) (hst : s.hom ≫ C.w = t.hom)
    {N : ℕ} (z : (A.bch U.hom).Het (ZMod N) 1) :
    D.relEB (ZMod N) 1 x (l.stalk _ _ (C.value d s l z)) =
      d.pullB (ZMod N) 1 e (A.relEB _ 1 y (chartHet (A := A) U z _ t)) := by
  obtain ⟨k, hk, h⟩ := Transport.chart_leg U C.w C.comm d (D.bc C.v) (D.isCart_bc C.v)
  obtain ⟨α, hα, ha⟩ := h x y e s t hst l
  have hk' : ((A.isCart_bc U.hom).lift ((D.bc C.v).comp d) C.w C.comm) = k :=
    (A.isCart_bc U.hom).hom_ext
      (((A.isCart_bc U.hom).lift_base ((D.bc C.v).comp d) C.w C.comm).trans (by simp [hk]))
  have hα' : ((D.isCart_bc C.v).lift l.arrow s.hom s.fac) = α :=
    (D.isCart_bc C.v).hom_ext (((D.isCart_bc C.v).lift_base l.arrow s.hom s.fac).trans hα.symm)
  rw [value, hk', hα']
  exact ha N z

end ChartSquare

namespace Necks.Probe

variable [ArtinKit] {U : S.EtChart} {A : SFT S} {γ : C(I, S.pt ℂ)}
    {X : SFT V} {Y : SFT W} {x : V.pt ℂ} {y : W.pt ℂ}
    {f : V ⟶ S} {g : W ⟶ S} {a : SFT.Cart f X A} {b : SFT.Cart g Y A}
    {h₀ : f.pt x = γ 0} {h₁ : g.pt y = γ 1}
    {E O T : Type} [TopologicalSpace E] [TopologicalSpace T] [TopologicalSpace O]
    {t : I} {old : C(O, X.pt x)} {near : C(O, Y.pt y)}
    {cone : C(E × I × Circle, X.pt x)} {neck : C(E × I × Circle, Y.pt y)}
    {node : C(E, X.pt x)} {P : Pinch old near cone neck node t}

/-- On a lifted radial segment, the chart values are related by the same
finite collapse used to define the map of towers. -/
theorem values (D : Probe P A γ (b.an h₁) (a.an h₀) T)
    (q : U.left ⟶ Sp ℚ) [IsSFT q]
    (lift : ∀ t, (Arch.toGeomPt (γ t)).Lift U.hom)
    (hl : Continuous (fun t => (⟨(lift t).hom⟩ : U.left.pt ℂ)))
    (C : ChartSquare U f) (B : ChartSquare U g)
    (s : (Arch.toGeomPt x).Lift C.v) (r : (Arch.toGeomPt y).Lift B.v)
    (hs : s.hom ≫ C.w = (lift 0).hom) (hr : r.hom ≫ B.w = (lift 1).hom)
    (l : (Cell.single X).Leg (Arch.toGeomPt x))
    (m : (Cell.single Y).Leg (Arch.toGeomPt y))
    {N : ℕ} [NeZero N] (z : ((Cell.single A).bch U.hom).Het (ZMod N) 1) :
    B.value (Along.singleCart b) r m z =
      CollapseTower.level l m P.f 1 N (C.value (Along.singleCart a) s l z) :=
  D.chart U q lift hl N z l m (CollapseTower.level l m P.f 1 N)
    (CollapseTower.reading_level l m P.f 1 N) _ _
    (C.read (Along.singleCart a) s l h₀ _ hs z)
    (B.read (Along.singleCart b) r m h₁ _ hr z)

end Necks.Probe

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
