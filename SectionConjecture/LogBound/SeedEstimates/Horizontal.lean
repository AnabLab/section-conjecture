import SectionConjecture.LogBound.SeedEstimates.OffPole
import SectionConjecture.LogBound.MarkedCharts.ChartEnd
import SectionConjecture.LogBound.LocalSplitting.Substitution

/-!
# The receiver base map on a substituted wire

Trmark 190–207 and 397–425. Restrict the punctured-line maps of the
given wire. The base is independent of the vertex. Specializing the
arc time and error variables as in the receiver calculation gives
the same target coordinates as the common calculation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.InsidePair

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts.LevelFactors EtalePathAction
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} {v : Emb qbar} {z w : p.A → completedAt v.base}
    (h : p.InsidePair v z w) (start : p.HorizontalCentre z)
    {R I : Type} [CommRing R] (φ : R →+* p.S.A) (u : I → Rˣ)
    (g : I → Puiseux p.A qbar) (hg : ∀ j, Based (g j))
    (H : ∀ j, Bill p.e v.base v.cHom (p.v.h v) 0 0 (g j))
    (hs : ∀ j, p.s.run (p.U.baseSeries p.M.q (φ (u j))) =
      HahnSeries.C (p.M.q (φ (u j))) * (1 + g j))

/-- Use vertex zero to define the horizontal map. The price is for
the normalized horizontal increments in the same variables as the wire. -/
def horizontal : ChartEnd u (p.M.q.comp φ) v.cHom p.A where
  e := p.e
  h := p.v.h v
  z := z
  w := w
  first := h.first
  last := h.last
  ρ := ((h.vertex 0).comp (algebraMap p.S.A p.S.C.B)).comp φ
  centre r := by
    change eval v.cHom z (h.vertex 0 (algebraMap p.S.A p.S.C.B (φ r))).val = _
    rw [h.vertex_base, start.eval_base]
    rfl
  g := g
  based := hg
  bill := H
  series j := (h.vertex_base 0 _).trans (hs j)

private theorem through {B A T : Type} [CommRing B] [CommRing A] [CommRing T]
    (f : R →+* A) (l : A →+* B) (j : B →+* T) (k : R →+* T)
    (e : k = (j.comp l).comp f)
    {x y : T →+* ℂ} {a : R →+* ℂ} (hx : x.comp k = a) (q : Line x y) :
    HEq (fromBase hx (restrictLine k q))
      (restrictLine f (restrictLine l (restrictLine j q))) := by
  subst a k
  rw [restrictLine_comp j, restrictLine_comp]
  rfl

/-- A projection to the receiver base uses the restriction of the same
path as every one of the original system vertices. -/
theorem horizontal_path (τ : completedAt v.base →+* ℂ)
    (q : (h.horizontal start φ u g hg H hs).Above τ) (i : Fin (p.r.n + 1)) :
    HEq ((h.horizontal start φ u g hg H hs).project τ q)
      (restrictLine φ (restrictLine (algebraMap p.S.A p.S.C.B) (restrictLine (h.vertex i) q))) := by
  let E := h.horizontal start φ u g hg H hs
  exact through φ (algebraMap p.S.A p.S.C.B) (h.vertex i) E.ρ
    (congrArg (fun f => RingHom.comp f φ) (h.same_base 0 i)) (E.start τ) q

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.InsidePair

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors.ChartEnd

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open LocalSplitting Specialize

variable {J L K R I : Type} [Fintype J] [Fintype L] [Field K] [CommRing R]
    {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {u : I → Rˣ} {a c : R →+* K}

/-- The specialization equation of the receiver suffices on the
named units alone. Absolute convergence is supplied by the arc map. -/
theorem match_of_spec (E : ChartEnd u a σ J) (E' : ChartEnd u c σ (L ⊕ J))
    (τ : completedAt v →+* ℂ) (t : L → completedAt v)
    (hw : E'.w = Sum.elim t E.w)
    (hs : ∀ i, spec σ t (E'.ρ (u i)).val = up σ (E.ρ (u i)).val) (i : I) :
    E'.point τ (u i) = E.point τ (u i) := by
  have ha : Absolute σ E'.w (E'.ρ (u i)).val := (E'.ρ (u i)).property.2
  change τ (eval σ E'.w (E'.ρ (u i)).val) = τ (eval σ E.w (E.ρ (u i)).val)
  have ha' := Eq.mp (congrArg (fun z => Absolute σ z (E'.ρ (u i)).val) hw) ha
  exact congrArg τ ((congrArg (fun z => eval σ z (E'.ρ (u i)).val) hw).trans
    (eval_eq_of_spec σ t (hs i) ha'))

end SectionConjecture.LogBound.MarkedCharts.LevelFactors.ChartEnd
