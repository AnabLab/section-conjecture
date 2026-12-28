import SectionConjecture.LogBound.SeedEstimates.RootWire

/-!
# The two root paths on the fixed horizontal fibre

Trmark 190–218. Both projected base maps extend through the same
algebraic centre. All finite étale sections over that centre are
carried by their constant extensions, on both legs separately.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts TraceCharts EndpointBase LevelFactors EtalePathAction
open scoped Grid Alphabet Classical

variable {v : Emb qbar} (τ : completedAt v.base →+* ℂ) (d : completedAt v.base)

namespace RootPath

variable {τ d} (q : RootPath v τ d)

/-- Project a path to a finite system which extends from the
algebraic centre by constants. Both ends preserve its whole marked
fibre, including the roots of the units and the generator. -/
theorem constant_leg {R A T : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    [CommRing T] [ConnectedSpace (PrimeSpectrum T)]
    {σ : R →+* qbar} (s : Sol σ A) (c : qbar →+* T)
    {a b : T →+* ℂ} (l : Line a b) {φ : qbar →+* ℂ}
    (ha : ∀ t, a (c t) = φ t) (hb : ∀ t, b (c t) = φ t) :
    let u := sol (restrictLine (c.comp σ) l) ((s.map c).map a)
    ∀ f, (s.map c).map a f = φ (s f) ∧ u f = φ (s f) := by
  exact fun f => ⟨ha (s f),
    (DFunLike.congr_fun (restrictLine_sol (c.comp σ) a b l A (s.map c)) f).trans (hb (s f))⟩

def onRay (v : Emb qbar) (z : Unit → completedAt v.base) :
    qbar →+* ↥(absoluteRing v.cHom z) :=
  HahnSeries.C.codRestrict (absoluteRing v.cHom z) (fun _ => absolute_C _)

theorem at_generic (z : Unit → completedAt v.base) (x : qbar) :
    q.α ((onRay v z x).val) = τ (v.cHom x) := q.fixed x

theorem at_eval (z : Unit → completedAt v.base) (x : qbar) :
    τ (evalRingHom v.cHom z (onRay v z x)) = τ (v.cHom x) :=
  congrArg τ (eval_C (σ := v.cHom) (z := z) x)

end RootPath

/-- Restriction on both projected base rings, before evaluating. -/
theorem on_base {S : Bottom} {M : MarkedChart S} {U : Coords S}
    (L : M.RoomLift U) (z : Unit → completedAt v.base)
    (ha : ∀ f, Absolute v.cHom z (L.vertexPass (L.r.take f))) (f : S.A) :
    (L.regularBase v.cHom (algebraMap (Polynomial S.A) L.r.D (Polynomial.C f))).val =
        HahnSeries.C (M.q f) ∧
    (L.puncturedBase v.cHom z ha (algebraMap S.A S.C.B f)).val =
        HahnSeries.C (M.q f) := by
  have h := L.vertexPass_base f
  exact ⟨(congrArg L.vertexPass (L.r.base f).symm).trans h, h⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
