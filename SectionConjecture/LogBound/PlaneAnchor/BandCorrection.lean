import SectionConjecture.LogBound.PlaneAnchor.BandWindow
import SectionConjecture.LogBound.PlaneAnchor.BandEnds
import SectionConjecture.LogBound.PlaneAnchor.LinkEndpoint

/-!
# Corrections at the ends of a plane band
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor Set Filter Topology
open scoped unitInterval

open Jacobi

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} {P : PlaneChart S z F}

variable {U : Hall} {e : Edge (polyChart S τ).H.A U.A} {δ : e.A} {g : P.Y.A →+* e.A}
    {π : Pass (polyChart S τ).H S.H}
    {C : StripChart (J := P.star.U.H) e δ P.coords (g.comp P.p.toRingHom) (stripEval π)}
    {s t : (polyChart S τ).H.Pt} {a : MarkedRay U e s.toRingHom} {b : MarkedRay U e t.toRingHom}
    {x : FaceRay e δ (g.comp P.p.toRingHom) (stripEval π) a}
    {y : FaceRay e δ (g.comp P.p.toRingHom) (stripEval π) b}
    {p : Path s t} {B : Band C x y p}
    {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 P.star.U.H n}

open Coefficients LegendreFamily Matrix
open scoped Matrix.Norms.Elementwise

variable [Current] {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {L : Panel 2 (line K).H Ix} {X : Coeff P.star.U.H n} {Y : Coeff (line K).H Ix}
    {f : Pass U P.star.U.H} {l : Pass U (line K).H}
    {A : Legendre.Frame L} {H : Legendre.Coordinate e l}
    {T : ∀ d : (polyChart S τ).H.Pt, MarkedStrip V (d, (0 : ℂ)) Prod.snd}

/-- The regular part and the rational comparison on the Legendre side,
both in the logarithm corrected by the inverse multiplier. -/
def Shared (A : Legendre.Frame L) (H : Legendre.Coordinate e l)
    (a : MarkedRay U e s.toRingHom) : Prop :=
  let z := H.Z a 0
  Tendsto (A.A.reg ∘ z) (𝓝[>] 0) (𝓝 A.A.C.val) ∧
  ∃ B : GL Ix ℚ, A.A.Changes a l (H.value a) 0 B ∧
    ∀ᶠ i in 𝓝[>] (0 : I),
      B.val.map (algebraMap ℚ ℂ) * (L.P (l.lift (a.lift i))).val =
        (1 + z i • A.A.N) * A.A.reg (z i)

/-- Keep the actual end markings after choosing a lift. This predicate
is independent of the band that was used to obtain the lift. -/
def AtRay {G : LinkFrame n} (A : Legendre.Frame L) (H : Legendre.Coordinate e l)
    (T : ∀ d : (polyChart S τ).H.Pt, MarkedStrip V (d, (0 : ℂ)) Prod.snd)
    (x : FaceRay e δ (g.comp P.p.toRingHom) (stripEval π) a)
    (M : G.Lift (X.pull f) (Y.pull l) a) : Prop :=
  M.z = H.Z a 0 ∧
    (∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (a.lift i))
      ((T s).mark (x.point i) (M.z i)) d = M.B) ∧
    A.A.Changes a l (H.value a) 0 M.C

/-- The positive turn in a single band suffices to choose the
correction for its left ray, before the eventual path is specified. -/
theorem Band.Marking.correction (R : B.Marking) (G : LinkFrame n)
    (window : WindowLaw) (bridge : BridgeLaw e) (proj : f.ψ.comp P.star.loc.ψ = e.loc.comp g)
    (hδ : e.base δ = 1) (hu : H.u * δ = 1)
    (dP : X.P = V.P) (dT : X.toArithmeticSystem = V.toArithmeticSystem)
    (rP : Y.P = L.P) (rT : Y.toArithmeticSystem = L.toArithmeticSystem)
    (hD : G.D.val = 1 + (T s).N) (hU : G.U.val = (T s).U (s, 0))
    (hL : G.L = A.T) (hV : G.V = A.A.C)
    (loc : OnFace P π (T s))
    (overlap : MarkedStrip.ConstantChanges V) (hp : Continuous (fun u => (V.P u).val))
    (shared : Shared A H a) :
    ∃ M : G.Lift (X.pull f) (Y.pull l) a, AtRay A H T x M := by
  obtain ⟨W, hn, inside, hw, Q, hy, hz⟩ := R.patch window 0 p.source loc
  have ht : Tendsto (fun i : I => ((0 : I), i)) (𝓝[>] 0)
      (𝓝[univ ×ˢ Ioi 0] (0, (0 : I))) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact tendsto_const_nhds.prodMk tendsto_id
  have lim : Tendsto (fun i => Q.y ((0, i), 0)) (𝓝[>] 0) (𝓝 (s, 0)) := by
    rw [hy]
    simpa only [Function.comp_def, p.source] using (B.approach 0).comp ht
  have log : ∀ᶠ i in 𝓝[>] (0 : I), Q.z ((0, i), 0) = H.Z a 0 i := by
    rw [hz]
    exact Eventually.of_forall fun i => (B.log_ends H hu i).1
  obtain ⟨M, z, plane, leg⟩ := G.lift_of_patch dP dT rP rT A H (reciprocal_base H hu hδ)
    hD hU hL hV a f Q hw (R.cont.mono (Set.prod_mono_left inside))
    overlap hp 0 (ht.eventually hn) lim (R.inertia bridge f proj) log shared
  refine ⟨M, z, ?_, leg⟩
  simpa only [hy, B.plane_left] using plane


end SectionConjecture.LogBound.PlaneAnchor.Transport
