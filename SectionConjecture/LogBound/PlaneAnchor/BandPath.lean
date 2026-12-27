import SectionConjecture.LogBound.PlaneAnchor.BandCorrection
import SectionConjecture.LogBound.PlaneAnchor.LinkPatches

/-!
# Transport with predetermined lifts at both ends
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
    {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 P.star.U.H n}

open Coefficients LegendreFamily Matrix
open scoped Matrix.Norms.Elementwise

variable [Current] {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {L : Panel 2 (line K).H Ix} {X : Coeff P.star.U.H n} {Y : Coeff (line K).H Ix}
    {f : Pass U P.star.U.H} {l : Pass U (line K).H}
    {A : Legendre.Frame L} {H : Legendre.Coordinate e l}
    {T : ∀ d : (polyChart S τ).H.Pt, MarkedStrip V (d, (0 : ℂ)) Prod.snd}
    {G : (polyChart S τ).H.Mark → LinkFrame n}
    {s t : (polyChart S τ).H.Mark} {a : MarkedRay U e ((polyChart S τ).H.eval s)}
    {b : MarkedRay U e ((polyChart S τ).H.eval t)}
    {x : FaceRay e δ (g.comp P.p.toRingHom) (stripEval π) a}
    {y : FaceRay e δ (g.comp P.p.toRingHom) (stripEval π) b}
    {p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)} {B : Band C x y p}

/-- The local regular matrices extend to a continuous limit on the face. -/
def LimitLaw (n : Type) [Fintype n] [DecidableEq n] : Prop :=
  ∀ (f : I × I → Matrix n n ℂ) (v : I → Matrix n n ℂ),
    (∀ i, Tendsto f (𝓝[univ ×ˢ Ioi 0] (i, (0 : I))) (𝓝 (v i))) → Continuous v

/-- The band may be chosen after both lifts. Its patches read the
same face expansions even if the intermediate marks are new. -/
theorem Band.Marking.pathLift (R : B.Marking)
    (window : WindowLaw) (bridge : BridgeLaw e) (proj : f.ψ.comp P.star.loc.ψ = e.loc.comp g)
    (hδ : e.base δ = 1) (hu : H.u * δ = 1)
    (dT : X.toArithmeticSystem = V.toArithmeticSystem)
    (rT : Y.toArithmeticSystem = L.toArithmeticSystem)
    (hU : ∀ s, (G s).U.val = (T ((polyChart S τ).H.loc s)).U ((polyChart S τ).H.loc s, 0))
    (loc : ∀ d, OnFace P π (T d))
    (overlap : MarkedStrip.ConstantChanges V) (hp : Continuous (fun u => (V.P u).val))
    (limits : LimitLaw n)
    {M : (G s).Lift (X.pull f) (Y.pull l) a} {N : (G t).Lift (X.pull f) (Y.pull l) b}
    (ha : AtRay A H T x M) (hb : AtRay A H T y N) :
    Nonempty (LinkFrame.PathLift G M N p) := by
  choose W near inside hw localPatch using fun i => R.patch window i rfl (loc (p i))
  choose Q hy hz using localPatch
  refine LinkFrame.path_of_patches M N dT rT p A H (reciprocal_base H hu hδ)
    ha.2.2 hb.2.2 (fun i => T (p i)) ?_ overlap hp B.pos R.m R.cont R.loop W hw near inside
    Q (fun v => B.log (v, 0)) ?_ ?_ ?_ ?_ (R.follows bridge f proj) limits
  · intro i u h
    rw [hU u, h]
  · intro i v _
    rw [hz i]
  · intro i
    rw [hy i]
    exact B.approach i
  · filter_upwards [ha.2.1] with i hi
    rw [hy 0, B.plane_left, (B.log_ends H hu i).1, ← ha.1, p.source]
    exact hi
  · filter_upwards [hb.2.1] with i hi
    rw [hy 1, B.plane_right, (B.log_ends H hu i).2, ← hb.1, p.target]
    exact hi


end SectionConjecture.LogBound.PlaneAnchor.Transport
