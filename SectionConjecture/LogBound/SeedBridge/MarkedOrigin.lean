import SectionConjecture.LogBound.SeedBridge.SectorInputs
import SectionConjecture.LogBound.SeedBridge.SectorGate
import SectionConjecture.LogBound.PeriodFlags.ClosedLog

/-!
# The original marked data of the stage plans

Trperiod 1092–1157 and trmark 95–119. Keep the generic comparison
from the original desk to the field of the open, the second jet map
to the common desk and its actual generators. The abelian panel on the
common desk is the stated pullback of the original standard panel.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree Ordinary SeedCategory
open CategoryTheory Matrix MvPolynomial AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel

variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]


variable [Tangent.Current] {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

local notation "h₀" => n + AGp.dim (model Gav)

variable {U}

/-- The fixed part of `marked_sector_displays`. The test family, the
common refinement and the signs of both jet comparisons are retained. -/
structure MarkedOrigin (X : SectorInputs U hh hinj) where
  b : X.J.A
  x : X.J.Mark
  nonzero : b ≠ 0
  generic : Function.Injective (X.J.loc x).toRingHom
  original : ∀ a, X.J.loc x (X.f.ψ (X.p.ψ a)) = (X.D₀.val (X.p₀.ψ a)).val
  M : IntermediateField ℚ ℂ
  D : Desk M
  field : letI := D.val.toAlgebra; IsFractionRing D.A M
  g : Pass D X.J
  inlet : g.Inlet b
  unit : IsUnit (g.ψ b)
  mark : g.lift D.zero = x
  read : ∀ r, (D.val (g.ψ r) : ℂ) = X.J.loc x r
  alg : ∀ w : M, IsAlgebraic K w.val
  i : X.F₀ ≤ M
  T : FlagData M h₀
  jet : JetOver (IntermediateField.inclusion i).toRingHom X.t T
  coord : ∀ j, T.y j = D.val ((X.p.comp (X.f.comp g)).ψ (X.y j))
  row : ∀ δ, ((X.A.F.P.pull X.p).pull (X.f.comp g)).matrix D.val δ =
    boundaryConnection (T.dlog δ)
  curve : DetectedBox (n := X.N) (X.Y.pull (X.f.comp g)) X.u.β (X.u.dR.map g.ψ)
  logs : ∀ j, let v := (rescale (X.hz j)).comp (unitMap (X.hz j));
    DetectedBox (n := FI.of (Fin 2)) ((fourPanel (X.hz j)).pull (X.p.comp (X.f.comp g)))
      v.β (v.dR.map (X.p.comp (X.f.comp g)).ψ)
  tests : Tests (show Generators (initialDesk D) from Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D))
  share : SharedReturns (show Generators (initialDesk D) from Listed D curve.system (.id D) (fun j => (logs j).system)
    (fun _ => .id D)) curve.system (.id D)
  Q : Panel 2 D (Unit ⊕ Fin h₀)
  boundary : let q := X.p.comp (X.f.comp g);
    CommonBoundary (y := fun j => Units.map q.ψ.toMonoidHom (X.y j))
      (z := fun j => (X.z j).comp q.lift) (fun j => log_on_pass (X.hz j) q) Q
  offers : MarkedSource.Offers tests
    ⟨curve.system, .id D, T, (X.A.F.P.pull X.p).pull (X.f.comp g), Q⟩

/-- The source of the columns at every degree. -/
abbrev MarkedOrigin.source {X : SectorInputs U hh hinj} (O : MarkedOrigin X) :
    MarkedSource O.D h₀ :=
  ⟨O.curve.system, .id O.D, O.T, (X.A.F.P.pull X.p).pull (X.f.comp O.g), O.Q⟩

/-- Pass the symmetry of the second derivatives along both jet maps.
The first step uses injectivity in the direction back to the original desk. -/
theorem MarkedOrigin.closed {X : SectorInputs U hh hinj} (O : MarkedOrigin X) :
    O.source.Closed := by
  have atBase (i j l) :
      X.t.δ i (X.t.dlog (X.t.δ j) l) = X.t.δ j (X.t.dlog (X.t.δ i) l) := by
    apply X.σ.injective
    rw [X.orig.deriv, X.orig.deriv, X.orig.log, X.orig.log]
    exact U.flagData_dlog_closed hh hinj (X.cart.liftBasis X.A.b) i j l
  unfold MarkedSource.Closed
  intro i j l
  have r := congrArg (IntermediateField.inclusion O.i).toRingHom (atBase i j l)
  rw [O.jet.deriv, O.jet.deriv, O.jet.log, O.jet.log] at r
  exact r

set_option maxHeartbeats 400000 in
/-- Choose the desk once, before specializing to a stage. -/
theorem SectorInputs.origin (X : SectorInputs U hh hinj) (positive : 0 < h₀) :
    Nonempty (MarkedOrigin X) := by
  obtain ⟨b, x, hb, hx, same, M, D, field, g, inlet, unit, mark, read, alg,
    i, T, jet, coord, row, curve, logs, _, _, tests, share, rest⟩ :=
    marked_sector_displays.{0, 0, 0} U X.A X.hL X.D₀ X.p₀ X.bij X.frac₀ X.cart X.e X.hgen hh
    hinj X.orig X.hσ X.α X.φ X.hφ X.y X.hy X.ht X.p X.hp X.Y X.C₀ X.R X.m X.sound X.growth X.w X.d
    X.W X.Fil X.hz X.hi X.ak X.f X.he X.hf X.fourA X.fourY X.u X.hu X.ay
  obtain ⟨Q, boundary, offers⟩ := rest positive
  exact ⟨⟨b, x, hb, hx, same, M, D, field, g, inlet, unit, mark, read, alg, i, T,
    jet, coord, row, curve, logs, tests, share, Q, boundary, offers⟩⟩

end SectionConjecture.LogBound.SeedBridge
