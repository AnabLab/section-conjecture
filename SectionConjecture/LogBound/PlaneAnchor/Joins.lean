import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SeedBoundary
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import OAI.NumberTheory.Transcendence.IteratedPeriods.DeRhamBundles
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.PolarizedVariations
import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-!
# Shared comparison data for the nodal curve (C2)

These are interfaces and conditional comparisons. The period entries
can be read before proving the classes are a basis. The section laws
are intentionally separate to allow independent arithmetic proofs.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneTest
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.AlgebraicGeometry.ZilberPink Coefficients Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies

variable {n : Type} [DecidableEq n] [Fintype n]

section Smooth
variable {H : Hall} {X U : Cell (SchFT H.A)} (j : U ⟶ X)
  (m : Marking H n X 1) (a : n → U.HN 1)

/-- Descent through the deleted divisor, with a fixed frame after shrinking. -/
def Lifted : Prop :=
  ∃ d : Basis n H.A (X.HN 1), ∀ l, Cell.pullN 1 j (d l) = a l

/-- Use the lifted cycles on the punctured fibres. Duality is imposed
only on classes restricted from X. -/
structure Cycles where
  atCycle : ∀ s : H.Mark, n → U.HB (Sp.pt (H.eval s)) ℂ 1 →ₗ[ℂ] ℂ
  dual (s : H.Mark) (i k : n) :
    atCycle s i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j
      (X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ (m.b s k))) =
        if k = i then 1 else 0

variable (C : Cycles j m)
open Opposite Geo Betti
open OAI.NumberTheory.Transcendence.Analytic

/-- One affine fibre and the same loop for all columns. -/
structure Fibre (s : H.Mark) where
  Y : SchFT ℂ
  smooth : Smooth Y.π
  v : Cell.Along (Cell.single Y) U (Sp.map (H.eval s))
  cart : v.IsCart
  h : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s)
  point : n → Y.pt (Sp.pt (RingHom.id ℂ))
  loop : ∀ i, Path (point i) (point i)
  path : n → ℝ → Y.pt (Sp.pt (RingHom.id ℂ))
  hs (i) : SmoothOn (path i) (Set.Icc 0 1)
  hp (i) (t : unitInterval) : path i t = loop i t
  read (i) (x) : C.atCycle s i x =
    loopValue (loop i) (Cell.singleB _ ℂ 1 Y (v.pullB ℂ 1 h x))

/-- Restriction of the chosen class to the affine fibre. -/
structure FormAt {s : H.Mark} (F : Fibre j m C s) (l : n) where
  ω : ((NΓ ℂ).obj (op F.Y)).E 1
  closed : ((NΓ ℂ).obj (op F.Y)).Cycle ω
  rep : (Cell.single F.Y).fromN 1 (F.v.pullN 1 (a l)) =
    F.Y.formsD 1 (((NΓ ℂ).obj (op F.Y)).cl ω)

variable {s : H.Mark} (F : Fibre j m C s) {l : n} (w : FormAt j m a C F l)

def value (i : n) : ℂ :=
  ∫ t in (0 : ℝ)..1, Analytic.Ext.eval (fun _ : Fin 1 => (1 : ℝ))
    ((asForm (RingHom.id ℂ) w.ω).eval (F.path i) t)

omit [Fintype n] in
theorem affine [Geo.Comparison] (i : n) :
    C.atCycle s i (U.periodN (H.eval s) 1 (a l)) = value j m a C F w i := by
  let := F.smooth
  rw [F.read, ← period_along F.v F.h, Cell.periodN_field, w.rep]
  exact loopValue_of_integral (asForm_closed _ w.closed)
    (Cell.restrictSmooth_period_formsD _ w.closed) (F.loop i) (F.hs i) (F.hp i)

/- No basis assumption here. Use this before the determinant argument. -/
omit [Fintype n] in
theorem before_basis [Geo.Comparison] (z : X.HN 1)
    (hz : Cell.pullN 1 j z = a l) (i : n) :
    C.atCycle s i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j
      (X.periodN (H.eval s) 1 z)) = value j m a C F w i := by
  rw [← IteratedPeriods.periodN_pullN_vertical, hz]
  exact affine j m a C F w i

theorem entry [Geo.Comparison] (d : Basis n H.A (X.HN 1))
    (hd : ∀ l, Cell.pullN 1 j (d l) = a l)
    (P : Panel 2 H n) (hp : m.DefinesPeriodFrame d P)
    (i : n) :
    (P.P s).val i l = value j m a C F w i := by
  have e := (FitsPeriod.expresses (s := H.eval s) (hp.period s)).eq l
  simp only [Function.comp_apply] at e
  rw [← affine, ← hd, IteratedPeriods.periodN_pullN_vertical, e]
  simp only [map_sum, map_smul]
  symm
  rw [Finset.sum_eq_single i]
  · exact (congrArg ((P.P s).val i l • ·) (C.dual s i i)).trans (by simp)
  · intro k _ hki
    exact (congrArg ((P.P s).val k l • ·) (C.dual s i k)).trans (by simp [hki])
  · simp

theorem actual [Geo.Comparison] [MarkedGeneratorLaws] (hX : Compatible X)
    (hd : Lifted j a) (Y : ∀ t, Fibre j m C t)
    (forms : ∀ t k, FormAt j m a C (Y t) k) :
    ∃ (d : Basis n H.A (X.HN 1)) (P : Panel 2 H n),
      (∀ l, Cell.pullN 1 j (d l) = a l) ∧ m.DefinesPeriodFrame d P ∧
      ∀ s i l, (P.P s).val i l = value j m a C (Y s) (forms s l) i := by
  obtain ⟨d, h⟩ := hd
  obtain ⟨P, hp, _⟩ := MarkedGeneratorLaws.panel 2 hX m d
  exact ⟨d, P, h, hp, fun t i k => entry j m a C (Y t) (forms t k) d h P hp i⟩

/-- The representatives used before the basis test and the actual cycles
and forms used for every column. -/
structure Readings where
  lift : n → X.HN 1
  restrict (k) : Cell.pullN 1 j (lift k) = a k
  cycles : Cycles j m
  fib : ∀ s, Fibre j m cycles s
  forms : ∀ s k, FormAt j m a cycles (fib s) k

/-- The matrix before the basis test. -/
def Readings.matrix (r : Readings j m a) (s : H.Mark) : Matrix n n ℂ :=
  Matrix.of fun i k => value j m a r.cycles (r.fib s) (r.forms s k) i

/-- Use this same frame to construct the pure coefficient. -/
structure Realizes (r : Readings j m a) (P : Panel 2 H n) where
  basis : Basis n H.A (X.HN 1)
  reps (k : n) : basis k = r.lift k
  frame : m.DefinesPeriodFrame basis P
  periods (s : H.Mark) : (P.P s).val = r.matrix j m a s

/-- The pure coefficient retains all marked arithmetic transports. -/
def Presents (P : Panel 2 H n) (D : Coeff H n) : Prop :=
  D.toArithmeticSystem = P.toArithmeticSystem ∧ D.P = P.P ∧
    (∀ s, D.flag s = (P.fiber s).F) ∧ D.w = 1

end Smooth
end SectionConjecture.LogBound.PlaneTest

namespace SectionConjecture.LogBound.PlaneAnchor

open Matrix
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {S J : Hall} {n y c r e : Type} [DecidableEq n] [Fintype n]
  [DecidableEq y] [Fintype y] [DecidableEq c] [Fintype c]
  [DecidableEq r] [Fintype r] [DecidableEq e] [Fintype e]

/-- Chosen section rays, rational collapse, Legendre invariant column,
and the full Hom coinvariant projection in those same ray markings. -/
structure SectionFrame (E : Tangent.Edge S.A J.A) (n c y : Type) where
  ray (s : S.Mark) : MarkedRay J E (S.eval s)
  collapse : S.Mark → Matrix n c ℚ
  line : S.Mark → Fin 2 → ℚ
  projection : S.Mark → Matrix y (n × Fin 2) ℚ

variable [Tangent.Current] {E : Tangent.Edge S.A J.A}
  (F : SectionFrame E n c y) (C₀ : Panel 2 S c) (Y : Panel 2 S y)
  (D : ArithmeticSystem 2 J n) (L : ArithmeticSystem 2 J (Fin 2))

/-- Compare the central classes at the same rays used for descent. -/
def SectionFrame.CollapseLaw : Prop :=
  ∀ s t r, (D.tr _ _ ((F.ray s).up (F.ray t) r)).val *
      (F.collapse s).map (algebraMap ℚ ℚ_[2]) =
    (F.collapse t).map (algebraMap ℚ ℚ_[2]) * (C₀.tr s t r).val

def SectionFrame.LineLaw : Prop :=
  ∀ s t r, (L.tr _ _ ((F.ray s).up (F.ray t) r)).val *ᵥ
    (algebraMap ℚ ℚ_[2] ∘ F.line s) = algebraMap ℚ ℚ_[2] ∘ F.line t

/-- The law supplied by descent on the full quotient. -/
def SectionFrame.QuotientLaw : Prop :=
  ∀ s t r, (Y.tr s t r).val * (F.projection s).map (algebraMap ℚ ℚ_[2]) =
    (F.projection t).map (algebraMap ℚ ℚ_[2]) *
      ((D.tensor L.dual).tr _ _ ((F.ray s).up (F.ray t) r)).val

/-- The maps share the very same central panel. -/
structure SpanMaps (C₀ : Panel 2 S c) (Y : Panel 2 S y)
    (R : Panel 2 S r) (A : Panel 2 S e) where
  includeC : C₀.Map Y
  monoC : includeC.Mono
  normalize : C₀.Map R
  epi : normalize.Epi
  restrictA : A.Map R
  monoA : restrictA.Mono

omit [Tangent.Current] in
theorem SpanMaps.relative {R : Panel 2 S r} {A : Panel 2 S e}
    (o : SpanMaps C₀ Y R A) : R.SQ Y :=
  ⟨c, inferInstance, inferInstance, C₀, o.includeC, o.normalize, o.monoC, o.epi⟩

end SectionConjecture.LogBound.PlaneAnchor
