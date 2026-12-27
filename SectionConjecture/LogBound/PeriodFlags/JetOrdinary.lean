import SectionConjecture.LogBound.PeriodFlags.RelativeFlag
import SectionConjecture.LogBound.AbelianPanel.Standard
import SectionConjecture.LogBound.KummerPanel.Four
import SectionConjecture.LogBound.PlaneAnchor.Joins
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Generation
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.TensorClosure
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Auxiliary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleClosure

/-!
# Ordinary generation in the monomial coordinates of (14.4)

Trperiod 1035–1155. These statements use an ordinary chart and its generic
field throughout. The application uses the base of the common span and
the same basis of invariant forms as ScalarOpen.flagData. The common
Tate twist occurs later. The detector route does not invoke Slot.GenK.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open KummerPanel PlaneAnchor

variable {H : Hall} {h : ℕ}

/-- The path coordinate in the dual of the raw cohomology basis is
minus the boundary variable (AbelianPanel/Shift, path_period). Hence
multiplying by that first basis element gives minus the old monomial.
Multiplying by a linear coordinate increments its exponent. -/
def productMatrix (h m : ℕ) :
    Matrix (Request h (m+1)) (Request h m × (Unit ⊕ Fin h)) ℚ :=
  Matrix.of fun ν p => match p.2 with
    | .inl _ => if ν.exp = p.1.exp then -1 else 0
    | .inr i => if ν.exp = p.1.exp + Pi.single i 1 then 1 else 0

/-- Recursive symmetric multiplication in both prescribed frames. Each
quotient map is a map of panels, including its dyadic transport law. -/
inductive PolynomialPower (A : Panel 2 H (Unit ⊕ Fin h)) :
    (m : ℕ) → Panel 2 H (Request h m) → Prop
  | zero : PolynomialPower A 0 (Panel.powers 2 H (Request h 0) 0)
  | succ {m : ℕ} {P : Panel 2 H (Request h m)} {Q : Panel 2 H (Request h (m+1))}
      (prev : PolynomialPower A m P) (f : (P.tensor A).Map Q) (epi : f.Epi)
      (betti : f.β = productMatrix h m)
      (dr : f.dR = (productMatrix h m).map (algebraMap ℚ H.A)) :
      PolynomialPower A (m+1) Q

/-- From the Kummer basis (loop, path), include loop j and use the
same path coordinate for every j. -/
def torusColumn (j : Fin h) : Matrix (Unit ⊕ Fin h) (Fin 2) ℚ :=
  Matrix.of fun i p => if i = (if p = 0 then Sum.inr j else Sum.inl ()) then 1 else 0

/-- Raw boundary-first cohomology coordinates, prior to the path sign
in productMatrix. -/
def boundaryConnection {K : Type} [Field K] (v : Fin h → K) : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) K :=
  Matrix.of fun i j => match i, j with
    | .inl _, .inr k => v k
    | _, _ => 0

/-- Map from the direct sum of coordinate Kummer panels to the torus
relative panel. The two columns at each coordinate are loop and path. -/
def torusTotal (h : ℕ) : Matrix (Unit ⊕ Fin h) (Fin h × Fin 2) ℚ :=
  Matrix.of fun i a => torusColumn a.1 i a.2

/-- The boundary columns of the Kummer systems yield one common line.
We specify the kernel as well as both matrices of the coordinate maps. -/
structure CommonBoundary {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j))
    (B : Panel 2 H (Unit ⊕ Fin h)) : Prop where
  arrow (j : Fin h) : ∃ f : (kummerPanel (hz j)).Map B,
    f.β = torusColumn j ∧ f.dR = (torusColumn j).map (algebraMap ℚ H.A)
  onto : Function.Surjective (torusTotal h).mulVec
  kernel (a : Fin h) : LinearMap.ker (torusTotal h).mulVecLin =
    Submodule.span ℚ (Set.range fun j : Fin h =>
      Pi.single (j, (1 : Fin 2)) (1 : ℚ) - Pi.single (a, (1 : Fin 2)) 1)

variable {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq L] [Fintype L]

/-- The actual generators are the large curve panel and the rescaled
Kummer panels. All intermediate systems and morphisms live on H. -/
inductive Built (Y : Panel 2 H I) (Z : Fin h → Panel 2 H (Fin 2)) :
    {J : Type} → [DecidableEq J] → [Fintype J] → Panel 2 H J → Prop where
  | curve : Built Y Z Y
  | coordinate (j : Fin h) : Built Y Z (Z j)
  | unit : Built Y Z (Panel.tate 2 H 0)
  | sum {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
      {P : Panel 2 H J} {Q : Panel 2 H L} :
      Built Y Z P → Built Y Z Q → Built Y Z (P.sum Q)
  | tensor {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
      {P : Panel 2 H J} {Q : Panel 2 H L} :
      Built Y Z P → Built Y Z Q → Built Y Z (P.tensor Q)
  | sub {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
      {P : Panel 2 H J} {Q : Panel 2 H L} (f : P.Map Q) :
      f.Mono → Built Y Z Q → Built Y Z P
  | quot {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
      {P : Panel 2 H J} {Q : Panel 2 H L} (f : P.Map Q) :
      f.Epi → Built Y Z P → Built Y Z Q

/-- The unit multiplicity factor labels the requests, without erasing
repetitions of the second summand. -/
def jetSum {d R : ℕ} (P : Panel 2 H (Request h d)) (Q : Panel 2 H (Request h (R-1))) :
    Panel 2 H (Ix h d R) :=
  P.sum ((Panel.powers 2 H (Request h d) 0).tensor Q)

variable {K : Type} [Field K] [CharZero K] {d R : ℕ}
  {Y : Panel 2 H I} {Z : Fin h → Panel 2 H (Fin 2)}
  {A B : Panel 2 H (Unit ⊕ Fin h)}
  {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}

/-- What an ordinary flag category has to remember about the plain
panels. The map is read with the supplied de Rham matrix at the generic
point. The implementation must retain the original Betti matrix on the
open when witnessing Map. -/
structure PanelView (C : FlagCategory K) (φ : H.A →+* K) where
  obj {J : Type} [DecidableEq J] [Fintype J] : Panel 2 H J → C.Obj J
  unit : C.Map C.unit (obj (Panel.tate 2 H 0)) 1
  sum {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
    (P : Panel 2 H J) (Q : Panel 2 H L) : C.Map (C.sum (obj P) (obj Q)) (obj (P.sum Q)) 1
  tensor {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
    (P : Panel 2 H J) (Q : Panel 2 H L) : C.Map (C.tensor (obj P) (obj Q)) (obj (P.tensor Q)) 1
  arrow {J L : Type} [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]
    {P : Panel 2 H J} {Q : Panel 2 H L} (f : P.Map Q) :
    C.Map (obj P) (obj Q) (f.dR.map φ)

variable {C : FlagCategory K} {φ : H.A →+* K}

/-- A playable object with scalar action on the specified panel. -/
def PanelView.Detected (v : PanelView C φ) (P : Panel 2 H J) : Prop :=
  P.Sound ∧ ∃ X : C.FlagObject J, X.obj = v.obj P ∧ X.conn = P.matrix φ ∧ X.HasScalarAction

/-- The geometric input. Only the two actual operations on the
prescribed bases are needed here. -/
def TorusAssembly (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)) : Prop :=
  0 < h → ∃ B, CommonBoundary hz B ∧ B.Sound

/-- Existence of the complete sequence of signed monomial quotients for each fixed degree. -/
def SymmetricAssembly (A : Panel 2 H (Unit ⊕ Fin h)) : Prop :=
  A.Sound → ∀ d : ℕ, ∃ P, PolynomialPower A d P

/-- Identify the common path quotient and symmetric powers with objects
generated by the original span, keeping its very same middle panel. -/
def BuiltJet {U : Panel 2 H J} {V : Panel 2 H L} (_s : SpanMaps U Y V A)
    {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R-1))}
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)) : Prop :=
  0 < h → CommonBoundary hz B → PolynomialPower A d P → PolynomialPower B (R-1) Q →
    Built Y (fun j => fourPanel (hz j)) (jetSum (R := R) P Q)

/-- Connection comparison. The abelian row is taken in the *same* Lie
basis used for the flag. The Kummer row comes from the actual units. -/
def JetConnection (T : FlagData K h) (φ : H.A →+* K)
    {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R-1))}
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)) : Prop :=
  0 < h → 0 < R → (∀ j, φ (y j) = T.y j) →
  A.Sound → (∀ δ, A.matrix φ δ = boundaryConnection (T.dlog δ)) →
  CommonBoundary hz B → PolynomialPower A d P → PolynomialPower B (R-1) Q →
    (jetSum (R := R) P Q).matrix φ = conn T d R

/-- Induct using the horizontal maps, transporting a playable test as
well as scalar action at every subobject and quotient. -/
def DetectorClosure (v : PanelView C φ) : Prop :=
  ∀ {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {h : ℕ} (Y : Panel 2 H I) (Z : Fin h → Panel 2 H (Fin 2)) (P : Panel 2 H J),
    v.Detected Y → (∀ j, v.Detected (Z j)) → Built Y Z P → v.Detected P

/-- One application of ordinary generation, after all presentations.
The defining interpretation of CR must give a finite central derivation.
No mark, scale, return or choice of detector width is quantified here. -/
theorem ordinary_generation (T : FlagData K h) (v : PanelView C φ)
    (rich : C.Rich) (tr : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (close : DetectorClosure v) (curve : v.Detected Y) (units : ∀ j, v.Detected (Z j))
    (X : Panel 2 H (Ix h d R)) (built : Built Y Z X) (matrix : X.matrix φ = conn T d R) :
    C.CR (v.obj X) (flag T d R) := by
  obtain ⟨_, F, hF, hc, pin⟩ := close Y Z X curve units built
  rw [← hF]
  refine FlagCategory.generates C rich tr F pin _ (flag_good T d R) ?_
  rw [hc, matrix]
  exact flag_griff T d R

/-- Step 7 for a supplied span of the curve panel and an actual list
of units. The separate hypotheses are universal construction statements,
so all uses refer to one B and the same two symmetric powers. -/
theorem generated_with_coordinates (T : FlagData K h) (v : PanelView C φ)
    (rich : C.Rich) (tr : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (close : DetectorClosure v)
    {U : Panel 2 H J} {V : Panel 2 H L} (s : SpanMaps U Y V A)
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j))
    (curve : v.Detected Y) (units : ∀ j, v.Detected (fourPanel (hz j)))
    (hh : 0 < h) (d R : ℕ) (hR : 0 < R) (coords : ∀ j, φ (y j) = T.y j)
    (sound : A.Sound) (row : ∀ δ, A.matrix φ δ = boundaryConnection (T.dlog δ))
    (torus : TorusAssembly hz)
    (powers : ∀ B : Panel 2 H (Unit ⊕ Fin h), SymmetricAssembly B)
    (build : ∀ {B : Panel 2 H (Unit ⊕ Fin h)}
      {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R-1))},
      BuiltJet (R := R) (B := B) (P := P) (Q := Q) s hz)
    (compare : ∀ {B : Panel 2 H (Unit ⊕ Fin h)}
      {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R-1))},
      JetConnection (R := R) (A := A) (B := B) (P := P) (Q := Q) T φ hz) :
    ∃ (B : Panel 2 H (Unit ⊕ Fin h))
      (P : Panel 2 H (Request h d)) (Q : Panel 2 H (Request h (R-1))),
      CommonBoundary hz B ∧ PolynomialPower A d P ∧ PolynomialPower B (R-1) Q ∧
      let X := jetSum (R := R) P Q
      Built Y (fun j => fourPanel (hz j)) X ∧ X.matrix φ = conn T d R ∧
      C.CR (v.obj X) (flag T d R) := by
  obtain ⟨B, boundary, hs⟩ := torus hh
  obtain ⟨P, hp⟩ := powers A sound d
  obtain ⟨Q, hq⟩ := powers B hs (R-1)
  have built := build (B := B) (P := P) (Q := Q) hh boundary hp hq
  have eqn := compare (B := B) (P := P) (Q := Q) hh hR coords sound row boundary hp hq
  exact ⟨B, P, Q, boundary, hp, hq, built, eqn,
    ordinary_generation T v rich tr close curve units _ built eqn⟩

end SectionConjecture.LogBound.PeriodFlags
