import Mathlib.Algebra.MvPolynomial.PDeriv
import SectionConjecture.LogBound.PlaneAnchor.CentralCone
import SectionConjecture.LogBound.PlaneAnchor.IncidenceSpread
import SectionConjecture.LogBound.PlaneAnchor.JoiningPeriod
import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import SectionConjecture.LogBound.PlaneAnchor.NodalTurn

/-!
# The marked return paths at time zero

Prefix II of #3672. The rational collapse and the finite part of the
period matrix use the same paths on the normalization. Keep the tree
edge at P. On the curve read from the second mark back to the first,
then close an attachment by the forward path on the joining line.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Module Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell SFT Betti Analytic
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {H : Hall} (I : IncidenceSpread H)

local notation "T" => SFT.base (Sp H.A)

/-- The marking used in both the central panel and the comparison with Z. -/
structure Marked where
  c : Type
  [fin : Fintype c]
  [dec : DecidableEq c]
  D : Basis c H.A ((Cell.cone I.cone).HN 1)
  m : Marking H c (Cell.cone I.cone) 1
  C₀ : Panel 2 H c
  frame : m.DefinesPeriodFrame D C₀
  sound : C₀.Sound
  unit : (Panel.tate 2 H 0).Map C₀
  mono : unit.Mono
  row : Cell.plus.inr ((single I.O).plus (single I.A)) (single T) ≫ I.cone =
    singleMap I.Q - singleMap I.P

attribute [instance] Marked.fin Marked.dec

/-- Reuse precisely the given marking of the reduced incidence cone. -/
def Marked.central {I : IncidenceSpread H} (M : I.Marked) : CentralCone H where
  O := I.O
  A := I.A
  C := I.C
  g := I.cone
  P := I.P
  Q := I.Q
  row := M.row
  c := M.c
  b := M.m.b H.zero
  D := M.D
  m := M.m
  C₀ := M.C₀
  mark_b := rfl
  frame := M.frame
  sound := M.sound
  unit := M.unit
  unit_mono := M.mono

variable {I} {o a B : Type} (eo : o → (T ⟶ I.O)) (ea : a → (T ⟶ I.A)) (s : H.Mark)


local notation "sℂ" => Sp.pt (RingHom.id ℂ)
local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)

/-- The prescribed comparison of the two classes in the full incidence cone. -/
def SameClass (I : IncidenceSpread H) (s : H.Mark)
    (w : (Cell.cone I.cone).HB (H.seat (H.loc s)) ℚ 1) (z : (single I.Z).HB (H.seat (H.loc s)) ℚ 1) : Prop :=
  let α := Cell.plus.desc (Cell.plus.desc
    (Cell.plus.desc (singleMap I.o) (singleMap I.attach))
    (singleMap I.eQ)) (singleMap I.eP)
  let β := Cell.plus.desc (singleMap I.c) (singleMap I.l)
  let d := singleMap (I.branch true) - singleMap (I.branch false)
  ∃ (h : α ≫ d = I.map ≫ β) (k : d ≫ singleMap I.π = 0)
    (sq : Cell.plus.fst _ (single T) ≫ I.cone = I.map ≫ I.contract),
    pullB (H.seat (H.loc s)) ℚ 1 (coneMap I.map I.cone (Cell.plus.fst _ (single T)) I.contract sq) w =
      pullB (H.seat (H.loc s)) ℚ 1 (coneMap I.map d α β h ≫ coneDesc d (singleMap I.π) k) z

/-- A smooth parametrization on the normalization. Only the integration
path has to lie in the finite plane. The parameter runs in the reverse
direction to the relative path p. -/
structure Return (I : IncidenceSpread H) (s : H.Mark)
    (view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ) where
  X : SchFT ℂ
  [smoothX : Smooth X.π]
  c : SFT.Cart (Sp.map (H.eval s)) X I.C
  seat_eq : (Sp.map (H.eval s)).pt sℂ = (H.seat (H.loc s))
  x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)
  p : Route x sℂ
  F : ℝ → X.pt sℂ
  smooth : SmoothOn F (Set.Icc 0 1)
  path : ∀ t : unitInterval, F t = p.symm t
  xy : ℝ → Fin 2 → ℂ
  affine : ∀ t : unitInterval, PSpace.Rep
    (view ((I.c ≫ I.π).an (H.seat (H.loc s)) (c.ptEquiv' seat_eq (F t)))) ![xy t 1, 1, xy t 0]

attribute [instance] Return.smoothX

variable {s} {view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ}

def Return.atCurve (r : I.Return s view) (t : unitInterval) : I.C.pt (H.seat (H.loc s)) :=
  r.c.ptEquiv' r.seat_eq (r.F t)

def Return.atZ (r : I.Return s view) (t : unitInterval) : I.Z.pt (H.seat (H.loc s)) :=
  (I.c ≫ I.π).an (H.seat (H.loc s)) (r.atCurve t)

abbrev FormPoly := MvPolynomial (Fin 2) ℂ

/-- The unscaled integral on the normalization. -/
def Return.integral (r : I.Return s view) (P Q : FormPoly) : ℂ :=
  ∫ t in (0 : ℝ)..1, MvPolynomial.eval (r.xy t) P * deriv (fun v => r.xy v 0) t +
    MvPolynomial.eval (r.xy t) Q * deriv (fun v => r.xy v 1) t

/-- First return on the normalization to P, then close on the line. -/
def Return.joins (r : I.Return s view) {z : I.Z.pt (H.seat (H.loc s))} (γ : Path z z)
    (b : T ⟶ I.C) (k : T ⟶ I.J) : Prop :=
  r.atCurve 0 = b.an (H.seat (H.loc s)) (basePt _) ∧ r.atCurve 1 = I.P.an (H.seat (H.loc s)) (basePt _) ∧
  ∃ (q : Path (I.jP.an (H.seat (H.loc s)) (basePt _)) (k.an (H.seat (H.loc s)) (basePt _)))
    (u : Path z ((I.l ≫ I.π).an (H.seat (H.loc s)) (I.jP.an (H.seat (H.loc s)) (basePt _))))
    (v : Path ((I.l ≫ I.π).an (H.seat (H.loc s)) (I.jP.an (H.seat (H.loc s)) (basePt _))) z),
    (∀ t, u t = r.atZ t) ∧ (∀ t, v t = (I.l ≫ I.π).an (H.seat (H.loc s)) (q t)) ∧ γ = u.trans v

/-- The loop on Z is the projected return for component and self-node
rows. For a joining row the time on the line is also included. -/
def Return.traces (r : I.Return s view) {z : I.Z.pt (H.seat (H.loc s))} (γ : Path z z)
    (eo : o → (T ⟶ I.O)) (ea : a → (T ⟶ I.A)) : B ⊕ G → Prop
  | .inl _ => r.atCurve 0 = r.atCurve 1 ∧ ∀ t, γ t = r.atZ t
  | .inr (.inl (.inl i)) =>
      r.atCurve 0 = (eo i ≫ I.r true).an (H.seat (H.loc s)) (basePt _) ∧
      r.atCurve 1 = (eo i ≫ I.r false).an (H.seat (H.loc s)) (basePt _) ∧ ∀ t, γ t = r.atZ t
  | .inr (.inl (.inr i)) => r.joins γ (ea i ≫ I.b) (ea i ≫ I.k)
  | .inr (.inr _) => r.joins γ I.Q I.jQ

/-- All rational rows of one pinch, including the descent comparison and
the component test. The level zero curve and the arithmetic collapse
use exactly the same matrix A. -/
structure Paths [Fintype B] [Fintype o] [Fintype a] [DecidableEq B] [DecidableEq o] [DecidableEq a]
    (M : I.Marked)
    (eo : o → (T ⟶ I.O)) (ea : a → (T ⟶ I.A)) (s : H.Mark)
    (view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ) (p : G → ℤ)
    (A : Matrix N M.c ℚ) where
  ret : B ⊕ G → I.Return s view
  base : B ⊕ G → I.Z.pt (H.seat (H.loc s))
  γ : ∀ t, Path (base t) (base t)
  traces : ∀ t, (ret t).traces (γ t) eo ea t
  m₀ : M.c → (single I.Z).HB (H.seat (H.loc s)) ℚ 1
  agrees : ∀ k, I.SameClass s (M.m.b s k) (m₀ k)
  inj : Function.Injective A.mulVec
  exactRows : LinearMap.range A.mulVecLin = LinearMap.ker (Smoothing.logRows B p).mulVecLin
  waist : ∀ i k, A (.inl i) k = 0
  read : ∀ t k, A (.inr t) k = loopValue (γ t) (singleB (H.seat (H.loc s)) ℚ 1 I.Z (m₀ k))
  component : (single I.C).HB (H.seat (H.loc s)) ℚ 1 →ₗ[ℚ] B → ℚ
  detects : Function.Injective component
  restriction : ∀ i k, A (.inr (.inl i)) k =
    component (pullB (H.seat (H.loc s)) ℚ 1 (inCone I.cone) (M.m.b s k)) i

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {o a B : Type} [Fintype B] [Fintype o] [Fintype a]

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)

variable
  [DecidableEq B] [DecidableEq o] [DecidableEq a]
  {H : Hall} {I : IncidenceSpread H} {M : I.Marked}
  {eo : o → (SFT.base (Sp H.A) ⟶ I.O)} {ea : a → (SFT.base (Sp H.A) ⟶ I.A)}
  {s : H.Mark} {view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ}

/-- The two readings required of the raw limit in the adapted basis.
The second applies to any combination of the measured numerators
represented by P dx + Q dy with zero restriction on the joining line. -/
structure Paths.Reads {p : G → ℤ} {A : Matrix N M.c ℚ}
    (paths : Paths (B := B) (I := I) M eo ea s view p A)
    (U : Matrix N N ℂ) (f : FormPoly) (col : N → FormPoly)
    (node : G → Fin 2 → ℂ) : Prop where
  waist : ∀ i : G, ∃ r : ℂ, r ≠ 0 ∧ ∀ v : N → ℂ,
    (U *ᵥ v) (.inl i) = r * eval (node i) (∑ k : N, MvPolynomial.C (v k) * col k)
  path : ∀ (v : N → ℂ) (P Q D : FormPoly),
    (∑ k : N, MvPolynomial.C (v k) * col k) = P * pderiv 1 f - Q * pderiv 0 f + D * f →
    (∀ z : ℂ, eval ![z, 0] P = 0) →
    ∀ t : B ⊕ G, (U *ᵥ v) (.inr t) = (paths.ret t).integral P Q

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
