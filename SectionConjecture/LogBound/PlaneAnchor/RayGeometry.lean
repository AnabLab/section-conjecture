import SectionConjecture.LogBound.PlaneAnchor.CentralFamily
import SectionConjecture.LogBound.PlaneAnchor.PencilAdjoints
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMarking
import SectionConjecture.LogBound.PlaneAnchor.RadialSweep
import SectionConjecture.LogBound.PlaneAnchor.StraightSection

/-!
# Adapted loops at one point of the plane pencil

Use one geometric point of the base, before choosing a mark above it.
The motion and every projected loop refer to the same geometric pinch.
The limit of the projective image, the order of the branches and the
component representatives are retained for the period comparisons.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Betti PlaneEquation Cell Filter CurveAnchor
open scoped Topology unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J)
  {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "axis₀" => OAI.AlgebraicGeometry.ZilberPink.Transport.splice (0 : Terms d → ℂ)

open Smoothing Smoothing.Necks

/-- Tree P, non-tree Q and the other attachments. Self-nodes do not
use the tree edge. -/
def pencilSigns (S : PlaneSpread H.A (H.loc s₀).toRingHom) :
    ((S.o ⊕ S.a) ⊕ Unit) → ℤ
  | .inl (.inl _) => 0
  | _ => 1

/-- A single ray, positive turn and pinch at a point of the incidence
chart. The upper end is on the original projective model. -/
structure RayCut (x : J.Pt) where
  ray : MarkedRay L.P.star.U.H (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s) x.toRingHom
  width : ℝ
  pos : 0 < width
  coord : ∀ i : I, (ray.ray.point i).comp L.P.p.toRingHom =
    eval₂Hom x.toRingHom (axis₀ ((i : ℂ) * width))
  log : ∀ i : I, 0 < i → ray.ray.z i =
    (Real.log ((i : ℝ) * width) : ℂ) / (2 * Real.pi * Complex.I)
  logs : ContinuousOn ray.ray.z (Set.Ioi 0)
  star : ∀ i : I, 0 < i → L.P.coords (L.P.star.U.H.loc (ray.lift i)) =
    eval₂Hom x.toRingHom (axis₀ (Puiseux.q (ray.ray.z i)))
  circles : ∀ i : I, 0 < i → ∀ j : I,
    eval₂ x.toRingHom (axis₀ (Puiseux.q (ray.ray.z i + (j : ℂ)))) L.F ≠ 0
  last : L.P.star.U.H.Mark
  path : Path (ray.lift 1) last
  closes : L.P.star.U.H.loc (ray.lift 1) = L.P.star.U.H.loc last
  winds : ∀ j, L.P.coords (L.P.star.U.H.loc (path j)) =
    eval₂Hom x.toRingHom (axis₀ (Puiseux.q (ray.ray.z 1 + (j : ℂ))))
  f : C((model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc (ray.lift 1))),
    r.I.Z.pt (J.seat x))
  sweeps : ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
    Nonempty (Transport.RadialSweep L.central L.generic (cut ray t ht) t ray f)

variable {x : J.Pt}

/-- The smooth fibre varies along the punctured ray. Only its image in
the projective plane needs to extend at zero. -/
structure RayMotion (D : RayCut r L x) where
  move : C(↥(Set.Ioi (0 : I)) ×
    (model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1))),
    (model L.coeffsAt).X.pt ℂ)
  covers : ∀ t y, (model L.coeffsAt).π.pt (move (t, y)) =
    L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift t.val))
  start : ∀ y, move (⟨1, by simp⟩, y) = y.val
  project : C(I ×
    (model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1))),
    (PSpace (Fin 3)).pt ℂ)
  onStar : ∀ (t : ↥(Set.Ioi (0 : I))) y,
    project (t.val, y) = (model L.coeffsAt).j.pt (move (t, y))
  atZero : ∀ y, project (0, y) = (model W.a).incl ((W.m.hom.an _) (r.z.pt (D.f y)))

def movePoint {x y : J.Pt} (e : x = y) (z : r.I.Z.pt (J.seat x)) :
    r.I.Z.pt (J.seat y) := e ▸ z

def movePath {x y : J.Pt} (e : x = y) {z : r.I.Z.pt (J.seat x)} (γ : Path z z) :
    Path (movePoint r e z) (movePoint r e z) := by
  subst y
  exact γ

/-- The paths used on the central fibre start and finish at the ordered
branches. Preserve their full parametrizations under projection. -/
def Projects {B : Type} (x : J.Pt) (i : B ⊕ G) {z : r.I.Z.pt (J.seat x)}
    (γ : Path z z) : Prop :=
  ∀ s : J.Mark, ∀ e : x = J.loc s,
    ∃ t : r.I.Return s (fun y => (model W.a).incl ((W.m.hom.an _) (r.z.pt y))),
      t.traces (movePath r e γ) r.eo r.ea i

variable [DecidableEq S.o] [DecidableEq S.a]

set_option maxHeartbeats 500000 in
/-- Dual loops in the adapted smooth marking. No period inputs occur in
this choice. The component loops come from the normalization and the
full returns include motion on the joining line. -/
structure RayLoops (B : Type) [Fintype B] [DecidableEq B] (D : RayCut r L x) where
  w : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1
  shift : ∀ i, Marking.remark D.closes (w.b (D.ray.lift 1) i) =
    ∑ j, (1 + Smoothing.logRows B (pencilSigns S)) j i • w.b D.last j
  descent : Loops.Descent D.f ((w.b (D.ray.lift 1)).map (singleB _ ℚ 1 _))
  base : Rows S B →
    (model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))
  γ : ∀ i, Path (base i) (base i)
  dual : ∀ i k, loopValue (γ i) (singleB _ ℚ 1 _ (w.b (D.ray.lift 1) k)) =
    if k = i then 1 else 0
  waist : ∀ i j, PSpace.Rep
    ((model W.a).incl ((W.m.hom.an _) (r.z.pt (D.f (γ (.inl i) j)))))
    ![x (r.p.ψ (W.ν (.inl i) 0)), 1, x (r.p.ψ (W.ν (.inl i) 2))]
  returns : ∀ i : B ⊕ ((S.o ⊕ S.a) ⊕ Unit),
    Projects r x i ((γ (.inr i)).map D.f.continuous)
  component : ComponentBasis B (∅ : Set (r.I.C.pt (J.seat x)))
  rank : Module.finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B
  onCurve : ∀ i j, D.f (γ (.inr (.inl i)) j) =
    (r.I.c ≫ r.I.π).an (J.seat x) (component.q i j)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
