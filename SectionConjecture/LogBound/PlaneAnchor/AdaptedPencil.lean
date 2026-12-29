import SectionConjecture.LogBound.PlaneAnchor.CentralReduction
import SectionConjecture.LogBound.PlaneAnchor.FaceResidue
import SectionConjecture.LogBound.PlaneAnchor.NodalWeights
import SectionConjecture.LogBound.PlaneAnchor.PencilTrials
import SectionConjecture.LogBound.PlaneAnchor.PairedSubdivisions
import SectionConjecture.LogBound.CurveAnchor.Ray
import SectionConjecture.LogBound.PlaneAnchor.PlaneBoundaryLink
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMarking
import SectionConjecture.LogBound.PlaneAnchor.SweepCollapse
import SectionConjecture.LogBound.PlaneAnchor.StraightSection

/-!
# Adapted periods on the labelled plane pencil

For trperiod, Lemma `lem:gen`, and C2 of #2721, fix the paths used for both the
collapse and the periods before computing the two raw readings on the face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open Analytic Betti IncidenceSpread PlaneEquation PlaneTest LinkFrame Cell
open PeriodBounds.FlagInterpolation
open GradedPolarizationLaws Filter CurveAnchor Smoothing.CollapseTower
open scoped Topology unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J)
  {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
  (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
  (hb : ∀ i, IsUnit (eval (r.p.ψ ∘ W.ν i) (form b)))
  (M : r.I.Marked)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable [BettiMarkingLaws] [TracePurity] [Purity] [BettiExcision]
  [ArtinKit] [ConnectingMapLaws] [Geo.Comparison] [TopSite.LocalSlice.{0,0}]

section Rows

variable [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]
  (m : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1)
  (lat : m.Lattice) (u : L.Adjoints W.hd m)
  (m₀ : Marking J M.c (single r.I.Z) 1)
  (agree : ∀ s k, r.I.SameClass s (M.m.b s k) (m₀.b s k))
  (V : Panel 2 L.P.star.U.H (Rows S B))
  (per : ∀ s, (V.P s).val = (L.measured W.hd m lat u).matrix s)

local notation "N" => Rows S B

/-- The section pinches use the original rational coordinates at the outer
end of each ray. The sweep comparison shrinks the cut along this very ray. -/
structure Pinched {p : G → ℤ} {U : J.Pt → Matrix N N ℂ} {A : J.Mark → Matrix N M.c ℚ}
    (v : PlaneChart.SectionValues L.D V (Smoothing.logRows B p) U A) where
  pinch : ∀ s,
    C((model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc ((v.ray s).lift 1))),
    r.I.Z.pt (J.seat (J.loc s)))
  matrix : ∀ s, Expresses (v.collapse s) (pullCell (pinch s) 1 ℚ ∘ m₀.b s)
    (m.b ((v.ray s).lift 1))
  sweeps : ∀ s, ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
    Nonempty (Transport.RadialSweep L.central L.generic (cut (v.ray s) t ht) t
      (v.ray s) (pinch s))

local notation "φ" => algebraMap ℚ ℂ
local notation "axis₀" => OAI.AlgebraicGeometry.ZilberPink.Transport.splice (0 : Terms d → ℂ)

/-- A class represented by a loop in a prescribed open set in the product
of the time interval and the projective plane. The loop need not be based
at a fixed affine point. -/
def InTube (t : L.P.star.U.H.Mark) (row : N → ℚ)
    (O : Set (I × (PSpace (Fin 3)).pt ℂ)) : Prop :=
  ∃ (x : (model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc t))) (γ : Path x x),
    (∀ i, (i, (model L.coeffsAt).incl (γ i)) ∈ O) ∧
    ∀ k, loopValue γ (singleB _ ℚ 1 (model L.coeffsAt).sft (m.b t k)) = row k

/-- Use the same branch, lift and row change above a given complex point.
A turn starts at the actual marked point on a short cut of that branch. -/
structure PencilRays (p : G → ℤ) where
  ray : ∀ s, MarkedRay L.P.star.U.H
    (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s) (J.eval s)
  change : J.Mark → GL N ℚ
  same : ∀ s t, J.loc s = J.loc t → change s = change t ∧
    (ray s).lift = (ray t).lift ∧ (ray s).ray.z = (ray t).ray.z
  straight : ∀ s, ∃ w : ℝ, 0 < w ∧
    (∀ i : I, ((ray s).ray.point i).comp L.P.p.toRingHom =
      eval₂Hom (J.eval s) (axis₀ ((i : ℂ) * w))) ∧
    ∀ i : I, 0 < i → (ray s).ray.z i =
      (Real.log ((i : ℝ) * w) : ℂ) / (2 * Real.pi * Complex.I)
  turn : ∀ s, ∀ᶠ i in 𝓝[>] (0 : I),
    ∃ (t : L.P.star.U.H.Mark) (γ : Path ((ray s).lift i) t),
      (∀ j, L.P.coords (L.P.star.U.H.loc (γ j)) =
        eval₂Hom (J.eval s) (axis₀ (Puiseux.q ((ray s).ray.z i + (j : ℂ))))) ∧
      (change s).val.map φ * (V.P t).val =
        (1 + (Smoothing.logRows B p).map φ) *
          ((change s).val.map φ * (V.P ((ray s).lift i)).val)

/-- The geometric marking at all the cuts. The waist classes fit into
arbitrarily small neighborhoods of the labelled nodes. The other rows
lift the specified paths, including the portion on the joining line.
Both clauses refer to cycles in the original Betti marking. -/
structure PencilCycles {p : G → ℤ} (a : PencilRays r L V p) where
  A : J.Mark → Matrix N M.c ℚ
  collapse : J.Mark → Matrix N M.c ℚ
  rows : ∀ s, (a.change s).val * collapse s = A s
  paths : ∀ s, Paths (B := B) M r.eo r.ea s ((r.face u.e).view s) p (A s)
  pinch : ∀ s,
    C((model L.coeffsAt).sft.pt (L.P.star.U.H.seat (L.P.star.U.H.loc ((a.ray s).lift 1))),
      r.I.Z.pt (J.seat (J.loc s)))
  matrix : ∀ s, Expresses (collapse s) (pullCell (pinch s) 1 ℚ ∘ m₀.b s)
    (m.b ((a.ray s).lift 1))
  sweeps : ∀ s, ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
    Nonempty (Transport.RadialSweep L.central L.generic (cut (a.ray s) t ht) t
      (a.ray s) (pinch s))
  waist : ∀ s i (O : Set (I × (PSpace (Fin 3)).pt ℂ)), IsOpen O →
    (∀ j x, PSpace.Rep x ![((r.face u.e).node s i) 1, 1, ((r.face u.e).node s i) 0] →
      (j, x) ∈ O) →
    ∀ᶠ t in 𝓝[>] (0 : I), InTube r L m ((a.ray s).lift t) ((a.change s).val (.inl i)) O
  returns : ∀ s i (O : Set (I × (PSpace (Fin 3)).pt ℂ)), IsOpen O →
    (∀ j, (j, (r.face u.e).view s ((paths s).γ i j)) ∈ O) →
    ∀ᶠ t in 𝓝[>] (0 : I), InTube r L m ((a.ray s).lift t) ((a.change s).val (.inr i)) O

/-- Removing the logarithmic term is done in the very coordinates in
which the positive turn was computed, before testing invertibility. -/
def PencilRays.Limit {p : G → ℤ} (a : PencilRays r L V p) (U : J.Pt → Matrix N N ℂ) : Prop :=
  ∀ s, Tendsto (fun i =>
    (1 - (a.ray s).ray.z i • (Smoothing.logRows B p).map φ) *
      ((a.change s).val.map φ * (V.P ((a.ray s).lift i)).val))
    (𝓝[>] (0 : I)) (𝓝 (U (J.loc s)))

include hq hb agree per in
/-- C2.5 and C2.16 of #2721 for trperiod, Lemma `lem:gen`.
Reserved: worker-4. Choose the same small
positive parameter and marked lift over each complex base point. Use ordered
node charts and the exterior trivialization to lift the component loops and
the graph returns through the collars. Take P as the tree edge, with sign
zero for self-nodes and one for the other attachments. Apply the marked turn
and pinch comparisons to these cycles. Shrinking the collars gives the tube
conditions and the radial sweeps on cuts. This needs further decomposition. -/
theorem adapted_cycles :
    ∃ (p : G → ℤ) (a : PencilRays r L V p), Nonempty (PencilCycles r L M m u m₀ V a) := by
  sorry

local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)

/-- The base, all free coefficients and the time, in that order. -/
def parameter (x : L.P.Y.Pt) : par :=
  (L.P.x.pt x ∘ y, fun j => x (L.P.p (X (some j))), x (L.P.p (X none)))

local notation "zeroTime" => fun (s : J.Mark) (t : ℂ) =>
  ((J.loc s ∘ y), (0 : Terms d → ℂ), t)

include hq hb in
/-- C2.12–15, trperiod Lemma `lem:gen`. Subdivide the adapted geometric
loops on two small analytic charts above the same central curve. Match
the exterior chains and the branch coordinates at time zero. Choose one
logarithm of each first variation for both charts. On the reference
chart use the continuation of the actual positive ray, with the full
turn starting at the given lift. Reserved for worker-4.
This needs further decomposition. -/
theorem pencil_sheets {p : G → ℤ} (a : PencilRays r L V p)
    (s : J.Mark) (x : L.P.Y.Pt)
    (hx : x (L.P.p (X none)) = 0) (base : L.P.x.pt x = J.loc s) :
    letI := Fintype.ofFinite ι
    Nonempty (L.P.PairedSubdivisions (L.measured W.hd m lat u) x
      (a.ray s).ray.z (a.ray s).lift
      (fun i t => ∃ γ : Path ((a.ray s).lift i) t, ∀ j,
        L.P.coords (L.P.star.U.H.loc (γ j)) =
          eval₂Hom (J.eval s) (axis₀ (Puiseux.q ((a.ray s).ray.z i + (j : ℂ)))))
      (fun t : par => t.2.2) (parameter r L) (zeroTime s 0)
      (fun i => zeroTime s ((a.ray s).ray.point i (L.P.p (X none))))) := by
  sorry

include hq hb per in
set_option maxHeartbeats 400000 in
/-- C2.12–15 of #2721 for trperiod, Lemma `lem:gen`.
Develop the measured periods on local marked plots
of the nodal pencil. The logarithm coefficient is the difference under one
positive turn. Untwist using its square-zero logarithm and take the finite
part. The exterior, branch coordinates and first variation on the face do
not depend on the free coefficients. Match to the section along the positive
ray, using the same rational matrix over the whole germ and all logarithms.
This needs further decomposition. -/
theorem full_face_periods {p : G → ℤ} (a : PencilRays r L V p) :
    ∃ U : J.Pt → Matrix N N ℂ, L.P.Boundary V (Smoothing.logRows B p) U ∧ a.Limit r L V U := by
  let := Fintype.ofFinite ι
  refine PlaneChart.PairedTurns.boundary (P := L.P) (V := V)
    (Smoothing.logRows_spec (J := B) p).1
    (fun s => (a.ray s).ray.z)
    (fun s i => (a.change s).val.map φ * (V.P ((a.ray s).lift i)).val) ?_ ?_ ?_
  · intro s t h
    obtain ⟨hc, hl, hz⟩ := a.same s t h
    exact ⟨hz, funext fun i => by rw [hc, hl]⟩
  · intro s i
    exact (GeneralLinearGroup.map (algebraMap ℚ ℂ) (a.change s)).isUnit.mul
      (V.P ((a.ray s).lift i)).isUnit
  · intro s x hx he
    obtain ⟨d⟩ := pencil_sheets r L hq hb m lat u V a s x hx he
    have hc : Continuous (parameter r L) :=
      (continuous_pi fun i =>
        (Sol.continuous_apply (y i)).comp L.P.x.pt.continuous).prodMk
        ((continuous_pi fun j => Sol.continuous_apply (L.P.p (X (some j)))).prodMk
          (Sol.continuous_apply (L.P.p (X none))))
    let c₀ := fun i => zeroTime s ((a.ray s).ray.point i (L.P.p (X none)))
    have lim : Tendsto c₀ (𝓝[>] (0 : I)) (𝓝 (zeroTime s 0)) :=
      tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (ray_zero (a.ray s)))
    have log : ∀ᶠ i in 𝓝[>] (0 : I), Puiseux.q ((a.ray s).ray.z i) = (c₀ i).2.2 := by
      filter_upwards [self_mem_nhdsWithin] with i hi
      exact (a.ray s).runs.exp i (ray_ne (a.ray s) hi)
    obtain ⟨b⟩ := d.blocks V per (a.change s) (Smoothing.logRows B p)
      ((a.turn s).mono fun _ ⟨t, γ, path, act⟩ => ⟨t, ⟨γ, path⟩, act⟩) hc lim log
    exact b.pair hc (fun _ => rfl) lim log

include hq hb per in
/-- C2.13 of #2721 for trperiod, Lemma `lem:gen`.
On a neck a waist is homologous to an integral multiple
of a small circle. Its winding is nonzero since the corresponding row of
the basis change is nonzero. Read the constant Laurent coefficient on that
circle and specialize at the node. The Jacobian factor and the orientation
give one nonzero scalar independent of the column. -/
theorem waist_values {p : G → ℤ} (a : PencilRays r L V p)
    (c : PencilCycles r L M m u m₀ V a) (U : J.Pt → Matrix N N ℂ)
    (lim : a.Limit r L V U) (s : J.Mark) (i : G) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ v : N → ℂ,
      (U (J.loc s) *ᵥ v) (.inl i) = z * eval ((r.face u.e).node s i)
        (∑ k : N, MvPolynomial.C (v k) * (r.face u.e).col s k) := by
  sorry

include hq hb per in
/-- C2.14–16 of #2721 for trperiod, Lemma `lem:gen`.
Lift the normalization return in a thin tube. Use controlled lifts of the
same specialization class. In the fixed radial trivialization the difference
is a fixed linear combination of waist cycles by paths.exactRows and
logRows_spec. Apply waist_values to kill their limits. The form P dx + Q dy
is regular on both branches. In the collar the remaining numerator vanishes
on the central fibre, so the logarithmic contribution tends to zero. The
joining line contributes zero by the hypothesis on P. Use the actual path
in the collapse rows with the indicated orientation.
This needs further decomposition. -/
theorem return_values {p : G → ℤ} (a : PencilRays r L V p)
    (c : PencilCycles r L M m u m₀ V a) (U : J.Pt → Matrix N N ℂ)
    (lim : a.Limit r L V U) (s : J.Mark)
    (v : N → ℂ) (P Q D : FormPoly)
    (eq : (∑ k : N, MvPolynomial.C (v k) * (r.face u.e).col s k) =
      P * pderiv 1 ((r.face u.e).f s) - Q * pderiv 0 ((r.face u.e).f s) +
        D * (r.face u.e).f s)
    (line : ∀ z : ℂ, eval ![z, 0] P = 0) (t : B ⊕ G) :
    (U (J.loc s) *ᵥ v) (.inr t) = ((c.paths s).ret t).integral P Q := by
  sorry

set_option maxHeartbeats 400000 in
include hq hb agree per in
/-- C2.5, C2.12–16 of #2721 for trperiod, Lemma `lem:gen`.
The same rays and path classes give the
monodromy, the two raw readings and the arithmetic pinches. No invertibility
of the finite part is used. -/
theorem adapted_pencil_readings :
    ∃ (p : G → ℤ) (U : J.Pt → Matrix N N ℂ) (A : J.Mark → Matrix N M.c ℚ)
      (v : PlaneChart.SectionValues L.D V (Smoothing.logRows B p) U A),
      L.P.Boundary V (Smoothing.logRows B p) U ∧
      Nonempty (Pinched r L M m m₀ V v) ∧
      ∃ paths : ∀ s, Paths (B := B) M r.eo r.ea s ((r.face u.e).view s) p (A s),
        ∀ s, (paths s).Reads (U (J.loc s)) ((r.face u.e).f s)
          ((r.face u.e).col s) ((r.face u.e).node s) :=
  (adapted_cycles r L hq hb M m lat u m₀ agree V per).elim fun signs cycles =>
    cycles.elim fun rays packet =>
      packet.elim fun pins =>
        (full_face_periods r L hq hb m lat u V per (p := signs) rays).elim fun limit hlimit =>
          let values : PlaneChart.SectionValues L.D V (Smoothing.logRows B signs) limit pins.A :=
            ⟨rays.ray, pins.collapse, rays.change, pins.rows, hlimit.2⟩
          ⟨signs, limit, pins.A, values, hlimit.1, ⟨⟨pins.pinch, pins.matrix, pins.sweeps⟩⟩,
            pins.paths, fun s =>
              ⟨waist_values r L hq hb M m lat u m₀ V per (p := signs) rays pins limit hlimit.2 s,
               return_values r L hq hb M m lat u m₀ V per (p := signs) rays pins limit hlimit.2 s⟩⟩

end Rows

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
