import SectionConjecture.LogBound.PlaneAnchor.RayGeometry
import SectionConjecture.LogBound.PlaneAnchor.PinchReading
import SectionConjecture.LogBound.PlaneAnchor.MarkedBasisTurn
import SectionConjecture.LogBound.PlaneAnchor.NestedTurn
import SectionConjecture.LogBound.PlaneAnchor.CarriedTube
import SectionConjecture.LogBound.PlaneAnchor.CentralReduction
import SectionConjecture.LogBound.PlaneAnchor.FaceResidue
import SectionConjecture.LogBound.PlaneAnchor.NodalWeights
import SectionConjecture.LogBound.PlaneAnchor.PencilTrials
import SectionConjecture.LogBound.PlaneAnchor.LogPencil
import SectionConjecture.LogBound.PlaneAnchor.MatchedSheets
import SectionConjecture.LogBound.PlaneAnchor.MatchingRows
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

section Cuts

open Smoothing Smoothing.Necks

variable {x : J.Pt}

/-- The component rows of the same pinched loops detect restriction to
the normalization in every marking above this point. -/
def RayLoops.Detects (D : RayCut r L x) (F : RayLoops r L B D) : Prop :=
  ∀ (s : J.Mark) (e : x = J.loc s),
    ∃ u : (single r.I.C).HB (J.seat (J.loc s)) ℚ 1 →ₗ[ℚ] B → ℚ,
    Function.Injective u ∧ ∀ (α : (Cell.cone r.I.cone).HB (J.seat (J.loc s)) ℚ 1)
      (β : (single r.I.Z).HB (J.seat (J.loc s)) ℚ 1), r.I.SameClass s α β →
      ∀ i, loopValue (movePath r e ((F.γ (.inr (.inl i))).map D.f.continuous))
        (singleB (J.seat (J.loc s)) ℚ 1 r.I.Z β) =
          u (pullB (J.seat (J.loc s)) ℚ 1 (inCone r.I.cone) α) i

/-- The auxiliary marking descends the component and graph rows. Use the
given central marking to read them and retain the original component
functionals. -/
theorem RayLoops.paths (s : J.Mark) (D : RayCut r L (J.loc s)) (F : RayLoops r L B D)
    (det : F.Detects r L D)
    (same : ∀ k, r.I.SameClass s (M.m.b s k) (m₀.b s k)) :
    ∃ paths : Paths (B := B) M r.eo r.ea s ((r.face u.e).view s) (pencilSigns S)
      (pinchMatrix D.f (m₀.b s) (F.w.b (D.ray.lift 1))),
      ∀ i j, paths.γ i j = D.f (F.γ (.inr i) j) := by
  let q (i : B ⊕ G) := (F.γ (.inr i)).map D.f.continuous
  have dual (i k : B ⊕ G) : loopValue (q i) (F.descent.c k) = if k = i then 1 else 0 := by
    unfold q
    rw [← loopValue_pull, F.descent.rational]
    simpa using F.dual (.inr i) (.inr k)
  obtain ⟨inj, im, zero, read⟩ := pinchMatrix_read D.f (m₀.b s) (F.w.b (D.ray.lift 1))
    F.descent (pencilSigns S) q dual
  obtain ⟨U, detects, restriction⟩ := det s rfl
  choose ret trace using fun i => F.returns i s rfl
  refine ⟨⟨ret, fun i => D.f (F.base (.inr i)), q, trace, m₀.b s, same,
    inj, im, zero, read, U, detects, ?_⟩, fun _ _ => rfl⟩
  exact fun i k => (read (.inl i) k).trans (restriction _ _ (same k) i)

/-- A transported unbased loop reads a row of the same change of basis
at every cut. Apply this first to a waist, then to a full return. -/
theorem RayLoops.tube (D : RayCut r L x) (F : RayLoops r L B D) (motion : RayMotion r L D)
    (i : N) (row : N → ℚ)
    (read : ∀ k, loopValue (F.γ i) (singleB _ ℚ 1 _ (m.b (D.ray.lift 1) k)) = row k)
    (O : Set (I × (PSpace (Fin 3)).pt ℂ)) (ho : IsOpen O)
    (hg : ∀ j, (j, (model W.a).incl ((W.m.hom.an _) (r.z.pt (D.f (F.γ i j))))) ∈ O) :
    ∀ᶠ t in 𝓝[>] (0 : I), InTube r L m (D.ray.lift t) row O := by
  have atZero : ∀ j, (j, motion.project (0, F.γ i j)) ∈ O := by
    intro j
    rw [motion.atZero]
    exact hg j
  filter_upwards [carried_tube (model L.coeffsAt).sft m D.ray.lift D.ray.cont
    (model L.coeffsAt).j.pt motion.move motion.covers motion.start motion.project motion.onStar
    (F.γ i) O ho atZero] with t ht
  obtain ⟨y, δ, hδ, keep⟩ := ht
  exact ⟨y, δ, hδ, fun k => (keep k).trans (read k)⟩

include hq hb m in
/-- The outermost geometric construction. Use one labelled pencil over
x and orient the two axes at each ordered branch before cutting the discs.
On the positive ray use the exterior product and logarithmic cylinders,
then identify the two normalized pieces and choose the tree at P.
The bijection e fixes the component rank. For detection apply
component_projection to the component loops in the same marked
normalization after substituting the equality of base points.
C2.5 and C2.16 of trperiod, Lemma `lem:gen`. Reserved for worker-4. -/
theorem ray_geometry (e : N ≃ FrameLabels d) (x : J.Pt) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧
      ∃ F : RayLoops r L B D, F.Detects r L D := by
  sorry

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
  classical
  choose D motion loops using ray_geometry r L hq hb m u.e
  choose F det using loops
  let Q (x) := Classical.choice (motion x)
  let P := L.measured W.hd m lat u
  choose T basis dual turn using fun x => marked_basis_turn P (F x).w
  let a : PencilRays r L V (pencilSigns S) :=
    { ray := fun s => (D (J.loc s)).ray
      change := fun s => T (J.loc s)
      same := fun _ _ h => ⟨congrArg T h, congrArg (fun x => (D x).ray.lift) h,
        congrArg (fun x => (D x).ray.ray.z) h⟩
      straight := fun s => ⟨_, (D (J.loc s)).pos, (D (J.loc s)).coord, (D (J.loc s)).log⟩
      turn := by
        intro s
        let x := J.loc s
        filter_upwards [self_mem_nhdsWithin] with i hi
        obtain ⟨t, γ, h, points, shift⟩ := L.D.nested_turn x (D x).ray (F x).w L.compat
          (1 + Smoothing.logRows B (pencilSigns S))
          (D x).logs (D x).star (D x).circles (D x).path (D x).winds
          (D x).closes (F x).shift i hi
        refine ⟨t, γ, points, ?_⟩
        rw [per, per]
        simpa only [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)] using
          turn x h (1 + Smoothing.logRows B (pencilSigns S)) shift }
  let A (s : J.Mark) := pinchMatrix (D (J.loc s)).f (m₀.b s)
    ((F (J.loc s)).w.b ((D (J.loc s)).ray.lift 1))
  let C (s : J.Mark) := pinchMatrix (D (J.loc s)).f (m₀.b s) (m.b ((D (J.loc s)).ray.lift 1))
  choose paths trace using fun s =>
    RayLoops.paths r L M m u m₀ s (D (J.loc s)) (F (J.loc s)) (det (J.loc s)) (agree s)
  have read (x : J.Pt) (i k : N) :
      loopValue ((F x).γ i) (singleB _ ℚ 1 _ (m.b ((D x).ray.lift 1) k)) =
        (T x).val i k := by
    let f := (loopValue (A := ℚ) ((F x).γ i)).toRatLinearMap.comp
      (singleB _ ℚ 1 (model L.coeffsAt).sft).toLinearMap
    exact dual x ((D x).ray.lift 1) f i ((F x).dual i) k
  refine ⟨pencilSigns S, a, ⟨⟨A, C, ?_, paths, fun s => (D (J.loc s)).f,
    fun s => pinchMatrix_expresses _ _ _, fun s => (D (J.loc s)).sweeps, ?_, ?_⟩⟩⟩
  · intro s
    let x := J.loc s
    exact ((pinchMatrix_expresses (D x).f (m₀.b s) (m.b ((D x).ray.lift 1))).trans
      (basis x ((D x).ray.lift 1))).unique (pinchMatrix_expresses _ _ _)
        ((F x).w.b ((D x).ray.lift 1)).linearIndependent
  · intro s i O ho focus
    let x := J.loc s
    exact RayLoops.tube r L m (D x) (F x) (Q x) (.inl i) _ (read x _) O ho
      (fun j => focus j _ ((F x).waist i j))
  · intro s i O ho follow
    let x := J.loc s
    apply RayLoops.tube r L m (D x) (F x) (Q x) (.inr i) _ (read x _) O ho
    intro j
    specialize follow j
    rw [trace] at follow
    exact follow

end Cuts

local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)

/-- The base, all free coefficients and the time, in that order. -/
def parameter (x : L.P.Y.Pt) : par :=
  (L.P.x.pt x ∘ y, fun j => x (L.P.p (X (some j))), x (L.P.p (X none)))

local notation "zeroTime" => fun (s : J.Mark) (t : ℂ) =>
  ((J.loc s ∘ y), (0 : Terms d → ℂ), t)

include hq hb in
/-- C2.12–15, trperiod Lemma `lem:gen`. Keep the same central paths,
the same branch coordinates and one logarithm of each first variation
for the two charts. The two logarithmic lifts come with independent
marks. Read the labelled cycles in each lattice, with the common
monodromy matrix in this labelled order. Reserved for worker-4.
This needs further decomposition. -/
theorem compatible_cycles [Fintype ι] (s : J.Mark) (x : L.P.Y.Pt)
    (hx : x (L.P.p (X none)) = 0) (base : L.P.x.pt x = J.loc s)
    (e : (ι → ℂ) → J.Pt) (he : HolAt e (J.loc s ∘ y))
    (left : ∀ᶠ t : J.Pt in 𝓝 (J.loc s), e (t ∘ y) = t)
    (right : ∀ᶠ t in 𝓝 (J.loc s ∘ y), e t ∘ y = t)
    (mark ref : par → ℂ → L.P.star.U.H.Mark)
    (hm : L.P.LogSheet e (J.loc s ∘ y) (fun i => x (L.P.p (X (some i)))) mark)
    (hr : L.P.LogSheet e (J.loc s ∘ y) 0 ref) :
    let Z := L.measured W.hd m lat u
    let join : G → Prop := fun i => pencilSigns S i = 1
    letI : DecidablePred join := fun i => inferInstanceAs (Decidable (pencilSigns S i = 1))
    let D := Smoothing.logRows B (pencilSigns S)
    ∃ (A : CycleBlocks B join (parameter r L x) (fun t : par => t.2.2) (zeroTime s 0))
      (A₀ : CycleBlocks B join (zeroTime s 0) (fun t : par => t.2.2) (zeroTime s 0))
      (c c₀ : Z.LoopCoordinates), A.SamePieces A₀ ∧
        L.P.OnSheets Z c D A.row mark ∧ L.P.OnSheets Z c₀ D A₀.row ref := by
  sorry

include hq hb in
set_option maxHeartbeats 400000 in
/-- C2.12–15, trperiod Lemma `lem:gen`. Subdivide the adapted geometric
loops on two small analytic charts above the same central curve. Match
the exterior chains and the branch coordinates at time zero. Choose one
logarithm of each first variation for both charts. On the reference
chart use the continuation of the actual positive ray, with the full
turn starting at the given lift. -/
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
  let := Fintype.ofFinite ι
  obtain ⟨e, he, left, right⟩ := (L.charted.iso (J.loc s)).exists_inverse
  have heq : e (J.loc s ∘ y) = J.loc s := left.self_of_nhds
  obtain ⟨mark, hm⟩ := (L.P.through_window L.face (J.loc s ∘ y)
    (fun i => x (L.P.p (X (some i)))) e he).1
  have log : ∀ i : I, 0 < i → Puiseux.q ((a.ray s).ray.z i) =
      (a.ray s).ray.point i (L.P.p (X none)) :=
    fun i hi => (a.ray s).runs.exp i (ray_ne (a.ray s) hi)
  have lim : Tendsto (fun i => Puiseux.q ((a.ray s).ray.z i)) (𝓝[>] 0) (𝓝 0) := by
    refine (ray_zero (a.ray s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with i hi
    exact (log i hi).symm
  have ray : ∀ i : I, 0 < i → L.P.coords (L.P.star.U.H.loc ((a.ray s).lift i)) =
      eval₂Hom (e (J.loc s ∘ y)).toRingHom (axis₀ (Puiseux.q ((a.ray s).ray.z i))) := by
    obtain ⟨w, _, straight, _⟩ := a.straight s
    intro i hi
    have time : (a.ray s).ray.point i (L.P.p (X none)) = (i : ℂ) * w :=
      (RingHom.congr_fun (straight i) (X none)).trans (eval₂Hom_X' _ _ _)
    rw [heq, log i hi, time]
    refine Eq.trans ?_ (straight i)
    rw [(a.ray s).loc i hi]
    exact RingHom.ext fun _ => rfl
  obtain ⟨ref, hr, align⟩ := (L.P.through_window L.face (J.loc s ∘ y) 0 e he).on_section
    (a.ray s).ray.z (a.ray s).lift ((a.ray s).runs.arg.mono fun i hi => ray_ne (a.ray s) hi)
    (a.ray s).cont lim ray
  obtain ⟨A, A₀, c, c₀, same, h, h₀⟩ :=
    compatible_cycles r L hq hb m lat u s x hx base e he left right mark ref hm hr
  have hc : Continuous (parameter r L) :=
    (continuous_pi fun i =>
      (Sol.continuous_apply (y i)).comp L.P.x.pt.continuous).prodMk
      ((continuous_pi fun j => Sol.continuous_apply (L.P.p (X (some j)))).prodMk
        (Sol.continuous_apply (L.P.p (X none))))
  let : DecidablePred (fun i => pencilSigns S i = 1) := fun i => inferInstance
  refine PlaneChart.PairedSubdivisions.of_sheets (Smoothing.logRows B (pencilSigns S))
    (Smoothing.logRows_spec (J := B) (pencilSigns S)).1 A.row A₀.row same.rows c c₀
    mark ref h h₀ hc.continuousAt ?_ ?_ ?_
  · exact hm.projects x (by rw [base]) (fun _ => rfl) hx (by rw [base]; exact left)
  · exact tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (ray_zero (a.ray s)))
  · filter_upwards [align, self_mem_nhdsWithin] with i hi pos
    refine ⟨log i pos, ?_, ?_⟩
    · rw [log i pos] at hi
      exact hi.1
    · rintro t ⟨γ, path⟩
      have hturn := hi.2 t γ (by rw [heq]; exact path)
      rw [log i pos] at hturn
      exact hturn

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
