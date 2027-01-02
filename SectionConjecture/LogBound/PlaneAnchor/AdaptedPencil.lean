import SectionConjecture.LogBound.PlaneAnchor.PencilWindows
import SectionConjecture.LogBound.PlaneAnchor.PinchedMarking
import SectionConjecture.LogBound.PlaneAnchor.ComponentRestrictionLoops
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import SectionConjecture.LogBound.PlaneAnchor.RayGeometry
import SectionConjecture.LogBound.PlaneAnchor.PinchReading
import SectionConjecture.LogBound.PlaneAnchor.MarkedBasisTurn
import SectionConjecture.LogBound.PlaneAnchor.NestedTurn
import SectionConjecture.LogBound.PlaneAnchor.CarriedTube
import SectionConjecture.LogBound.PlaneAnchor.CentralReduction
import SectionConjecture.LogBound.PlaneAnchor.FaceResidue
import SectionConjecture.LogBound.PlaneAnchor.ReturnTurn
import SectionConjecture.LogBound.PlaneAnchor.MarkedTracks
import SectionConjecture.LogBound.PlaneAnchor.LoopTrack
import SectionConjecture.LogBound.PlaneAnchor.TracePencil
import SectionConjecture.LogBound.PlaneAnchor.CentralTrack
import SectionConjecture.LogBound.PlaneAnchor.LineReturn
import SectionConjecture.LogBound.PlaneAnchor.CentralSpan
import SectionConjecture.LogBound.PlaneAnchor.SweptRow
import SectionConjecture.LogBound.PlaneAnchor.ChainReading
import SectionConjecture.LogBound.PlaneAnchor.TubeTest
import SectionConjecture.LogBound.PlaneAnchor.CentralRegular
import SectionConjecture.LogBound.PlaneAnchor.FibreTube
import SectionConjecture.LogBound.PlaneAnchor.NodalWeights
import SectionConjecture.LogBound.PlaneAnchor.PencilTrials
import SectionConjecture.LogBound.PlaneAnchor.LogPencil
import SectionConjecture.LogBound.PlaneAnchor.MatchedSheets
import SectionConjecture.LogBound.PlaneAnchor.MatchingRows
import SectionConjecture.LogBound.CurveAnchor.Ray
import SectionConjecture.LogBound.PlaneAnchor.MeasuredRim
import SectionConjecture.LogBound.PlaneAnchor.RayNumerators
import SectionConjecture.LogBound.PlaneAnchor.RimEquation
import SectionConjecture.LogBound.PlaneAnchor.RimCover
import SectionConjecture.LogBound.PlaneAnchor.RimOrigin
import SectionConjecture.LogBound.PlaneAnchor.WaistLimits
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
Compare the given marking to one indexed by the component's own
rank via `component_rank`. Detection uses precisely the resulting
component loops via `RayLoops.detects_of_projection`.
C2.5 and C2.16 of trperiod, Lemma `lem:gen`. -/
theorem ray_geometry (e : N ≃ FrameLabels d) (x : J.Pt) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧
      ∃ F : RayLoops r L B D, F.Detects r L D := by
  letI := Cell.HBFinite.assembled
  letI := Fintype.ofFinite ι
  letI : TopologicalSpace (Option G) := ⊥
  letI : DiscreteTopology (Option G) := ⟨rfl⟩
  have rank := component_rank r L m x (by
    intro I fI dI h
    obtain ⟨D, _, F⟩ := pinch_at_rank r L hq hb x h
    exact ⟨D, F⟩)
  obtain ⟨D, motion, ⟨F⟩⟩ := pinch_at_rank r L hq hb x rank
  exact ⟨D, motion, F, F.detects_of_projection r L D⟩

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

/-- The labelled affine point is a singular point of the same equation
that occurs in the numerator identity. -/
private theorem zero_at_node (s : J.Mark) (i : G) :
    let z := (r.face u.e).node s i
    let f := (r.face u.e).f s
    eval z f = 0 ∧ eval z (pderiv 1 f) = 0 ∧ eval z (pderiv 0 f) = 0 := by
  intro z f
  let F := form ((J.eval s).comp r.p.ψ ∘ W.a)
  let v := (J.eval s).comp r.p.ψ ∘ W.ν (.inl i)
  have h := r.nodal (J.eval s)
  have hn : ordinaryAt F v := h.node (.inl i)
  have hv : ![z 1, 1, z 0] = v := by
    funext k
    fin_cases k
    · rfl
    · exact (h.affine (.inl i)).symm
    · rfl
  have ev : (eval z).comp dehom = eval ![z 1, 1, z 0] := by
    ext k
    · simp [dehom]
    · fin_cases k <;> simp [dehom]
  rw [hv] at ev
  have read (P : MvPolynomial (Fin 3) ℂ) : eval z (dehom P) = eval v P :=
    DFunLike.congr_fun ev P
  have hy : pderiv 1 f = dehom (pderiv 0 F) :=
    Adjoint.affine_partial F ![X 1, 1, X 0] 0 1 (by intro k; fin_cases k <;> simp [pderiv_X])
  have hx : pderiv 0 f = dehom (pderiv 2 F) :=
    Adjoint.affine_partial F ![X 1, 1, X 0] 2 0 (by intro k; fin_cases k <;> simp [pderiv_X])
  rw [hy, hx]
  exact ⟨(read F).trans hn.1, (read _).trans hn.2.1, (read _).trans hn.2.2.1⟩

private theorem return_of_collapse {p : G → ℤ} (a : PencilRays r L V p)
    (c : PencilCycles r L M m u m₀ V a) (s : J.Mark) (t : B ⊕ G) (row : N → ℚ)
    (hq : ∀ k, (∑ j, row j * c.A s j k) = c.A s (.inr t) k) :
    ∀ w : N → ℂ, (∀ i : G, w (.inl i) = 0) →
      (∑ j, φ (row j) * w j) = w (.inr t) := by
  have same : row ᵥ* c.A s = c.A s (.inr t) := funext hq
  have coord (j : B ⊕ G) : row (.inr j) = if t = j then 1 else 0 := by
    have mem : Pi.single (.inr j : N) (1 : ℚ) ∈ LinearMap.range (c.A s).mulVecLin := by
      rw [(c.paths s).exactRows, ← (Smoothing.logRows_spec (J := B) p).2.2]
      refine ⟨Pi.single j 1, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
      ext (i | i) <;> simp [Smoothing.collapseRows, Matrix.one_apply, Pi.single_apply]
    obtain ⟨v, hv⟩ := mem
    rw [Matrix.mulVecLin_apply] at hv
    have hit : row ⬝ᵥ (c.A s *ᵥ v) = (c.A s *ᵥ v) (.inr t) :=
      (Matrix.dotProduct_mulVec row (c.A s) v).trans (congrArg (fun u => u ⬝ᵥ v) same)
    rw [hv, dotProduct_single_one] at hit
    simpa [Pi.single_apply] using hit
  intro w hw
  rw [Fintype.sum_sum_type]
  simp only [hw, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single t]
  · simp [coord]
  · intro j _ hj
    simp [coord, Ne.symm hj]
  · simp

set_option maxHeartbeats 400000 in
include hq in
/-- Extend each central cohomology class just once. All marked loops in
sufficiently small tubes then read one common vector on each nearby fibre. -/
private theorem trace_test {p : G → ℤ} (a : PencilRays r L V p) (s : J.Mark)
    (w : cohom ℚ (r.I.Z.pt (J.seat (J.loc s))) 1) :
    ∃ h : I → N → ℚ, ∀ {x : r.I.Z.pt (J.seat (J.loc s))} (γ : Path x x) (row : N → ℚ),
      (∀ O : Set (I × (PSpace (Fin 3)).pt ℂ), IsOpen O →
        (∀ j, (j, (r.face u.e).view s (γ j)) ∈ O) →
        ∀ᶠ l in 𝓝[>] (0 : I), InTube r L m ((a.ray s).lift l) row O) →
      ∀ᶠ l in 𝓝[>] (0 : I), row ⬝ᵥ h l = loopValue γ w := by
  let X := fun t => (model L.coeffsAt).sft.pt
    (L.P.star.U.H.seat (L.P.star.U.H.loc ((a.ray s).lift t)))
  let proj (t : I) : C(X t, (PSpace (Fin 3)).pt ℂ) :=
    ⟨(model L.coeffsAt).incl, (model L.coeffsAt).j.continuous_pt.comp continuous_subtype_val⟩
  let basis (t : I) : Module.Basis N ℚ (cohom ℚ (X t) 1) :=
    (m.b ((a.ray s).lift t)).map (Cell.singleB _ ℚ 1 _)
  obtain ⟨hz, hy, he⟩ := r.central_regular u.e s
  obtain ⟨h, hh⟩ := Smoothing.tube_test (l := 𝓝[>] (0 : I))
    hy hz (r.planeView (J.loc s)) he.isEmbedding w proj basis
    (fun _ ho hv => fibre_tube r L hq u.e s (a.ray s) ho hv)
  refine ⟨h, ?_⟩
  intro x γ row hr
  exact hh γ row hr

set_option maxHeartbeats 400000 in
include hq in
private theorem trace_rows {p : G → ℤ} (a : PencilRays r L V p)
    (c : PencilCycles r L M m u m₀ V a) (s : J.Mark) (t : B ⊕ G)
    {z : r.I.Z.pt (J.seat (J.loc s))} (γ : Path z z) (row : N → ℚ)
    (same : ∀ w : cohom ℚ (r.I.Z.pt (J.seat (J.loc s))) 1,
      loopValue γ w = loopValue ((c.paths s).γ t) w)
    (carried : ∀ O : Set (I × (PSpace (Fin 3)).pt ℂ), IsOpen O →
      (∀ j, (j, (r.face u.e).view s (γ j)) ∈ O) →
      ∀ᶠ l in 𝓝[>] (0 : I), InTube r L m ((a.ray s).lift l) (row ᵥ* (a.change s).val) O) :
    ∀ k, (∑ j, row j * c.A s j k) = c.A s (.inr t) k := by
  intro k
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  let w := Cell.singleB (J.seat (J.loc s)) ℚ 1 r.I.Z ((c.paths s).m₀ k)
  obtain ⟨h, test⟩ := trace_test r L hq m u V a s w
  have allRows : ∀ᶠ l in 𝓝[>] (0 : I), ∀ j : N,
      ((a.change s).val *ᵥ h l) j = c.A s j k := by
    refine eventually_all.mpr ?_
    rintro (i | j)
    · obtain ⟨x, rep⟩ := node_image r u.e s i
      have e := test (Path.refl x) ((a.change s).val (.inl i)) (by
        intro O ho near
        apply c.waist s i O ho
        intro j y hy
        rw [← rep.unique hy]
        exact near j)
      filter_upwards [e] with l hl
      rw [(c.paths s).waist]
      exact hl.trans (loopValue_refl _ _)
    · filter_upwards [test ((c.paths s).γ j) _ (c.returns s j)] with l hl
      exact hl.trans ((c.paths s).read j k).symm
  obtain ⟨l, hl, eq⟩ := (allRows.and (test γ _ carried)).exists
  change row ⬝ᵥ (c.A s).col k = _
  have col : (a.change s).val *ᵥ h l = (c.A s).col k := funext hl
  rw [← col, Matrix.dotProduct_mulVec]
  exact eq.trans ((same w).trans ((c.paths s).read t k).symm)

/-- Read the same ordered pieces on the original lift and at the far end
of its marked turn. The initial and terminal points of the turn lie over
the same smooth fibre. -/
def PencilRays.ReadsReturn {p : G → ℤ} (a : PencilRays r L V p) (s : J.Mark)
    (row : N → ℚ) (D : PeriodBlock N (0 : ℂ) id (0 : ℂ)) : Prop :=
  ∀ᶠ i in 𝓝[>] (0 : I), ∀ t, ∀ γ : Path ((a.ray s).lift i) t,
    (∀ j, L.P.coords (L.P.star.U.H.loc (γ j)) =
      eval₂Hom (J.eval s) (axis₀ (Puiseux.q ((a.ray s).ray.z i + (j : ℂ))))) →
    let w := (a.ray s).ray.point i (L.P.p (X none))
    let z := (a.ray s).ray.z i
    (φ ∘ row) ᵥ* ((a.change s).val.map φ * (V.P ((a.ray s).lift i)).val) =
      D.integrated w z ∧
    (φ ∘ row) ᵥ* ((a.change s).val.map φ * (V.P t).val) = D.integrated w (z + 1)

set_option maxHeartbeats 400000 in
private theorem return_finite_part {p : G → ℤ} (a : PencilRays r L V p)
    (U : J.Pt → Matrix N N ℂ) (lim : a.Limit r L V U) (s : J.Mark)
    (row : N → ℚ) (D : PeriodBlock N (0 : ℂ) id (0 : ℂ))
    (h : a.ReadsReturn r L V s row D) :
    (φ ∘ row) ᵥ* U (J.loc s) = fun k => D.total k 0 := by
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  let w := fun i => (a.ray s).ray.point i (L.P.p (X none))
  have log : ∀ᶠ i in 𝓝[>] (0 : I), Puiseux.q ((a.ray s).ray.z i) = id (w i) := by
    filter_upwards [self_mem_nhdsWithin] with i hi
    exact (a.ray s).runs.exp i (ray_ne (a.ray s) hi)
  have cont : Continuous (fun T : Matrix N N ℂ => (φ ∘ row) ᵥ* T) :=
    continuous_const.matrix_vecMul continuous_id
  refine tendsto_nhds_unique (cont.continuousAt.tendsto.comp (lim s))
    (D.finite_row (c := w) (z := (a.ray s).ray.z) (ray_zero (a.ray s)) log
      (φ ∘ row) ((Smoothing.logRows B p).map φ)
      (fun i => (a.change s).val.map φ * (V.P ((a.ray s).lift i)).val) ?_)
  filter_upwards [a.turn s, h] with i hi read
  obtain ⟨t, γ, ht, action⟩ := hi
  rw [← action]
  exact read t γ ht

/-- On the two sheets assemble actual closed chains in the affine
fibre. Their projections in the complete fibres read the same rational
numbers in the marking continued around the given turn. -/
def returnSheets (s : J.Mark)
    (b₀ : MarkedRay L.P.star.U.H (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s) (J.eval s))
    (D : PeriodBlock N (0 : ℂ) id (0 : ℂ)) (i : I) (row : N → ℚ) : Prop :=
  let Y := L.measured W.hd m lat u
  let w := b₀.ray.point i (L.P.p (X none))
  let z := b₀.ray.z i
  Y.RealizesLoop (b₀.lift i) D w z row ∧
    ∀ t, ∀ γ : Path (b₀.lift i) t,
      (∀ j, L.P.coords (L.P.star.U.H.loc (γ j)) =
        eval₂Hom (J.eval s) (axis₀ (Puiseux.q (z + (j : ℂ))))) →
      Y.RealizesLoop t D w (z + 1) row

set_option maxHeartbeats 400000 in
omit [BettiMarkingLaws] [TracePurity] [Purity] [BettiExcision] [ArtinKit]
  [ConnectingMapLaws] [TopSite.LocalSlice] in
include per in
private theorem read_sheets {p : G → ℤ} (a : PencilRays r L V p) (s : J.Mark)
    (D : PeriodBlock N (0 : ℂ) id (0 : ℂ)) (row : N → ℚ)
    (h : ∀ᶠ i in 𝓝[>] (0 : I),
      returnSheets r L m lat u s (a.ray s) D i (row ᵥ* (a.change s).val)) :
    a.ReadsReturn r L V s row D := by
  let Y := L.measured W.hd m lat u
  have test := Y.read_loop (L.presentation W.hd m lat u) D
  have map_row : φ ∘ (row ᵥ* (a.change s).val) = (φ ∘ row) ᵥ* (a.change s).val.map φ :=
    funext (RingHom.map_vecMul φ _ _)
  filter_upwards [self_mem_nhdsWithin, h, (ray_zero (a.ray s)).eventually test] with i hi hs read
  intro t γ ht
  have exp := (a.ray s).runs.exp i (ray_ne (a.ray s) hi)
  have exp' := (Puiseux.q_add_one ((a.ray s).ray.z i)).trans exp
  dsimp only
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← map_row, per, per]
  exact ⟨read _ exp _ _ hs.1, read _ exp' _ _ (hs.2 t γ ht)⟩

set_option maxHeartbeats 400000 in
include hq hb in
/-- C2.14–16 of #2721 for trperiod, Lemma `lem:gen`. Subdivide a finite
return on the normalization and its possible closing segment in the line.
In exterior discs use chords with moving ends. In a nodal box lift through
a radial cylinder and compare the two branch primitives of the weighted
form, whose residue is zero. The central representative may be straightened
inside these charts. Realize the ordered pieces on both sheets. Their finite
parts at zero give the original integral because the line contributes zero. -/
theorem swept_subdivision (s : J.Mark)
    (b₀ : MarkedRay L.P.star.U.H (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s) (J.eval s))
    (straight : ∃ w : ℝ, 0 < w ∧
      (∀ i : I, (b₀.ray.point i).comp L.P.p.toRingHom =
        eval₂Hom (J.eval s) (axis₀ ((i : ℂ) * w))) ∧
      ∀ i : I, 0 < i → b₀.ray.z i =
        (Real.log ((i : ℝ) * w) : ℂ) / (2 * Real.pi * Complex.I))
    (R : r.I.Return s ((r.face u.e).view s))
    {z : r.I.Z.pt (J.seat (J.loc s))} (δ : Path z z) (closed : R.FiniteTrace δ)
    (v : N → ℂ) (P Q D : FormPoly)
    (eq : (∑ k : N, MvPolynomial.C (v k) * (r.face u.e).col s k) =
      P * pderiv 1 ((r.face u.e).f s) - Q * pderiv 0 ((r.face u.e).f s) +
        D * (r.face u.e).f s)
    (line : ∀ z : ℂ, eval ![z, 0] P = 0) :
    ∃ (y : r.I.Z.pt (J.seat (J.loc s))) (γ : Path y y)
      (E : PeriodBlock N (0 : ℂ) id (0 : ℂ)),
      (∀ w : cohom ℚ (r.I.Z.pt (J.seat (J.loc s))) 1, loopValue γ w = loopValue δ w) ∧
      Smoothing.SweepsTo (model L.coeffsAt).sft m b₀.lift (model L.coeffsAt).j.pt
        (fun j => (r.face u.e).view s (γ j)) (returnSheets r L m lat u s b₀ E) ∧
      (fun k => E.total k 0) ⬝ᵥ v = R.integral P Q := by
  classical
  let F := analyticPencil (fun _ : ℂ => J.eval s) (r.p.ψ ∘ W.a) b
  let time := fun i : I => b₀.ray.point i (L.P.p (X none))
  let allowed := fun i (t : L.P.star.U.H.Mark) (γ : Path (b₀.lift i) t) =>
    ∀ j, L.P.coords (L.P.star.U.H.loc (γ j)) =
      eval₂Hom (J.eval s) (axis₀ (Puiseux.q (b₀.ray.z i + (j : ℂ))))
  obtain ⟨ω, pos, along, phase⟩ := straight
  have ht (i : I) : time i = (i : ℂ) * ω :=
    (RingHom.congr_fun (along i) (X none)).trans (eval₂Hom_X' _ _ _)
  obtain ⟨params, zero⟩ := Node.CrossingChain.Parameters.of_positive_ray
    (time := time) (logTime := b₀.ray.z) pos ht phase
  obtain ⟨A, reg, face, star⟩ := L.ray_numerators W.hd m u (J.eval s)
  have hf (z : ℂ × ℂ) :
      F.central (0,z) = eval ![z.1, z.2] ((r.face u.e).f s) :=
    (eval_affine (form ((J.eval s).comp r.p.ψ ∘ W.a)) ![z.1,z.2]).symm
  have hc (j : N) (z : ℂ × ℂ) : A j ((0,0,0), z) =
      eval ![z.1, z.2] ((r.face u.e).col s j) := face j z
  obtain ⟨T⟩ := trace_charts (J.eval s) (r.p.ψ ∘ W.a) b (fun i => r.p.ψ ∘ W.ν i)
    (B := A) (col := (r.face u.e).col s) (f := (r.face u.e).f s) r.nodal hb reg hc v hf eq
  have smooth := return_coordinates r u.e s R
  obtain ⟨E, blocks, integral⟩ := closed.measured T smooth (trace_equation r u.e s b) line
  obtain ⟨size, x, f, represented, track⟩ := blocks.loop smooth
  let U := {t : ℂ | ∀ w : L.P.star.U.H.Mark,
    L.P.coords (L.P.star.U.H.loc w) = eval₂Hom (J.eval s) (axis₀ t) →
      L.FibreTest W.hd m u F 0 A t w}
  have near : U ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [star] with t h
    intro w hw
    exact ⟨rim_equation L.P (r.p.ψ ∘ W.a) b (J.eval s) w hw, h w hw,
      fun z => rim_differentiable (J.eval s) (r.p.ψ ∘ W.a) b _ z.val⟩
  have initial (i : I) (hi : 0 < i) (inU : time i ∈ U) :
      L.FibreTest W.hd m u F 0 A (time i) (b₀.lift i) := by
    apply inU
    rw [ht]
    have h := along i
    rw [b₀.loc i hi] at h
    exact h
  have alongTurn (i : I) (hi : 0 < i) (t : L.P.star.U.H.Mark) (γ : Path (b₀.lift i) t) (links : allowed i t γ)
      (j : I) (inU : Node.turnParameter (time i) j ∈ U) :
      L.FibreTest W.hd m u F 0 A (Node.turnParameter (time i) j) (γ j) := by
    apply inU
    have ex : Puiseux.q (b₀.ray.z i) = time i := b₀.runs.exp i (ray_ne b₀ hi)
    exact (links j).trans (congrArg (fun t => eval₂Hom (J.eval s) (axis₀ t))
      ((Puiseux.q_add _ _).trans (congrArg (· * Puiseux.q (j : ℂ)) ex)))
  obtain ⟨y, γ, same, sweep⟩ := L.swept_track (allowed := allowed) W.hd m lat u b₀.cont params zero near
    initial alongTurn f size track
  obtain ⟨k, rep, _⟩ := central_track r u.e s b 0
  refine ⟨k y, γ.map k.continuous, E,
    central_loopValue_of_rep r u.e s b 0 k rep γ f δ represented same, ?_, integral⟩
  have image : (fun j => (r.face u.e).view s ((γ.map k.continuous) j)) =
      fun j => affineView (γ j).val :=
    funext fun j => (rep (γ j)).unique (affineView_rep _)
  rw [image]
  exact sweep

set_option maxHeartbeats 400000 in
include hq hb per in
/-- C2.14–16 of #2721 for trperiod, Lemma `lem:gen`. Subdivide one
controlled lift of a representative of the return class on both sheets. The
representative can be straightened on the normalization, and on the joining
line one may replace the closing arc by a finite one. Keep its rational
row fixed in the positive radial marking. For each collar use the two
branch primitives to identify the finite part of its crossing. The
numerator identity kills the residue at time zero and the line contributes
zero. The waist ambiguity of this choice is handled separately. -/
theorem controlled_return {p : G → ℤ} (a : PencilRays r L V p)
    (c : PencilCycles r L M m u m₀ V a) (s : J.Mark)
    (v : N → ℂ) (P Q D : FormPoly)
    (eq : (∑ k : N, MvPolynomial.C (v k) * (r.face u.e).col s k) =
      P * pderiv 1 ((r.face u.e).f s) - Q * pderiv 0 ((r.face u.e).f s) +
        D * (r.face u.e).f s)
    (line : ∀ z : ℂ, eval ![z, 0] P = 0) (t : B ⊕ G) :
    ∃ (z : r.I.Z.pt (J.seat (J.loc s))) (γ : Path z z) (row : N → ℚ),
      (∀ w : cohom ℚ (r.I.Z.pt (J.seat (J.loc s))) 1,
        loopValue γ w = loopValue ((c.paths s).γ t) w) ∧
      (∀ O : Set (I × (PSpace (Fin 3)).pt ℂ), IsOpen O →
        (∀ j, (j, (r.face u.e).view s (γ j)) ∈ O) →
        ∀ᶠ l in 𝓝[>] (0 : I), InTube r L m ((a.ray s).lift l) (row ᵥ* (a.change s).val) O) ∧
      ∃ E : PeriodBlock N (0 : ℂ) id (0 : ℂ), a.ReadsReturn r L V s row E ∧
        (fun k => E.total k 0) ⬝ᵥ v = ((c.paths s).ret t).integral P Q := by
  obtain ⟨δ, finite, agree⟩ :=
    finite_return r u.e s (t := t) ((c.paths s).traces t)
  obtain ⟨z, γ, E, same, sweep, integral⟩ :=
    swept_subdivision r L hq hb m lat u s (a.ray s) (a.straight s)
      ((c.paths s).ret t) δ finite v P Q D eq line
  obtain ⟨row, read, carried⟩ := Smoothing.SweepsTo.row _ _ _ _ _ _ sweep
    (a.ray s).cont (a.change s)
  exact ⟨z, γ, row, fun w => (same w).trans ((c.paths s).loopValue_eq m₀ agree w),
    carried, E, read_sheets r L m lat u V per a s E row read, integral⟩

local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)

/-- The base, all free coefficients and the time, in that order. -/
def parameter (x : L.P.Y.Pt) : par :=
  (L.P.x.pt x ∘ y, fun j => x (L.P.p (X (some j))), x (L.P.p (X none)))

local notation "zeroTime" => fun (s : J.Mark) (t : ℂ) =>
  ((J.loc s ∘ y), (0 : Terms d → ℂ), t)

include hq hb in
set_option maxHeartbeats 400000 in
/-- C2.12–15, trperiod Lemma `lem:gen`. Keep the same central paths,
the same branch coordinates and one logarithm of each first variation
for the two charts. The two logarithmic lifts come with independent
marks. Read the labelled cycles in each lattice, with the common
monodromy matrix in this labelled order. Use `paired_exteriors`,
`sheet_coordinates`, `window_readings` and `window_on_sheets`. -/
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
  letI : TopologicalSpace (Option G) := ⊥
  letI : DiscreteTopology (Option G) := ⟨rfl⟩
  letI := Cell.HBFinite.assembled
  have rank := component_rank r L m (J.loc s) (by
    intro I fI dI h
    obtain ⟨D, _, F⟩ := pinch_at_rank r L hq hb (J.loc s) h
    exact ⟨D, F⟩)
  letI : DecidablePred (fun i => pencilSigns S i = 1) := fun i => inferInstance
  obtain ⟨A, A₀, same, ⟨F⟩, ⟨F₀⟩⟩ := paired_exteriors r L hq hb m lat u s _
    rank e he left right mark ref hm hr
  obtain ⟨c, eq⟩ := sheet_coordinates r L m lat u F.basis F.lattice
  obtain ⟨c₀, eq₀⟩ := sheet_coordinates r L m lat u F₀.basis F₀.lattice
  have signs : Smoothing.Necks.Loops.incidence (fun i => pencilSigns S i = 1) =
      pencilSigns S := by
    funext i
    rcases i with (i | i) | i <;> simp [Smoothing.Necks.Loops.incidence, pencilSigns]
  unfold parameter
  rw [base, hx]
  refine ⟨A, A₀, c, c₀, same, ?_, ?_⟩
  · have h := PlaneChart.window_on_sheets L.P F c eq (PlaneChart.window_readings L.P F c)
    rw [signs] at h
    exact h
  · have h := PlaneChart.window_on_sheets L.P F₀ c₀ eq₀ (PlaneChart.window_readings L.P F₀ c₀)
    rw [signs] at h
    exact h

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

private theorem waist_turn_log (z : ℂ) (h : z ≠ 0) :
    ∃ τ, Complex.exp (Node.spin * τ) = z := by
  have hn : Node.spin ≠ 0 := by
    unfold Node.spin
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  exact ⟨Complex.log z / Node.spin, by rw [mul_div_cancel₀ _ hn, Complex.exp_log h]⟩

private theorem waist_nonzero {K : Type} [Fintype K] [DecidableEq K]
    (D : GL K ℚ) (i : K) (h : ∀ j, D.val i j = 0) : False := by
  have one := congrArg (fun T : Matrix K K ℚ => T i i) D.val_inv
  simpa [Matrix.mul_apply, h] using one

set_option maxHeartbeats 400000 in
include hb per in
/-- C2.13 of #2721 for trperiod, Lemma `lem:gen`. A single open tube
works for all sufficiently small positive times. Read a geometric rim
there, then compare the actual marked waist by its signed winding. -/
private theorem waist_comparison {p : G → ℤ} (a : PencilRays r L V p)
    (c : PencilCycles r L M m u m₀ V a) (s : J.Mark) (i : G) :
    ∃ (α : ℂ) (g : I → N → ℂ), α ≠ 0 ∧
      (∀ k, Tendsto (fun t => g t k) (𝓝[>] (0 : I))
        (𝓝 (α * eval ((r.face u.e).node s i) ((r.face u.e).col s k)))) ∧
      ∀ᶠ t in 𝓝[>] (0 : I), ∃ n : ℤ, n ≠ 0 ∧ ∀ k,
        ((a.change s).val.map φ * (V.P ((a.ray s).lift t)).val) (.inl i) k =
          (n : ℂ) * g t k := by
  classical
  let F := analyticPencil (fun _ : ℂ => J.eval s) (r.p.ψ ∘ W.a) b
  let node := (r.face u.e).node s i
  let z := (node 0, node 1)
  have nodal : F.Nodal (0 : ℂ) (fun _ => z) :=
    (analytic_nodes (p := (0 : ℂ)) (fun _ => J.eval s) (fun _ => analyticAt_const)
      (r.p.ψ ∘ W.a) b (fun j => r.p.ψ ∘ W.ν j) r.nodal hb (.inl i)).1
  obtain ⟨A, reg, face, star⟩ := L.ray_numerators W.hd m u (J.eval s)
  obtain ⟨C, ρ, x, y₀, c₀, α, R, hc, _, hx, hy, hxr, hyr, ha, origin, good⟩ :=
    nodal.rim_origin (B := A) (fun j => reg j z)
  obtain ⟨V₀, ho, hz, patches⟩ := hc.rim_patch hx hy
  obtain ⟨O, opened, centre, aff, proj⟩ := Node.projective_rim ho hz
  have near := c.waist s i (Prod.snd ⁻¹' O) (opened.preimage continuous_snd)
    (fun _ q hq => centre q hq)
  obtain ⟨w, hw, along, -⟩ := a.straight s
  let time : I → ℂ := fun t => (t : ℂ) * w
  let Y : I → ℂ × (Terms d → ℂ) × ℂ := fun t => (0, 0, time t)
  have ht : Tendsto time (𝓝[>] (0 : I)) (𝓝 0) := by
    have h : Continuous time := by unfold time; fun_prop
    simpa [time] using (h.continuousWithinAt (s := Set.Ioi 0) (x := (0 : I))).tendsto
  have hY : Tendsto Y (𝓝[>] (0 : I)) (𝓝 (0, 0, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ht)
  refine ⟨α, fun t k => R.slope k (Y t), ha, ?_, ?_⟩
  · intro k
    have value : R.slope k (0, 0, 0) = α * eval node ((r.face u.e).col s k) := by
      rw [origin, face]
      have e : ![z.1,z.2] = node := by funext j; fin_cases j <;> rfl
      rw [e]
      rfl
    rw [← value]
    exact (R.waist k).regular.continuousAt.tendsto.comp hY
  · filter_upwards [self_mem_nhdsWithin, near, ht.eventually star, hY.eventually good,
        hY.eventually patches] with t hpos hloop hstar hgood hv
    have pos : 0 < (t : ℝ) := hpos
    have nz : time t ≠ 0 := mul_ne_zero (by exact_mod_cast pos.ne') (by exact_mod_cast hw.ne')
    obtain ⟨τ, hτ⟩ := waist_turn_log _ nz
    obtain ⟨D⟩ := hgood.2 τ hτ
    have point : L.P.coords (L.P.star.U.H.loc ((a.ray s).lift t)) =
        eval₂Hom (J.eval s) (axis₀ (time t)) := by
      have eq := along t
      rw [(a.ray s).loc t hpos] at eq
      exact eq
    obtain ⟨x₀, γ, inside, row⟩ := hloop
    obtain ⟨n, zero, read⟩ := L.measured_rim W.hd m lat u ((a.ray s).lift t)
      D hgood.1 hxr.le hyr.le
      (rim_equation L.P (r.p.ψ ∘ W.a) b (J.eval s) _ point)
      (hstar _ point) (fun v => rim_differentiable (J.eval s) (r.p.ψ ∘ W.a) b _ v.val)
      hx aff (fun q hq v he => hv v (proj q hq v.val he)) γ inside
    refine ⟨n, fun hn => waist_nonzero (a.change s) (.inl i)
      (fun k => (row k).symm.trans (zero hn k)), fun k => ?_⟩
    rw [per, Matrix.mul_apply]
    refine Eq.trans ?_ (read k)
    exact Finset.sum_congr rfl fun j _ => congrArg
      (fun x : ℚ => φ x * (L.measured W.hd m lat u).matrix ((a.ray s).lift t) j k) (row j).symm

set_option maxHeartbeats 400000 in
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
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  let f := fun t k => ((a.change s).val.map φ * (V.P ((a.ray s).lift t)).val) (.inl i) k
  have hf (k) : Tendsto (fun t => f t k) (𝓝[>] (0 : I)) (𝓝 (U (J.loc s) (.inl i) k)) := by
    refine ((continuous_id.matrix_elem (.inl i) k).continuousAt.tendsto.comp (lim s)).congr' ?_
    exact Eventually.of_forall fun _ => Smoothing.waist_untwist p _ _ i k
  obtain ⟨α, g, ha, hg, mult⟩ := waist_comparison r L hb M m lat u m₀ V per a c s i
  let b₀ : N → ℂ := fun k => eval ((r.face u.e).node s i) ((r.face u.e).col s k)
  -- The low monomial in the homogenizing variable becomes one on this chart.
  let t : Terms (d - 3) := ⟨Finsupp.single 1 (d - 3), Finsupp.degree_single _ _⟩
  let j := u.e.symm (.inl t)
  have one : b₀ j = 1 := by
    have low : PlaneTest.lowExp (d := d) t = 0 := by
      ext l
      fin_cases l <;> simp [PlaneTest.lowExp, t, Finsupp.single_apply]
    dsimp only [b₀, Restriction.face, j]
    rw [Equiv.apply_symm_apply]
    simp [PlaneTest.frameColumn, low, MvPolynomial.monomial_zero']
  obtain ⟨z, nz, hz⟩ := Smoothing.waist_ratio (f := f) (g := g) (b := b₀) ha hf hg mult j one
  refine ⟨z, nz, fun v => ?_⟩
  rw [Matrix.mulVec, dotProduct, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hz k, map_mul, eval_C]
  unfold b₀
  ring

set_option maxHeartbeats 400000 in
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
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  obtain ⟨z, γ, row, same, carried, E, read, integral⟩ :=
    controlled_return r L hq hb M m lat u m₀ V per a c s v P Q D eq line t
  have collapse := trace_rows r L hq M m u m₀ V a c s t γ row same carried
  have vanish (i : G) : (U (J.loc s) *ᵥ v) (.inl i) = 0 := by
    obtain ⟨d, _, hd⟩ := waist_values r L hq hb M m lat u m₀ V per a c U lim s i
    obtain ⟨hf, hy, hx⟩ := zero_at_node r L m u s i
    rw [hd v, eq, map_add, map_sub, map_mul, map_mul, map_mul, hy, hx, hf]
    simp
  rw [← return_of_collapse r L M m u m₀ V a c s t row collapse _ vanish]
  change (φ ∘ row) ⬝ᵥ (U (J.loc s) *ᵥ v) = _
  rw [Matrix.dotProduct_mulVec, return_finite_part r L V a U lim s row E read]
  exact integral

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
