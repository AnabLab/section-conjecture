import SectionConjecture.LogBound.PlaneAnchor.PinchedLayout
import SectionConjecture.LogBound.PlaneAnchor.PreparedExterior
import SectionConjecture.LogBound.PlaneAnchor.TotalRay
import SectionConjecture.LogBound.PlaneAnchor.PositiveRay
import SectionConjecture.LogBound.PlaneAnchor.ShortPinchProbe
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMarking
import SectionConjecture.LogBound.PlaneAnchor.AffineMarking

/-!
# From the two normalized exteriors to a marked pinch

For trperiod, Lemma `lem:gen`, C2.5 and C2.16. The ray, the collapse
and the motion of smooth points are chosen together. The graph returns
and the relation on the waists then use the same parametrized necks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Betti PlaneEquation Cell Smoothing Smoothing.Necks
open scoped unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
    {B : Type} [Fintype B] [DecidableEq B] {x : J.Pt}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)

variable [Fintype ι] [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]

/-- The remaining smoothing step of trperiod, Lemma `lem:gen`, C2.5
and C2.16 of #2721. The normalized loops, common radius, compact
exterior product and original central comparison are already fixed.
Choose a sufficiently short positive ray, its labelled pinch and the
radial sweeps on this product. Use `RayCut.of_total` for the motion.
This geometric assembly needs further decomposition. -/
theorem PreparedExterior.pinched_product [Cell.HBFinite] [BettiMarkingLaws]
    [TracePurity] [Purity] (M : RayBasis r B x) (P : PreparedExterior r L M) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧ Nonempty (PinchedLayout r L D M) := by
  sorry

/-- Large task for trperiod.tex 1145–1151, #2721 C2.5. Reserved for worker-4.
Choose the actual positive ray together with its labelled
pinch and motion. Use `family_axes` and `AxisDomains.normalized_paths`
before `positive_ray`. Use `clock_crossing` on the necks, the original
plane comparison for both central inclusions, `short_pinch_probe` for
the sweeps, and `RayCut.of_total` for the motion on the same pinch. -/
theorem pinched_product [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
    (hb : ∀ i, IsUnit (MvPolynomial.eval (r.p.ψ ∘ W.ν i) (form b)))
    (M : RayBasis r B x) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧ Nonempty (PinchedLayout r L D M) := by
  obtain ⟨P⟩ := prepared_exterior r L hq hb M
  exact P.pinched_product r L M

open Analytic in
/-- Match the radial endpoints on the smooth side by comparing their images
on the pinched side. This works in either direction at the tree neck. -/
private theorem through_rims {E O X Y D : Type} [TopologicalSpace E] [TopologicalSpace O]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D] [Plots D]
    {old : C(O, X)} {near : C(O, Y)} {cone : C(E × I × Circle, X)}
    {neck : C(E × I × Circle, Y)} {node : C(E, X)} {t : I} {f : C(Y, X)}
    (H : CollarInputs old near cone neck node t) (P : Pinch old near cone neck node t)
    (same : P.f = f) {k : C(D, X)} {S F : Set D} {b : S → ℂ → D} {r : ℝ}
    (R : RadiusArcs b F r)
    {c : C(↥((⋃ i, b i '' Metric.ball 0 r)ᶜ), O)}
    (outside : ∀ z, old (c z) = k z.val)
    (i j : S) {a d : D} (src : i.val = a) (dst : j.val = d)
    {l m : E} {u v : I × Circle} {x y : Y}
    {p : Path x (Necks.collar neck l u)} {q : Path (Necks.collar neck m v) y}
    (out : AffineArc f k F p i.val (b i r)) (back : AffineArc f k F q (b j r) j.val) :
    ∃ g : Leg near c (Necks.collar neck l u) (Necks.collar neck m v),
      Nonempty (AffineArc f k F ((p.trans g.path).trans q) a d) := by
  subst a d
  have on_ext (z) : f (near (c z)) = k z.val := by
    rw [← same, P.outside, outside]
  have first := out.read 1
  have last := back.read 0
  rw [p.target, out.path.target, ← same] at first
  rw [q.source, back.path.source, ← same] at last
  have start (z : ↥((⋃ i, b i '' Metric.ball 0 r)ᶜ)) (hz : z.val = b i r) : near (c z) = Necks.collar neck l u := by
    apply (H.seam _ (l, u)).mpr
    rw [outside, hz]
    exact first.symm.trans (P.inside (l, u))
  have finish (z : ↥((⋃ i, b i '' Metric.ball 0 r)ᶜ)) (hz : z.val = b j r) : near (c z) = Necks.collar neck m v := by
    apply (H.seam _ (m, v)).mpr
    rw [outside, hz]
    exact last.symm.trans (P.inside (m, v))
  obtain ⟨g, ⟨mid⟩⟩ := R.exterior c near
    (fun _ h ha => (Set.mem_iUnion.mp ha).elim fun e he => h e he) on_ext i j start finish
  exact ⟨g, ⟨(out.trans mid).trans back⟩⟩

variable {D : RayCut r L x} {M : RayBasis r B x} (F : PinchedLayout r L D M)

local notation "Y" => SFT.pt (PSpace.Embedded.sft (model L.coeffsAt))
  (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))

set_option maxHeartbeats 400000 in
/-- Large task for trperiod.tex 1145–1151, #2721 C2.16.
Apply `labelled_returns` with the three paths from
`RadiusArcs.outgoing`, `exterior`, `incoming` on this layout. Use
`pinch.inside` and `pinch.outside` via `same`. To identify the endpoints
use injectivity of `old` and the seam equivalence in `collars`.
The return through P reverses the tree crossing. -/
theorem pinched_returns (i : G) :
    ∃ l : ReturnLegs F.near F.neck F.curve F.line (fun j => pencilSigns S j = 1) i 1 1 1 1,
      Projects (B := B) r x (.inr i) ((l.cutGraph F.lo F.hi).map D.f.continuous) := by
  let k := (r.I.c ≫ r.I.π).an (J.seat x)
  let j := (r.I.l ≫ r.I.π).an (J.seat x)
  have inside (v : Option G × I × Circle) : D.f (F.neck v) = F.cone v := by
    rw [← F.same, F.pinch.inside]
  let out (e : Option G) := F.paths.curve.outgoing (f := D.f) (k := k)
    (F.A.curve (.inl e)) (F.hi.map (Necks.collar F.neck e).continuous)
    (fun t => (inside (e, F.hi t)).trans (F.high e t))
  refine labelled_returns r (x := x) (near := F.near) (neck := F.neck) (c := F.curve)
    (j := F.line) (f := D.f) (lo := F.lo) (hi := F.hi) ?_ ?_ ?_ i
  · intro a
    let e : {e : G // pencilSigns S e ≠ 1} := ⟨.inl (.inl a), zero_ne_one⟩
    let back := F.paths.curve.incoming (f := D.f) (k := k) (F.A.curve (.inr e))
      (F.lo.map (Necks.collar F.neck (some e.val)).continuous)
      (fun t => (inside (some e.val, F.lo t)).trans (F.lowSelf e t))
    exact through_rims F.collars F.pinch F.same (k := k) F.paths.curve (c := F.curve) F.curve_eq
      (F.A.curve (.inl (some e.val))) (F.A.curve (.inr e))
      (F.A.upper (some e.val)).1 (F.A.lower e).1 (out (some e.val)) back
  · intro a
    let back := F.paths.curve.incoming (f := D.f) (k := k) (F.A.curve (.inl none))
      (F.hi.map (Necks.collar F.neck none).continuous).symm
      (fun t => (inside (none, F.hi (unitInterval.symm t))).trans
        (F.high none (unitInterval.symm t)))
    refine through_rims F.collars F.pinch F.same (k := k) F.paths.curve (c := F.curve) F.curve_eq
      (F.A.curve (.inl (some (attachment S a)))) (F.A.curve (.inl none))
      ?_ (F.A.upper none).1 (out (some (attachment S a))) back
    exact (F.A.upper (some (attachment S a))).1.trans (by cases a <;> rfl)
  · intro a
    let e : {e : G // pencilSigns S e = 1} := ⟨attachment S a, by cases a <;> rfl⟩
    let start := F.paths.line.outgoing (f := D.f) (k := j) (F.A.line none)
      (F.lo.map (Necks.collar F.neck none).continuous).symm (fun t => by
        have h := F.lowLine none (unitInterval.symm t)
        rw [unitInterval.coe_symm_eq, sub_sub_cancel] at h
        exact (inside (none, F.lo (unitInterval.symm t))).trans h)
    let back := F.paths.line.incoming (f := D.f) (k := j) (F.A.line (some e))
      (F.lo.map (Necks.collar F.neck (some e.val)).continuous)
      (fun t => (inside (some e.val, F.lo t)).trans (F.lowLine (some e) t))
    have dst : (F.A.line (some e)).val =
        (a.elim (fun b => r.ea b ≫ r.I.k) (fun _ => r.I.jQ)).an (J.seat x)
          (SFT.basePt (J.seat x)) :=
      (F.A.attach (some e)).1.trans (by cases a <;> rfl)
    obtain ⟨l, ⟨h⟩⟩ := through_rims F.collars F.pinch F.same (k := j) F.paths.line
      (c := F.line) F.line_eq (F.A.line none) (F.A.line (some e))
      (F.A.attach none).1 dst start back
    exact ⟨l, ⟨h.toTraceArc⟩⟩

/-- Medium task for trperiod.tex 1145–1151, #2721 C2.5.
Use `Restriction.joining_dimension` and `Loops.relation_of_full_rims`
with the circles of `F.paths`, the bijection `F.A.line` and the angular
identity `F.rim`. The coefficient of each self-node is zero. -/
theorem pinched_relation [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    {z : Y}
    (K : Loops B F.near F.neck waistTime F.curve F.line (fun i => pencilSigns S i = 1) z)
    (phase : K.d = fun _ => 1) : K.Relation := by
  obtain ⟨conn, dim, -⟩ := r.joining_dimension x
  have : IsProper r.I.J.π := MorphismProperty.of_isPullback (P := @IsProper) r.l.pb
    (show IsProper S.L.π from IsProjective.isProper _)
  have : CompactSpace (r.I.J.pt (J.seat x)) := r.I.J.π.compactSpace_an _
  have reg := (curve_fibre_at r.I.J (J.seat x) dim).2.2.1
  let : Fintype (lineEnds r x) := Fintype.ofEquiv _ F.A.line
  refine K.relation_of_full_rims reg dim F.paths.disk F.paths.rim F.paths.closed
    F.paths.cover F.paths.apart F.A.line F.line fun a t => ?_
  rw [F.rim a _ _ (F.paths.boundary (F.A.line a) t), phase]
  simp [positiveTurn]

set_option maxHeartbeats 400000 in
/-- Large task for trperiod.tex 1145–1151, #2721 C2.5 and C2.16.
Apply `ComponentBasis.with_cuts` to `M.M` and the
given returns. Use `CutLabels.bound` via `F.index` and `Loops.cut_marking`
with `F.turn`, then `RayCut.marked`. Forget only the avoidance proof in
the input basis there. The component projections are `M.projects`. -/
theorem pinched_marking [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    [DecidableEq S.o] [DecidableEq S.a]
    (size : finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B)
    (returns : ∀ i : G,
      ∃ l : ReturnLegs F.near F.neck F.curve F.line (fun j => pencilSigns S j = 1) i 1 1 1 1,
        Projects (B := B) r x (.inr i) ((l.cutGraph F.lo F.hi).map D.f.continuous))
    (relation : ∀ {z : Y}
      (K : Loops B F.near F.neck waistTime F.curve F.line (fun i => pencilSigns S i = 1) z),
      K.d = (fun _ => 1) → K.Relation) :
    Nonempty (RayLoops r L B D) := by
  let V := (model L.coeffsAt).sft
  have : Smooth V.π := L.smooth
  have : IsProjective V.π := inferInstanceAs (IsProjective (model L.coeffsAt).π)
  have : GeometricallyConnected V.π := L.connected
  have : PathConnectedSpace Y :=
    (projective_curve_data V L.dimension
      (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))).2.2.1
  obtain ⟨K, γ, phase, arc, same, proj⟩ := M.M.with_cuts
    (near := F.near) (neck := F.neck) (c := F.curve) (j := F.line)
    (join := fun i => pencilSigns S i = 1) F.paths.base F.paths.components
    waistTime (F.neck (none, waistTime, 1)) F.lo F.hi F.crossing_eq
    (fun i {_} p => Projects (B := B) r x (.inr i) (p.map D.f.continuous)) returns
  obtain ⟨⟨norm⟩, finite, bound⟩ := CutLabels.bound r x F.labels size
  have nodes : F.node = ⟨fun i => r.I.i.an (J.seat x) (F.labels.nodes i),
      continuous_of_discreteTopology⟩ := ContinuousMap.ext F.index
  rw [← nodes] at norm
  have marking := Loops.cut_marking (H := L.P.star.U.H) (V := V)
    (s := D.ray.lift 1) (r := D.last) K L.dimension F.collars F.pinch norm bound
    F.curve_eq M.M arc (relation K phase) D.path D.closes F.turn
  rw [F.same] at marking
  refine RayCut.marked r L D (node := F.node) K marking.some ?_ ?_ ?_
    ⟨M.M.α, M.M.x, Set.notMem_empty _, M.M.q, fun _ _ => Set.notMem_empty _, M.M.read⟩
    size arc M.projects ?_ γ same proj
  · intro i
    rw [F.index]
    exact F.labels.reps (some i)
  · intro a
    rw [← F.same, F.pinch.outside, F.curve_eq]
  · intro i z
    rw [← F.same, F.pinch.centre]
  · funext i
    rcases i with (i | i) | i <;> simp [Loops.incidence, pencilSigns]

/-- Construct the pinch at the component's own rank. Apply this both
to an auxiliary enumeration and to the actual component indices. -/
theorem pinch_at_rank [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    [DecidableEq S.o] [DecidableEq S.a]
    (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
    (hb : ∀ i, IsUnit (MvPolynomial.eval (r.p.ψ ∘ W.ν i) (form b)))
    (x : J.Pt) (size : finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧ Nonempty (RayLoops r L B D) := by
  obtain ⟨M⟩ := ray_basis r x size
  obtain ⟨D, motion, ⟨F⟩⟩ := pinched_product r L hq hb M
  exact ⟨D, motion, pinched_marking r L F size (pinched_returns r L F)
    (fun K => pinched_relation r L F K)⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
