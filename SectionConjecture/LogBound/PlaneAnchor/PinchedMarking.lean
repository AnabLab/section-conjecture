import SectionConjecture.LogBound.PlaneAnchor.PinchedLayout
import SectionConjecture.LogBound.PlaneAnchor.TotalRay
import SectionConjecture.LogBound.PlaneAnchor.PositiveRay
import SectionConjecture.LogBound.PlaneAnchor.ShortPinchProbe
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMarking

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
  sorry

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
  have curve (a : ↥((F.A.curveDisks F.u)ᶜ)) : D.f (F.near (F.curve a)) = k a.val := by
    rw [← F.same, F.pinch.outside]
    exact F.curve_eq a
  have away (a) (h : ∀ e, a ∉ (F.A.c e).map '' Metric.ball 0 F.u) :
      a ∈ (F.A.curveDisks F.u)ᶜ :=
    fun ha => (Set.mem_iUnion.mp ha).elim fun e he => h e he
  have upper (e : Option G) (a : ↥((F.A.curveDisks F.u)ᶜ))
      (ha : a.val = (F.A.c (F.A.curve (.inl e))).map F.u) :
      F.near (F.curve a) = Necks.collar F.neck e (1, 1) := by
    apply (F.collars.seam _ (e, 1, 1)).mpr
    rw [F.curve_eq, ha]
    have h := F.high e 1
    rw [Path.target, show ((1 : I) : ℝ) = 1 from rfl, Clock.one, Complex.ofReal_one, mul_one] at h
    exact h.symm
  let out (e : Option G) := F.paths.curve.outgoing (f := D.f) (k := k)
    (F.A.curve (.inl e)) (F.hi.map (Necks.collar F.neck e).continuous)
    (fun t => (inside (e, F.hi t)).trans (F.high e t))
  refine labelled_returns r (x := x) (near := F.near) (neck := F.neck) (c := F.curve)
    (j := F.line) (f := D.f) (lo := F.lo) (hi := F.hi) ?_ ?_ ?_ i
  · intro a
    let e : {e : G // pencilSigns S e ≠ 1} := ⟨.inl (.inl a), zero_ne_one⟩
    have lower (z : ↥((F.A.curveDisks F.u)ᶜ))
        (hz : z.val = (F.A.c (F.A.curve (.inr e))).map F.u) :
        F.near (F.curve z) = Necks.collar F.neck (some e.val) (0, 1) := by
      apply (F.collars.seam _ (some e.val, 0, 1)).mpr
      rw [F.curve_eq, hz]
      have h := F.lowSelf e 0
      rw [Path.source, show ((0 : I) : ℝ) = 0 from rfl, sub_zero, Clock.one,
        Complex.ofReal_one, mul_one] at h
      exact h.symm
    obtain ⟨l, ⟨mid⟩⟩ := F.paths.curve.exterior F.curve F.near away curve
      (F.A.curve (.inl (some e.val))) (F.A.curve (.inr e)) (upper (some e.val)) lower
    let back := F.paths.curve.incoming (f := D.f) (k := k) (F.A.curve (.inr e))
      (F.lo.map (Necks.collar F.neck (some e.val)).continuous)
      (fun t => (inside (some e.val, F.lo t)).trans (F.lowSelf e t))
    have h := ((out (some e.val)).trans mid).trans back
    rw [(F.A.upper _).1, (F.A.lower _).1] at h
    exact ⟨l, ⟨h⟩⟩
  · intro a
    obtain ⟨l, ⟨mid⟩⟩ := F.paths.curve.exterior F.curve F.near away curve
      (F.A.curve (.inl (some (attachment S a)))) (F.A.curve (.inl none))
      (upper (some (attachment S a))) (upper none)
    let back := F.paths.curve.incoming (f := D.f) (k := k) (F.A.curve (.inl none))
      (F.hi.map (Necks.collar F.neck none).continuous).symm
      (fun t => (inside (none, F.hi (unitInterval.symm t))).trans
        (F.high none (unitInterval.symm t)))
    have h := ((out (some (attachment S a))).trans mid).trans back
    rw [(F.A.upper _).1, (F.A.upper _).1] at h
    refine ⟨l, ⟨?_⟩⟩
    cases a <;> exact h
  · intro a
    let e : {e : G // pencilSigns S e = 1} := ⟨attachment S a, by cases a <;> rfl⟩
    have line (z : ↥((F.A.lineDisks F.u)ᶜ)) : D.f (F.near (F.line z)) = j z.val := by
      rw [← F.same, F.pinch.outside]
      exact F.line_eq z
    have lower (b : Option {e : G // pencilSigns S e = 1}) (z : ↥((F.A.lineDisks F.u)ᶜ))
        (hz : z.val = (F.A.k (F.A.line b)).map F.u) :
        F.near (F.line z) = Necks.collar F.neck (b.map Subtype.val) (0, 1) := by
      apply F.rim b 1 z
      rw [hz]
      simp
    obtain ⟨l, ⟨mid⟩⟩ := F.paths.line.exterior F.line F.near
      (fun _ h ha => (Set.mem_iUnion.mp ha).elim fun b hb => h b hb) line
      (F.A.line none) (F.A.line (some e)) (lower none) (lower (some e))
    let start := F.paths.line.outgoing (f := D.f) (k := j) (F.A.line none)
      (F.lo.map (Necks.collar F.neck none).continuous).symm (fun t => by
        have h := F.lowLine none (unitInterval.symm t)
        rw [unitInterval.coe_symm_eq, sub_sub_cancel] at h
        exact (inside (none, F.lo (unitInterval.symm t))).trans h)
    let back := F.paths.line.incoming (f := D.f) (k := j) (F.A.line (some e))
      (F.lo.map (Necks.collar F.neck (some e.val)).continuous)
      (fun t => (inside (some e.val, F.lo t)).trans (F.lowLine (some e) t))
    have h := ((start.trans mid).trans back).toTraceArc
    rw [(F.A.attach _).1, (F.A.attach _).1] at h
    refine ⟨l, ⟨?_⟩⟩
    cases a <;> exact h

/-- Medium task for trperiod.tex 1145–1151, #2721 C2.5.
Use `Restriction.joining_dimension` and `Loops.relation_of_full_rims`
with the circles of `F.paths`, the bijection `F.A.line` and the angular
identity `F.rim`. The coefficient of each self-node is zero. -/
theorem pinched_relation [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    {z : Y}
    (K : Loops B F.near F.neck waistTime F.curve F.line (fun i => pencilSigns S i = 1) z)
    (phase : K.d = fun _ => 1) : K.Relation := by
  sorry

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
  sorry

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
