import SectionConjecture.LogBound.PlaneAnchor.RadialSweep
import SectionConjecture.LogBound.PlaneAnchor.CarriedLoops
import SectionConjecture.LogBound.PlaneAnchor.CurveMarkData
import SectionConjecture.LogBound.PlaneAnchor.SegmentProbe
import SectionConjecture.LogBound.PlaneAnchor.TailMotion

/-!
# Radial sweeps in the original marking from the slices of one product

Carry the long loops back to the short slice. The initial time can
then depend on the neighbourhood on which a finite class extends.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open AlgebraicGeometry Filter Module
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Betti
open Smoothing Necks CurveAnchor
open SectionConjecture.LogBound.PlaneAnchor.Transport
open scoped Topology unitInterval

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace O] [CompactSpace O] [TopologicalSpace (Option E)]
    [DiscreteTopology (Option E)] [DecidableEq E] [Fintype E]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g B (u e) (v e) (c e)}
    {D L : Hall} {Y : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}
    {edge : Edge L.A D.A} {x : L.Pt} {M : SchFT edge.A} {Z : SchFT L.A}

private abbrev PosTime := ↥(Set.Ioi (0 : I))
private abbrev lastPt : PosTime := ⟨1, (zero_lt_one : (0 : I) < 1)⟩

omit [T2Space X] [CompactSpace O] in
/-- Carry the same marked loops to the short endpoint, and use
the lifted punctured path for the motion over the remaining tail. -/
private theorem sweep_after_probe [TracePurity] [Smooth Y.π] [IsProjective Y.π]
    [GeometricallyConnected Y.π]
    (hd : ∀ y, Y.π.rdim y = 1) (a : SFT.Cart (Sp.map edge.base) Z M)
    (b : SFT.Cart (Sp.map edge.loc) Y M) (d : MarkedRay D edge x.toRingHom)
    (P : H.Product π j V O)
    (base : ∀ z, π (j z) = z.val.1)
    (T : Sheets F R π V Y loc) (y : C(PosTime, ↥W))
    (hy : ∀ t : PosTime, D.loc (d.lift t.val) = loc (y t))
    {o : ↥V}
    {i₀ : C(Z.pt (L.seat x), X)} (D₀ : P.Slice o i₀)
    (m₀ : ∀ e, (A e).Cylinder F o.val (u e) (v e) (cone (u e) (v e)))
    (i : ∀ t : PosTime, C(Y.pt (D.seat (D.loc (d.lift t.val))), X))
    (C' : ∀ t : PosTime, P.Slice (T.point (y t)) (i t))
    (n : ∀ (t : PosTime) e, (R e).Realization F (y t).val.1 (y t).val.2)
    (inc : ∀ t z h, T.map ⟨i t z, h⟩ = z.val)
    (long : Pinch D₀.old (C' lastPt).old
      (Necks.assemble fun e => (m₀ e).place D₀.affine)
      (Necks.assemble fun e => (n lastPt e).cylinder.place (C' lastPt).affine)
      (placedNodes m₀ D₀.affine) waistTime)
    {OC OJ N : Type} [TopologicalSpace OC] [TopologicalSpace OJ]
    [DecidableEq N] [Fintype N] {iC : C(OC, O)} {iJ : C(OJ, O)} {join : E → Prop}
    {pt : Y.pt (D.seat (D.loc (d.lift 1)))}
    (loops : Loops N (C' lastPt).old
      (Necks.assemble fun e => (n lastPt e).cylinder.place (C' lastPt).affine)
      waistTime iC iJ join pt)
    {basis : Basis (E ⊕ N ⊕ E) ℚ (cohom ℚ (Y.pt (D.seat (D.loc (d.lift 1)))) 1)}
    (descent : Loops.Descent long.f basis)
    (dual : ∀ i l, loopValue (loops.based i) (descent.d l) = if l = i then 1 else 0)
    (t : I) (ht : 0 < t) :
    let z : PosTime := ⟨t * 1, mul_pos ht (zero_lt_one : (0 : I) < 1)⟩
    ∀ (pinch : Pinch D₀.old (C' z).old
      (Necks.assemble fun e => (m₀ e).place D₀.affine)
      (Necks.assemble fun e => (n z e).cylinder.place (C' z).affine)
      (placedNodes m₀ D₀.affine) waistTime) {Q : Type} [TopologicalSpace Q],
    Probe pinch M (raySegment (cut d t ht)) (b.an (raySegment_end (cut d t ht)))
      (a.an (raySegment_start (cut d t ht))) Q →
    Nonempty (RadialSweep a b (cut d t ht) t d long.f) := by
  intro z pinch Q top probe
  have he : z.val = t := mul_one _
  have path := (projective_curve_data Y hd (D.seat (D.loc (d.lift z.val)))).2.2.1
  obtain ⟨pt₀⟩ := path.nonempty
  let paths := fun q => PathConnectedSpace.somePath pt₀ q
  let initial := (C' lastPt).carry (C' z) (fun e => (n lastPt e).cylinder)
    (fun e => (n z e).cylinder) loops paths
  have same : loops.Same initial := (C' lastPt).carry_same (C' z) (fun e => (n lastPt e).cylinder)
    (fun e => (n z e).cylinder) loops paths
  have free := (projective_curve_data Y hd (D.seat (D.loc (d.lift 1)))).2.2.2.2.2
  have hz : y z = y ⟨t, ht⟩ := congrArg y (Subtype.ext he)
  have sweep := T.tail_motion base d.lift d.cont y hy t ht hz (w' := y lastPt) rfl
    (congrArg d.lift he) (s' := d.lift 1) rfl (C' z) (C' lastPt) (inc z) (inc lastPt)
    (n z) (n lastPt)
  exact ⟨⟨O, E, N, OC, OJ, Q, waistTime, D₀.old, _, _, (C' z).old, (C' lastPt).old,
    _, _, pinch, long, rfl, probe, iC, iJ, join, pt₀, pt, initial, loops,
    ⟨same.phase.symm, same.angle.symm, fun i u => (same.component i u).symm,
      fun e => (same.returns e).symm⟩, basis, descent, dual, free, sweep⟩⟩

/-- The comparison from the projective pencil is required only on the
pullback to each segment. All cuts use the same marked smooth endpoint. -/
theorem segment_sweeps [TracePurity] [Smooth Y.π] [IsProjective Y.π] [GeometricallyConnected Y.π]
    (hd : ∀ y, Y.π.rdim y = 1) (a : SFT.Cart (Sp.map edge.base) Z M)
    (b : SFT.Cart (Sp.map edge.loc) Y M) (d : MarkedRay D edge x.toRingHom)
    (P : H.Product π j V O) (hV : (p, g, (0 : ℂ)) ∈ interior V)
    (hj : Function.Injective j) (base : ∀ z, π (j z) = z.val.1)
    (T : Sheets F R π V Y loc) (y : C(PosTime, ↥W))
    (hy : ∀ t : PosTime, D.loc (d.lift t.val) = loc (y t))
    (w : ℂ) (hw : ∀ t : PosTime, (y t).val.1 = (p, g, (t.val : ℂ) * w))
    (reg : BettiRegular (Z.pt (L.seat x))) {o : ↥V} (ho : o.val = (p, g, (0 : ℂ)))
    {i₀ : C(Z.pt (L.seat x), X)} (D₀ : P.Slice o i₀)
    (m₀ : ∀ e, (A e).Cylinder F o.val (u e) (v e) (cone (u e) (v e)))
    (i : ∀ t : PosTime, C(Y.pt (D.seat (D.loc (d.lift t.val))), X))
    (C' : ∀ t : PosTime, P.Slice (T.point (y t)) (i t))
    (n : ∀ (t : PosTime) e, (R e).Realization F (y t).val.1 (y t).val.2)
    (inc : ∀ t z h, T.map ⟨i t z, h⟩ = z.val)
    (lift : ∀ (t : I) (ht : 0 < t),
      ∃ k : C({q : X × I // π q.1 = rayParameter p g ((t : ℂ) * w) q.2}, M.X.pt ℂ),
        (∀ q, M.π.pt (k q) = raySegment (cut d t ht) q.val.2) ∧
        (∀ z h, k ⟨(i ⟨t * 1, mul_pos ht (zero_lt_one : (0 : I) < 1)⟩ z, 1), h⟩ =
          ((b.an (raySegment_end (cut d t ht))) z).val) ∧
        ∀ z h, k ⟨(i₀ z, 0), h⟩ = ((a.an (raySegment_start (cut d t ht))) z).val)
    (long : Pinch D₀.old (C' lastPt).old
      (Necks.assemble fun e => (m₀ e).place D₀.affine)
      (Necks.assemble fun e => (n lastPt e).cylinder.place (C' lastPt).affine)
      (placedNodes m₀ D₀.affine) waistTime)
    {OC OJ N : Type} [TopologicalSpace OC] [TopologicalSpace OJ]
    [DecidableEq N] [Fintype N] {iC : C(OC, O)} {iJ : C(OJ, O)} {join : E → Prop}
    {pt : Y.pt (D.seat (D.loc (d.lift 1)))}
    (loops : Loops N (C' lastPt).old
      (Necks.assemble fun e => (n lastPt e).cylinder.place (C' lastPt).affine)
      waistTime iC iJ join pt)
    {basis : Basis (E ⊕ N ⊕ E) ℚ (cohom ℚ (Y.pt (D.seat (D.loc (d.lift 1)))) 1)}
    (descent : Loops.Descent long.f basis)
    (dual : ∀ i l, loopValue (loops.based i) (descent.d l) = if l = i then 1 else 0) :
    ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
      Nonempty (RadialSweep a b (cut d t ht) t d long.f) := by
  have tend : Tendsto (fun t : I => (t : ℂ) * w) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : I => (t : ℂ) * w) by
      fun_prop).continuousWithinAt (s := Set.Ioi (0 : I)) (x := 0)
  refine (tend.eventually (P.segment_probe hV hj base)).mono ?_
  intro t short ht
  let z : PosTime := ⟨t * 1, mul_pos ht (zero_lt_one : (0 : I) < 1)⟩
  have he : z.val = t := mul_one _
  have geom := projective_curve_data Y hd (D.seat (D.loc (d.lift z.val)))
  have regular := geom.2.2.2.1
  have : IsProper Y.π := IsProjective.isProper _
  let := Y.π.compactSpace_an (D.seat (D.loc (d.lift z.val)))
  have endpt : (T.point (y z)).val = (p, g, (t : ℂ) * w) := by
    change (y z).val.1 = _
    rw [hw, he]
  obtain ⟨k, proj, h₁, h₀⟩ := lift t ht
  have both :=
    short regular reg (i := i z) (i₀ := i₀) (a := o) (b := T.point (y z))
      ho endpt D₀ (C' z) m₀ (fun e => (n z e).cylinder)
      (fun e => (n z e).negative) M (raySegment (cut d t ht))
      (b.an (raySegment_end (cut d t ht))) (a.an (raySegment_start (cut d t ht))) k proj h₁ h₀
  exact sweep_after_probe hd a b d P base T y hy D₀ m₀ i C' n inc long
    loops descent dual t ht both.choose both.choose_spec.some

/-- Arbitrarily short cuts of a straight ray admit probes compatible
with the marked collapse on its original smooth endpoint. -/
theorem sweeps [TracePurity] [Smooth Y.π] [IsProjective Y.π] [GeometricallyConnected Y.π]
    (hd : ∀ y, Y.π.rdim y = 1) (a : SFT.Cart (Sp.map edge.base) Z M)
    (b : SFT.Cart (Sp.map edge.loc) Y M) (d : MarkedRay D edge x.toRingHom)
    (P : H.Product π j V O) (hV : (p, g, (0 : ℂ)) ∈ interior V)
    (hj : Function.Injective j) (base : ∀ z, π (j z) = z.val.1)
    (T : Sheets F R π V Y loc) (y : C(PosTime, ↥W))
    (hy : ∀ t : PosTime, D.loc (d.lift t.val) = loc (y t))
    (w : ℂ) (hw : ∀ t : PosTime, (y t).val.1 = (p, g, (t.val : ℂ) * w))
    (reg : BettiRegular (Z.pt (L.seat x))) {o : ↥V} (ho : o.val = (p, g, (0 : ℂ)))
    {i₀ : C(Z.pt (L.seat x), X)} (D₀ : P.Slice o i₀)
    (m₀ : ∀ e, (A e).Cylinder F o.val (u e) (v e) (cone (u e) (v e)))
    (i : ∀ t : PosTime, C(Y.pt (D.seat (D.loc (d.lift t.val))), X))
    (C' : ∀ t : PosTime, P.Slice (T.point (y t)) (i t))
    (n : ∀ (t : PosTime) e, (R e).Realization F (y t).val.1 (y t).val.2)
    (inc : ∀ t z h, T.map ⟨i t z, h⟩ = z.val)
    (k : C(X, M.X.pt ℂ))
    (proj : ∀ (t : I) q, π q = (p, g, (t : ℂ) * w) → M.π.pt (k q) = raySegment d t)
    (h₀ : ∀ z, k (i₀ z) = ((a.an (raySegment_start d)) z).val)
    (h₁ : ∀ (t : I) (ht : 0 < t) z, k (i ⟨t * 1, mul_pos ht (zero_lt_one : (0 : I) < 1)⟩ z) =
      ((b.an (raySegment_end (cut d t ht))) z).val)
    (long : Pinch D₀.old (C' lastPt).old
      (Necks.assemble fun e => (m₀ e).place D₀.affine)
      (Necks.assemble fun e => (n lastPt e).cylinder.place (C' lastPt).affine)
      (placedNodes m₀ D₀.affine) waistTime)
    {OC OJ N : Type} [TopologicalSpace OC] [TopologicalSpace OJ]
    [DecidableEq N] [Fintype N] {iC : C(OC, O)} {iJ : C(OJ, O)} {join : E → Prop}
    {pt : Y.pt (D.seat (D.loc (d.lift 1)))}
    (loops : Loops N (C' lastPt).old
      (Necks.assemble fun e => (n lastPt e).cylinder.place (C' lastPt).affine)
      waistTime iC iJ join pt)
    {basis : Basis (E ⊕ N ⊕ E) ℚ (cohom ℚ (Y.pt (D.seat (D.loc (d.lift 1)))) 1)}
    (descent : Loops.Descent long.f basis)
    (dual : ∀ i l, loopValue (loops.based i) (descent.d l) = if l = i then 1 else 0) :
    ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
      Nonempty (RadialSweep a b (cut d t ht) t d long.f) := by
  refine segment_sweeps hd a b d P hV hj base T y hy w hw reg ho D₀ m₀ i C' n inc ?_
    long loops descent dual
  intro t ht
  refine ⟨⟨fun q => k q.val.1, k.continuous.comp continuous_subtype_val.fst⟩,
    fun q => proj (t * q.val.2) q.val.1 ?_, fun z _ => h₁ t ht z, fun z _ => h₀ z⟩
  rw [q.property]
  simp [rayParameter, mul_assoc, mul_left_comm]

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
