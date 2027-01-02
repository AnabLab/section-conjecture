import SectionConjecture.LogBound.PlaneAnchor.MeasureReturn
import SectionConjecture.LogBound.PlaneAnchor.JoinTrack

/-!
# An affine loop with a common range of sweeps

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The normalized
coordinates of a finite trace define a closed path in the central affine
fibre, with exactly the prescribed projective representatives. Both
ends use the same moving vertex, regardless of the type of closing arc.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open Node Node.TraceCharts

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {F : Node.Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ}
    {T : TraceCharts F p a B w P Q}

local notation "fibre₀" => (F.fibre (p, (0 : G), (0 : ℂ)))

namespace Node.TraceCharts

/-- The moving endpoint chosen at a point of the central fibre. -/
def endAt (T : TraceCharts F p a B w P Q) (x : fibre₀) : Arc.Endpoint F p 0 :=
  T.ends.vertex x.val ((F.equation_face p 0 _).symm.trans x.property)

/-- Lift a subdivided real interval to a path with assigned endpoints.
The original evaluation clock and the cut choices are retained. -/
theorem Subdivision.lift {xy : ℝ → Fin 2 → ℂ}
    {h : ∀ t : unitInterval, F.central (p, (xy t 0, xy t 1)) = 0}
    (D : T.Subdivision xy h) (hc : ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (Set.Icc 0 1))
    (x y : fibre₀) (hx : x.val = (xy 0 0, xy 0 1)) (hy : y.val = (xy 1 0, xy 1 1)) :
    ∃ q : Path x y, (∀ t, (q t).val = coords xy t) ∧
      T.Admits (fun t => (q t).val) (T.endAt x) (T.endAt y) D.block := by
  have cont : Continuous (coords xy) :=
    hc.continuousOn.comp_continuous continuous_subtype_val (fun t => t.property)
  let q : Path x y := {
    toFun := fun t => ⟨coords xy t, (F.equation_face p 0 _).trans (h t)⟩
    continuous_toFun := cont.subtype_mk _
    source' := Subtype.ext hx.symm
    target' := Subtype.ext hy.symm }
  have atEnd (z : fibre₀) (s : unitInterval) (hz : z.val = coords xy s) :
      T.endAt z = T.ends.vertex _ (h s) := by
    have eq : (⟨z.val, (F.equation_face p 0 _).symm.trans z.property⟩ :
        {u : ℂ × ℂ // F.central (p,u) = 0}) = ⟨coords xy s, h s⟩ := Subtype.ext hz
    exact congrArg (fun v : {u : ℂ × ℂ // F.central (p,u) = 0} =>
      T.ends.vertex v.val v.property) eq
  refine ⟨q, fun _ => rfl, ?_⟩
  rw [atEnd x 0 hx, atEnd y 1 hy]
  exact D.admits

end Node.TraceCharts

namespace Relative.IncidenceSpread.Return

variable {H : Hall} {I : Relative.IncidenceSpread H} {s : H.Mark}
    {view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ}
    {R : I.Return s view} {z : I.Z.pt (H.seat (H.loc s))} {δ : Path z z}
    {E : PeriodBlock J (0 : ℂ) id (0 : ℂ)}

set_option maxHeartbeats 400000 in
/-- Recover a closed affine path representing exactly the original
finite trace and a common vertex for all the moving loops. -/
theorem Subdivided.loop (H : R.Subdivided δ T E)
    (smooth : ContDiffOn ℝ 1 (fun t => (R.xy t 0, R.xy t 1)) (Set.Icc 0 1)) :
    0 < E.size ∧ ∃ (x : fibre₀) (g : Path x x),
      (∀ t, PSpace.Rep (view (δ t)) ![(g t).val.2, 1, (g t).val.1]) ∧
      T.Admits (fun t => (g t).val) (T.endAt x) (T.endAt x) E := by
  obtain ⟨h, D, closed⟩ := H
  let x : fibre₀ := ⟨_, (F.equation_face p 0 _).trans (h 0)⟩
  rcases closed with ⟨e, eq, rfl⟩ | ⟨y, u, v, f, hl, L, eu, hc, ev, rfl, start, stop, rfl⟩
  · have close : x.val = (R.xy 1 0, R.xy 1 1) :=
      congrArg (fun z : Fin 2 → ℂ => (z 0, z 1)) eq.symm
    obtain ⟨g, hg, tracks⟩ := D.lift smooth x x rfl close
    refine ⟨D.positive, x, g, fun t => ?_, tracks⟩
    rw [hg, e]
    exact R.affine t
  · let y' : fibre₀ := ⟨_, (F.equation_face p 0 _).trans (h 1)⟩
    obtain ⟨q, hq, track⟩ := D.lift smooth x y' rfl rfl
    have beginLine : y'.val = (f 0, 0) := congrArg (fun z : Fin 2 → ℂ => (z 0, z 1)) start
    have endLine : x.val = (f 1, 0) := congrArg (fun z : Fin 2 → ℂ => (z 0, z 1)) stop
    obtain ⟨b, hb, closing⟩ := L.lift (hc.prodMk contDiffOn_const) y' x beginLine endLine
    refine ⟨PeriodBlock.pack_pos ![D.block, L.block] 0 D.positive, x, q.trans b,
      fun t => ?_, Admits.pair q b track closing⟩
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [hq, eu]
      exact R.affine _
    · rw [hb]
      exact ev _

end Relative.IncidenceSpread.Return

end SectionConjecture.LogBound.PlaneAnchor
