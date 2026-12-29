import SectionConjecture.LogBound.PlaneAnchor.PencilCrossings
import SectionConjecture.LogBound.PlaneAnchor.ArcOrigin
import SectionConjecture.LogBound.PlaneAnchor.CrossingRealization

/-!
# Common moving endpoints of the subdivision

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Shrink the open
domains used for subdivision to disjoint neighbourhoods of the nodes.
A point of the central curve in such a neighbourhood uses the prescribed
continuation of its axis cut. Elsewhere it uses an ordinary disc.
This rule depends only on the point, so it applies to the closing arc too.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.CrossingSite

open MvPolynomial Set Topology Filter

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {o : ℂ × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ}

/-- The chosen moving point coincides with the original point except
at the node, where it moves to the auxiliary cut. -/
theorem continuation (M : CrossingSite F p o B w P Q)
    (z : ℂ × ℂ) (hz : z ∈ M.localData.O) (he : F.central (p,z) = 0) :
    ∃ e : Arc.Endpoint F p 0,
      e.moving = M.chart.moveCut (M.localData.cut M.aux z) ∧
      (z ≠ o → e.moving (p,0,0) = z) := by
  let x := M.localData.cut M.aux z
  have hx : AxisCut M.localData.r x := by
    by_cases h : z = o
    · simpa [x, Chart.Crossings.cut, h, M.localData.centre] using M.cut
    · simpa [x, Chart.Crossings.cut, h] using M.localData.axes z hz he h
  have windows := M.localData.box.mono (fun _ h => h.toWindow)
  have hA := Chart.analyticAt_moveCut M.valid.unit windows.self_of_nhds hx
  have hF := Chart.moveCut_mem M.valid.unit windows hx
  refine ⟨⟨M.chart.moveCut x, M.chart.moveCut x, hA, hA, hF, hF, ?_⟩, rfl, ?_⟩
  · filter_upwards [M.localData.face x hx.2.2] with t ht
    exact (M.chart.moveCut_zero x t.1 t.2).trans
      (ht.trans (M.chart.moveCut_zero x t.1 0).symm)
  · intro h
    change M.chart.moveCut x (p, 0, 0) = z
    rw [Chart.moveCut_zero]
    simpa only [x, Chart.Crossings.cut, h, and_false, ↓reduceIte] using
      M.localData.inverse z hz

variable (M : ∀ i, CrossingSite F p (a i) B w P Q)

/-- These neighbourhoods are used only to decide which chart to take
for each piece. The whole crossing can use the original box. -/
def core (i : ι) : Set (ℂ × ℂ) :=
  (M i).localData.O ∩ ⋂ j : {j : ι // j ≠ i}, {z | dist z (a i) < dist z (a j)}

theorem core_open [Finite ι] (i : ι) : IsOpen (core M i) :=
  (M i).localData.isOpen.inter (isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) (by fun_prop))

theorem core_centre (inj : Function.Injective a) (i : ι) : a i ∈ core M i := by
  refine ⟨(M i).localData.centre, mem_iInter.mpr fun j => ?_⟩
  change dist (a i) (a i) < dist (a i) (a j)
  rw [dist_self]
  exact dist_pos.mpr (fun h => j.property (inj h.symm))

theorem core_unique {i j : ι} {z : ℂ × ℂ} (hi : z ∈ core M i) (hj : z ∈ core M j) :
    i = j := by
  by_contra h
  have lt : dist z (a i) < dist z (a j) := mem_iInter.mp hi.2 ⟨j, Ne.symm h⟩
  exact lt_asymm lt (mem_iInter.mp hj.2 ⟨i, h⟩)

/-- Vertex data for a whole closed trace. Every visitor to a particular
point takes the same moving section, including the first and last visitor. -/
structure Vertices (M : ∀ i, CrossingSite F p (a i) B w P Q) where
  vertex : ∀ z, F.central (p,z) = 0 → Arc.Endpoint F p 0
  regular : ∀ z h, z ∉ range a → (vertex z h).moving (p,0,0) = z
  axis : ∀ i z h, z ∈ core M i →
    (vertex z h).moving = (M i).chart.moveCut ((M i).localData.cut (M i).aux z)

/-- Away from the chosen cores the original point is regular and the
implicit function theorem supplies its moving section. -/
theorem vertices [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    (inj : Function.Injective a)
    (hn : ∀ z, F.central (p,z) = 0 → z ∉ range a →
      fderiv ℂ (fun x => F.central (p,x)) z ≠ 0)
    (hf : ∀ z, AnalyticAt ℂ F.equation ((p,0,0), z)) :
    Nonempty (Vertices M) := by
  classical
  have exists_endpoint (z : ℂ × ℂ) (h : F.central (p,z) = 0) :
      ∃ e : Arc.Endpoint F p 0,
        (z ∉ range a → e.moving (p,0,0) = z) ∧
        ∀ i, z ∈ core M i →
          e.moving = (M i).chart.moveCut ((M i).localData.cut (M i).aux z) := by
    by_cases hc : ∃ i, z ∈ core M i
    · obtain ⟨i, hi⟩ := hc
      obtain ⟨e, eq, reg⟩ := (M i).continuation z hi.1 h
      refine ⟨e, fun n => reg (fun t => n ⟨i,t.symm⟩), fun j hj => ?_⟩
      rwa [core_unique M hj hi]
    · have n : z ∉ range a := by
        rintro ⟨i, rfl⟩
        exact hc ⟨i, core_centre M inj i⟩
      obtain ⟨e, eq, _⟩ := Arc.arc_origin h (hn z h n) (hf z) (hf z)
      exact ⟨e, fun _ => eq, fun i hi => (hc ⟨i, hi⟩).elim⟩
  choose e reg axis using exists_endpoint
  exact ⟨⟨e, reg, fun i z h => axis z h i⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.CrossingSite
