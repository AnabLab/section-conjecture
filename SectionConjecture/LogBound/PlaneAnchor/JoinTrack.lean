import SectionConjecture.LogBound.PlaneAnchor.UniformTrack

/-!
# Attaching the finite closing segment to a sweep

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Concatenate in
the actual affine fibre. Both subdivisions use the same continuation
at the common end, including when it is a node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open AlgebraicGeometry Filter Topology Set MvPolynomial
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ}

variable {D E : PeriodBlock J (0 : ℂ) id (0 : ℂ)}

omit [Fintype J] in
/-- The resulting analytic clock visits the two component clocks in order. -/
theorem ReadsBlock.pair {t τ : ℂ} {x y z : F.fibre (p,0,t)}
    {q : Path x y} {u : Path y z}
    (h : ReadsBlock F p B D t τ q) (k : ReadsBlock F p B E t τ u) :
    ReadsBlock F p B (PeriodBlock.pack ![D,E]) t τ (q.trans u) := by
  intro Y X Y' P Q A f aff Z _ j
  obtain ⟨L⟩ := h Y X Y' P Q A f aff Z j
  obtain ⟨K⟩ := k Y X Y' P Q A f aff Z j
  rw [Path.map_trans, Path.map_trans]
  exact L.pair K

namespace TraceCharts

variable {T : TraceCharts F p a B w P Q}
    {l m r : Arc.Endpoint F p 0} {time logTime : I → ℂ}
    {raw raw' : ℂ → ℂ → I → ℂ × ℂ}
    {x y z : F.fibre (p,0,0)}

namespace Track

/-- View a geometric track at a specified time without changing its parameter. -/
theorem on_fibre {γ : I → ℂ × ℂ} (L : T.Track γ l m D time logTime raw)
    (i : I) {t : ℂ} (h : time i = t) :
    ∃ (a b : F.fibre (p,0,t)) (q : Path a b), ∀ s, (q s).val = L.path i s := by
  subst t
  have u := L.fibre i 0
  have v := L.fibre i 1
  rw [Path.source] at u
  rw [Path.target] at v
  let a : F.fibre (p,0,time i) := ⟨_,u⟩
  let b : F.fibre (p,0,time i) := ⟨_,v⟩
  exact ⟨a, b, L.lift i (x := a) (y := b) rfl rfl, fun _ => rfl⟩

private theorem pair_val {X : Set (ℂ × ℂ)} {u v w : X} {α β ρ : ℂ × ℂ}
    {f : Path u v} {g : Path v w} {q : Path α β} {l : Path β ρ}
    (h : ∀ s, (f s).val = q s) (k : ∀ s, (g s).val = l s) (s : I) :
    ((f.trans g) s).val = (q.trans l) s := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h _
  · exact k _

set_option maxHeartbeats 400000 in
/-- At the joining point the two local cochain corrections agree.
Only the corrections at the outer vertices remain. -/
theorem compare_pair (u : Path x y) (v : Path y z)
    (L : T.Track (fun s => (u s).val) l m D time logTime raw)
    (K : T.Track (fun s => (v s).val) m r E time logTime raw')
    (zero : time 0 = 0) {x' y' x'' y'' : F.fibre (p,0,0)}
    (q : Path x' y') (old : Path x'' y'')
    (hq : ∀ s, (q s).val = ((L.path 0).trans (K.path 0)) s)
    (ho : ∀ s, (old s).val = ((u.trans v) s).val)
    {c : (cochain ℚ (F.fibre (p,0,0))).E 1} (hc : (cochain ℚ _).Cycle c)
    (R : T.Primitives (ContinuousMap.id _) c) :
    pathEval q c = pathEval old c +
      (R.correction ((u.trans v) 1).val - R.correction ((u.trans v) 0).val) := by
  obtain ⟨a, b, f, hf⟩ := L.on_fibre 0 zero
  obtain ⟨d, e, g, hg⟩ := K.on_fibre 0 zero
  have eq : b = d := Subtype.ext (by simpa using
    ((hf 1).trans ((L.path 0).target.trans ((K.path 0).source.symm.trans (hg 0).symm))))
  subst d
  have step : ∀ s, q s = (f.trans g) s :=
    fun s => Subtype.ext ((hq s).trans (pair_val hf hg s).symm)
  have init : ∀ s, old s = (u.trans v) s := fun s => Subtype.ext (ho s)
  rw [pathEval_congr step, pathEval_congr init, pathEval_trans hc, pathEval_trans hc,
    L.compare zero f u hf (fun _ => rfl) hc R, K.compare zero g v hg (fun _ => rfl) hc R]
  simp only [Path.source, Path.target]
  abel

/-- A continuous family on the joined path with the concatenated raw
representative on every logarithmic sheet. -/
def pair (u : Path x y) (v : Path y z)
    (L : T.Track (fun s => (u s).val) l m D time logTime raw)
    (K : T.Track (fun s => (v s).val) m r E time logTime raw') :
    T.Track (fun s => ((u.trans v) s).val) l r (PeriodBlock.pack ![D,E]) time logTime
      (fun t τ => CrossingChain.paste (raw t τ) (raw' t τ)) where
  path i := (L.path i).trans (K.path i)
  cont := Path.trans_continuous_family L.path L.cont K.path K.cont
  fibre i s := by
    have h : ((L.path i).trans (K.path i)) s ∈ range (L.path i) ∪ range (K.path i) := by
      rw [← Path.trans_range]
      exact mem_range_self s
    rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [← ht]
      exact L.fibre i t
    · rw [← ht]
      exact K.fibre i t
  reads i hi := by
    obtain ⟨a, b, q, read, hq, q₀, hom, eq⟩ := L.reads i hi
    obtain ⟨d, e, f, leg, hf, f₀, hom', eq'⟩ := K.reads i hi
    have same : b = d := Subtype.ext (by simpa using
      ((hq 1).trans ((L.path i).target.trans ((K.path i).source.symm.trans (hf 0).symm))))
    subst d
    refine ⟨a, e, q.trans f, read.pair leg, pair_val hq hf, q₀.trans f₀, hom.hcomp hom', ?_⟩
    intro s
    rw [Path.trans_apply]
    unfold CrossingChain.paste
    split_ifs
    · exact eq _
    · exact eq' _
  compare := by
    intro zero _ _ _ _ q old hq ho c hc R
    exact compare_pair u v L K zero q old hq ho hc R

end Track

/-- Intersect the two time domains once, before taking the radius. -/
theorem Admits.pair (u : Path x y) (v : Path y z)
    (L : T.Admits (fun s => (u s).val) l m D) (K : T.Admits (fun s => (v s).val) m r E) :
    T.Admits (fun s => ((u.trans v) s).val) l r (PeriodBlock.pack ![D,E]) := by
  obtain ⟨U, raw, hU, left⟩ := L
  obtain ⟨V, raw', hV, right⟩ := K
  refine ⟨U ∩ V, fun t τ => CrossingChain.paste (raw t τ) (raw' t τ),
    inter_mem hU hV, ?_⟩
  intro time logTime params ht
  obtain ⟨L⟩ := left params (fun i => (ht i).1)
  obtain ⟨K⟩ := right params (fun i => (ht i).2)
  exact ⟨Track.pair u v L K⟩

end TraceCharts

end SectionConjecture.LogBound.PlaneAnchor.Node
