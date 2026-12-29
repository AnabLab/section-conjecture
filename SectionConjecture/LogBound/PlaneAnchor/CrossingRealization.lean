import SectionConjecture.LogBound.PlaneAnchor.ChooseCrossings
import SectionConjecture.LogBound.PlaneAnchor.PeriodLegs

/-!
# Reading passages through a nodal box on the smooth fibres

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Continue each
cut independently of the other cut and of the logarithmic sheet.
Reversal reflects both the order of the pieces and their clocks.
For two crossings sharing an auxiliary cut, glue the actual chains
at that point before applying the map to the complete curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry Filter Topology Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {J : Type} {Y : SchFT ℂ} {T : Type} [TopologicalSpace T]
    {X Y' P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}
    {f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)}

namespace Clock.Chain

variable {n : ℕ} {g : J → Fin n → ℝ → ℂ} (R : Chain (Y := Y) X Y' P Q A g)

/-- Visit the vertices in reverse order, with reversed velocity on each edge. -/
def reversed : Chain (Y := Y) X Y' P Q A (k := n) (fun j i t => -g j i.rev (1 - t)) where
  vertex i := R.vertex i.rev
  edge i := (R.edge i.rev).symm.cast (congrArg R.vertex (Fin.rev_castSucc i))
    (congrArg R.vertex (Fin.rev_succ i))
  xy i t := R.xy i.rev (1 - t)
  coords i t := R.coords i.rev (unitInterval.symm t)
  analytic i t ht := (R.analytic i.rev (1 - t)
    ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).comp (f := fun u : ℝ => 1 - u) (by fun_prop)
  read j i := (R.read j i.rev).reverse

/-- The reflected chain has the negative reading on every cocycle. -/
theorem reading_reversed (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T))
    {h : (cochain ℚ T).E 1} (hh : (cochain ℚ T).Cycle h) :
    R.reversed.reading f h = -R.reading f h := by
  unfold reading
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  exact pathEval_symm hh ((R.edge i.rev).map f.continuous)

end Clock.Chain

namespace PeriodBlock.Leg

variable {U Z : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {p y : U} {w : U → ℂ} {q : Z} {τ : ℂ}
    {D E : PeriodBlock J p w q}
    {a b c : Y.pt (Sp.pt (RingHom.id ℂ))} {s t u : T} {l : Path s t} {m : Path t u}

/-- The block for the reflected clock realizes the return along the same leg. -/
def reverse (L : D.Leg (Y := Y) y τ X Y' P Q A f a b l) :
    D.reverse.Leg (Y := Y) y τ X Y' P Q A f b a l.symm where
  chain := L.chain.reversed
  start := by
    change L.chain.vertex (Fin.rev (0 : Fin (D.size + 1))) = _
    rw [Fin.rev_zero, L.stop]
  stop := by
    change L.chain.vertex (Fin.rev (Fin.last D.size)) = _
    rw [Fin.rev_last, L.start]
  read h hh := (L.chain.reading_reversed f hh).trans
    ((congrArg Neg.neg (L.read h hh)).trans (pathEval_symm hh l).symm)

/-- The open-chain version of `PeriodBlock.realizes_pack`. The outer
endpoints are retained so the result can itself enter a longer chain. -/
theorem of_blocks {n : ℕ} (D : Fin n → PeriodBlock J p w q)
    (B : Fin n → Clock.Block (Y := Y) X Y' P Q A)
    (v : Fin (n + 1) → Y.pt (Sp.pt (RingHom.id ℂ)))
    (h : ∀ i, (D i).Matches y τ (B i))
    (hs : ∀ i, (B i).start = v i.castSucc) (ht : ∀ i, (B i).stop = v i.succ)
    (hr : ∀ h : (cochain ℚ T).E 1, (cochain ℚ T).Cycle h →
      (∑ i, (B i).chain.reading f h) = pathEval l h) :
    Nonempty ((PeriodBlock.pack D).Leg (Y := Y) y τ X Y' P Q A f (v 0) (v (Fin.last n)) l) := by
  unfold PeriodBlock.Matches at h
  choose R hR using h
  have hb : B = fun i => ⟨(D i).size, (D i).forms y τ, R i⟩ := funext hR
  rw [hb] at hs ht hr
  let k := fun i => (D i).size
  let e := Clock.Block.numbering k
  obtain ⟨a, ha, hb', hv⟩ := (Clock.arc_numbering k).choose_spec.2 _ v
    (fun i => (R i).vertex) hs ht
  have edge (j : Fin (∑ i, k i)) :
      a j.castSucc = (R (e.symm j).1).vertex (e.symm j).2.castSucc ∧
      a j.succ = (R (e.symm j).1).vertex (e.symm j).2.succ := by
    obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    exact hv i r
  refine ⟨⟨Clock.Chain.flatten (Y := Y) (m := k) (fun i => (D i).forms y τ) R
    e.symm a (fun j => (edge j).1) (fun j => (edge j).2), ha, hb', ?_⟩⟩
  intro c hc
  exact (Clock.Chain.reading_flatten (Y := Y) (m := k) (fun i => (D i).forms y τ) R
    e.symm a (fun j => (edge j).1) (fun j => (edge j).2) f c).trans (hr c hc)

/-- Concatenating two legs uses their common affine endpoint. -/
theorem pair (L : D.Leg (Y := Y) y τ X Y' P Q A f a b l)
    (K : E.Leg (Y := Y) y τ X Y' P Q A f b c m) :
    Nonempty ((PeriodBlock.pack ![D, E]).Leg (Y := Y) y τ X Y' P Q A f a c (l.trans m)) := by
  refine of_blocks (Y := Y) (y := y) (τ := τ) (f := f) (l := l.trans m)
    ![D, E] ![L.block, K.block] ![a, b, c] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact L.matches_block
    · exact K.matches_block
  · intro i
    fin_cases i
    · exact L.start
    · exact K.start
  · intro i
    fin_cases i
    · exact L.stop
    · exact K.stop
  · intro h hh
    rw [Fin.sum_univ_two, pathEval_trans hh]
    exact congrArg₂ (· + ·) (L.read h hh) (K.read h hh)

end PeriodBlock.Leg

namespace Node

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C : Chart S G} {F : Pencil S G} {p : S} {r : ℝ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {V : Set (ℂ × ℂ)}
    {y : S × G × ℂ} {τ : ℂ}

namespace Chart

/-- Continue either axis cut in the plane. The zero denominator contributes
zero, so the nonzero coordinate on the chosen axis stays fixed. -/
def moveCut (C : Chart S G) (x : ℂ × ℂ) (y : S × G × ℂ) : ℂ × ℂ :=
  C.xy (y, x.1 + y.2.2 * C.h y / x.2, x.2 + y.2.2 * C.h y / x.1)

omit [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G] in
/-- The central cut has the prescribed coordinates. -/
theorem moveCut_zero (C : Chart S G) (x : ℂ × ℂ) (p : S) (g : G) :
    C.moveCut x (p, g, 0) = C.xy ((p, g, 0), x) := by
  simp [moveCut]

/-- The continued cut is an analytic vertex for either adjacent exterior chain. -/
theorem analyticAt_moveCut (hh : AnalyticAt ℂ C.h (p, 0, 0))
    (W : C.Window F (p, 0, 0) r) {x : ℂ × ℂ} (hx : AxisCut r x) :
    AnalyticAt ℂ (C.moveCut x) (p, 0, 0) := by
  have h : AnalyticAt ℂ (fun y : S × G × ℂ => y.2.2 * C.h y) (p, 0, 0) :=
    (analyticAt_snd.comp analyticAt_snd).mul hh
  exact (W.inverse x hx.2.2.le).comp_of_eq
    (f := fun y => (y, x.1 + y.2.2 * C.h y / x.2, x.2 + y.2.2 * C.h y / x.1))
    (analyticAt_id.prod ((analyticAt_const.add (h.div_const (c := x.2))).prod
      (analyticAt_const.add (h.div_const (c := x.1))))) (by simp)

/-- The vertex belongs to the fibre even at time zero. -/
theorem moveCut_mem (hh : AnalyticAt ℂ C.h (p, 0, 0))
    (W : ∀ᶠ y in 𝓝 (p, (0 : G), (0 : ℂ)), C.Window F y r)
    {x : ℂ × ℂ} (hx : AxisCut r x) :
    ∀ᶠ y in 𝓝 (p, (0 : G), (0 : ℂ)), C.moveCut x y ∈ F.fibre y := by
  let z := fun y : S × G × ℂ => (x.1 + y.2.2 * C.h y / x.2, x.2 + y.2.2 * C.h y / x.1)
  have ht : ContinuousAt z (p, 0, 0) := by
    have := hh.continuousAt
    unfold z
    fun_prop
  have small : ‖z (p, 0, 0)‖ < r := by simpa [z] using hx.2.2
  filter_upwards [W, ht.norm.eventually (gt_mem_nhds small)] with y hy hs
  change F.equation (y, C.xy (y, z y)) = 0
  rw [hy.equation _ (le_of_lt hs), sub_eq_zero]
  rcases mul_eq_zero.mp hx.1 with hu | hv
  · have hv : x.2 ≠ 0 := fun h => hx.2.1 (Prod.ext hu h)
    simp [z, hu, div_mul_cancel₀ _ hv]
  · have hu : x.1 ≠ 0 := fun h => hx.2.1 (Prod.ext h hv)
    simp [z, hv, mul_div_cancel₀ _ hu]

end Chart

local notation "Piece" => PeriodBlock J (0 : ℂ) id (0 : ℂ)

namespace CrossingChain

/-- A path inside the plane neighbourhood with both ends prescribed.
All projections and all marked cocycles use this same path. -/
structure Passage (C : Chart S G) (F : Pencil S G)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (V : Set (ℂ × ℂ))
    (y : S × G × ℂ) (τ : ℂ) (x z : ℂ × ℂ) (D : Piece)
    {a b : F.fibre y} (q : Path a b) : Prop where
  start : a.val = C.moveCut x y
  stop : b.val = C.moveCut z y
  inside : ∀ t, (q t).val ∈ V
  leg : ∀ (Y : SchFT ℂ) (X Y' P Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤))
    (k : C(F.fibre y, Y.pt (Sp.pt (RingHom.id ℂ)))),
    AffineEvaluation (Y := Y) F y B k X Y' P Q A →
    ∀ (T : Type) [TopologicalSpace T] (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)),
      Nonempty (D.Leg (Y := Y) y.2.2 τ X Y' P Q A f (k a) (k b)
        ((q.map k.continuous).map f.continuous))

namespace Passage

variable {x z d : ℂ × ℂ} {D E : PeriodBlock J (0 : ℂ) id (0 : ℂ)}
    {a b e : F.fibre y} {q : Path a b} {l : Path b e}

/-- Reverse the path before projecting to the complete fibre. -/
theorem back (L : Passage C F B V y τ x z D q) :
    Passage C F B V y τ z x D.reverse q.symm := by
  refine ⟨L.stop, L.start, fun t => L.inside (unitInterval.symm t), ?_⟩
  intro Y X Y' P Q A k H T _ f
  obtain ⟨R⟩ := L.leg Y X Y' P Q A k H T f
  exact ⟨R.reverse⟩

/-- The joined leg stays in the box and reads the concatenated path. -/
theorem pair (L : Passage C F B V y τ x z D q) (K : Passage C F B V y τ z d E l) :
    Passage C F B V y τ x d (PeriodBlock.pack ![D, E]) (q.trans l) := by
  refine ⟨L.start, K.stop, ?_, ?_⟩
  · intro t
    have h : (q.trans l) t ∈ range q ∪ range l := by
      rw [← Path.trans_range]
      exact mem_range_self t
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      exact L.inside s
    · rw [← hs]
      exact K.inside s
  · intro Y X Y' P Q A k H T _ f
    obtain ⟨R⟩ := L.leg Y X Y' P Q A k H T f
    obtain ⟨S⟩ := K.leg Y X Y' P Q A k H T f
    rw [Path.map_trans, Path.map_trans]
    exact R.pair S

/-- The two endpoints depend only on their respective cuts. In particular
they are independent of the crossing used to reach the common vertex. -/
theorem through {u v c t : ℂ} (R : Reading C p 0 B u v c)
    (L : R.Realization F (p, 0, t) τ) (W : C.Box F (p, 0, t) V r)
    (hu : ‖u‖ < r) (hv : ‖v‖ < r) :
    Passage C F B V (p, 0, t) τ (u, 0) (0, v)
      (R.crossingBlock R (fun _ => rfl)).timeSlice L.cylinder.through := by
  obtain ⟨eu, ev⟩ := R.cuts
  constructor
  · have h := L.cylinder.through_val 0
    rw [Path.source] at h
    have e : v * (t * (C.h (p, 0, t) / (u * v))) = t * C.h (p, 0, t) / u := by
      field_simp
    exact h.trans (by simp [traverse, Chart.moveCut, L.scale, e])
  · have h := L.cylinder.through_val 1
    rw [Path.target] at h
    have e : u * (t * (C.h (p, 0, t) / (u * v))) = t * C.h (p, 0, t) / v := by
      field_simp
    exact h.trans (by simp [traverse, Chart.moveCut, L.scale, e])
  · intro t
    exact W.subset hu.le hv.le (L.cylinder.mem (t, 1))
  · intro Y X Y' P Q A k H T _ f
    let N := L.through_piece H W.toWindow hu.le hv.le
    refine ⟨⟨N.forward.chain, rfl, rfl, ?_⟩⟩
    intro h _
    exact Clock.Chain.reading_single (Y := Y) (L.cylinder.through.map k.continuous)
      N.coords N.analytic N.read f (c := h)

end Passage

/-- Every chain has an edge, also after a reversal or a detour. -/
theorem size_pos {x z : ℂ × ℂ} {D : Piece} (h : CrossingChain C p B r x z D) :
    0 < D.size := by
  induction h with
  | cross => exact Nat.zero_lt_one
  | back _ ih => exact ih
  | @via _ _ _ D E _ _ ih _ => exact PeriodBlock.pack_pos ![D, E.reverse] 0 ih

/-- Choose the smooth path on each sheet before choosing any realization
of the ambient fibre or evaluating any cohomology class. -/
theorem realize [Fintype J] {x z : ℂ × ℂ} {D : Piece} (h : CrossingChain C p B r x z D)
    (box : ∀ᶠ y in 𝓝 (p, (0 : G), (0 : ℂ)), C.Box F y V r) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ τ : ℂ, Complex.exp (spin * τ) = t →
      ∃ (a b : F.fibre (p, 0, t)) (q : Path a b), Passage C F B V (p, 0, t) τ x z D q := by
  induction h with
  | cross R hu hv =>
    have ht : Tendsto (fun t : ℂ => (p, (0 : G), t)) (𝓝 0) (𝓝 (p, 0, 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
    filter_upwards [ht.eventually box, ht.eventually (R.realize box hu.le hv.le)] with t W h
    intro τ hτ
    obtain ⟨L⟩ := h.2.2 τ hτ
    exact ⟨_, _, _, Passage.through R L W hu hv⟩
  | back _ ih =>
    filter_upwards [ih] with t h
    intro τ hτ
    obtain ⟨_, _, _, L⟩ := h τ hτ
    exact ⟨_, _, _, L.back⟩
  | via _ _ ih ik =>
    filter_upwards [ih, ik] with t h k
    intro τ hτ
    obtain ⟨a, b, q, L⟩ := h τ hτ
    obtain ⟨d, e, l, K⟩ := k τ hτ
    have eq : e = b := Subtype.ext (K.stop.trans L.stop.symm)
    subst e
    exact ⟨_, _, _, L.pair K.back⟩

end CrossingChain

end Node
end SectionConjecture.LogBound.PlaneAnchor
