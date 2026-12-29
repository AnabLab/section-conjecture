import SectionConjecture.LogBound.PlaneAnchor.ExteriorChoice
import SectionConjecture.LogBound.PlaneAnchor.DiscClock
import SectionConjecture.LogBound.PlaneAnchor.PeriodLegs

/-!
# Moving the regular legs of the finite return

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Join the prescribed
moving vertices by their analytic chords in the same discs used to read
the finite parts. The resulting path varies continuously through time
zero. At zero the original arc and the concatenated chords give the same
evaluation on every closed cochain of the central affine curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open AlgebraicGeometry Filter Topology Set
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

/-- Evaluate a finite chain in the order of its vertices. -/
theorem pathEval_concat {X R : Type} [TopologicalSpace X] [AddCommGroup R] {n : ℕ}
    (v : Fin (n + 1) → X) (e : ∀ j : Fin n, Path (v j.castSucc) (v j.succ))
    {c : (cochain R X).E 1} (hc : (cochain R X).Cycle c) :
    pathEval (Path.concat v e) c = ∑ j, pathEval (e j) c := by
  induction n with
  | zero => simp [pathEval_refl hc]
  | succ n ih =>
    erw [Path.concat_succ, pathEval_trans hc, Fin.sum_univ_castSucc]
    exact congrArg (· + pathEval (e (Fin.last n)) c)
      (ih (v ∘ Fin.castSucc) (fun j => e j.castSucc))

/-- Concatenate paths in different fibres before projecting them to
the common ambient space. -/
theorem continuous_concat {X : I → Type} [∀ i, TopologicalSpace (X i)]
    {Y : Type} [TopologicalSpace Y] {n : ℕ} (f : ∀ i, C(X i, Y))
    (v : ∀ i, Fin (n + 1) → X i)
    (e : ∀ i, ∀ j : Fin n, Path (v i j.castSucc) (v i j.succ))
    (start : Continuous (fun i => f i (v i 0)))
    (edge : ∀ j, Continuous (fun z : I × I => f z.1 (e z.1 j z.2))) :
    Continuous (fun z : I × I => f z.1 (Path.concat (v z.1) (e z.1) z.2)) := by
  induction n with
  | zero =>
    simp only [Path.concat_zero]
    exact start.comp continuous_fst
  | succ n ih =>
    let u := fun i => v i ∘ Fin.castSucc
    let d := fun i (j : Fin n) => e i j.castSucc
    have h := ih u d start (fun j => edge j.castSucc)
    change Continuous (fun z : I × I =>
      ((Path.concat (v z.1) (e z.1)).map (f z.1).continuous) z.2)
    have cont := Path.trans_continuous_family
      (fun i => (Path.concat (u i) (d i)).map (f i).continuous) h
      (fun i => (e i (Fin.last n)).map (f i).continuous) (edge _)
    refine cont.congr ?_
    intro z
    erw [Path.concat_succ, Path.map_trans]
    rfl

namespace ExteriorChain

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {γ : I → ℂ × ℂ} {a b : Endpoint F p 0} (L : ExteriorChain F p B γ a b)

local notation "base₀" => (p, (0 : G), (0 : ℂ))

/-- These are the vertices of the primitive calculation, including the
prescribed sections at the two ends. -/
def sections := L.chain.first a.moving b.moving

/-- All the open conditions needed for the simultaneous construction
of the geometric path and the measured chain on a single fibre. -/
structure Valid (t : ℂ) : Prop where
  inside : L.chain.Inside (p, 0, t) (fun j => L.sections j (p, 0, t))
  fibre : ∀ j, F.equation ((p, 0, t), L.sections j (p, 0, t)) = 0
  analytic : ∀ j, AnalyticAt ℂ (L.sections j) (p, 0, t)

/-- One neighbourhood of zero works for the whole chain. -/
theorem eventually_valid : ∀ᶠ t in 𝓝 (0 : ℂ), L.Valid t := by
  have h : Tendsto (fun t : ℂ => (p, (0 : G), t)) (𝓝 0) (𝓝 base₀) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  have hv : L.chain.Vertices base₀ L.sections := L.vertices.moving
  have ha : ∀ᶠ s in 𝓝 base₀, ∀ j, AnalyticAt ℂ (L.sections j) s :=
    eventually_all.mpr fun j => (hv.analytic j).eventually_analyticAt
  filter_upwards [h.eventually (L.chain.eventually_inside hv), h.eventually hv.fibre,
    h.eventually ha] with t hi hf hr
  exact ⟨hi, hf, hr⟩

variable {L} {t : ℂ}

/-- A path with the given affine endpoints and simultaneous readings
for every logarithmic lift, every affine evaluation and every projection. -/
structure Passage (L : ExteriorChain F p B γ a b) (t : ℂ)
    {x z : F.fibre (p, 0, t)} (q : Path x z) : Prop where
  start : x.val = a.moving (p, 0, t)
  stop : z.val = b.moving (p, 0, t)
  leg : ∀ (τ : ℂ) (Y : SchFT ℂ) (X Y' P Q : Γ(Y.X, ⊤)) (A : J → Γ(Y.X, ⊤))
    (k : C(F.fibre (p, 0, t), Y.pt (Sp.pt (RingHom.id ℂ)))),
    Node.AffineEvaluation (Y := Y) F (p, 0, t) B k X Y' P Q A →
    ∀ (T : Type) [TopologicalSpace T] (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)),
      Nonempty (L.block.Leg (Y := Y) t τ X Y' P Q A f (k x) (k z)
        ((q.map k.continuous).map f.continuous))

namespace Valid

variable (h : L.Valid t)

/-- The affine vertex itself, before taking the complete fibre. -/
def vertex (j : Fin (L.chain.n + 1)) : F.fibre (p, 0, t) :=
  ⟨L.sections j (p, 0, t), h.fibre j⟩

/-- The same projected segment as in the expansion of this piece. -/
def edge (j : Fin L.chain.n) : Path (h.vertex j.castSucc) (h.vertex j.succ) :=
  (L.chain.pair (L.chain.centre j)).left.window.chord
    (h.inside j).1 (h.inside j).2.1 (h.inside j).2.2

/-- The actual concatenation is independent of the logarithm. -/
def path : Path (h.vertex 0) (h.vertex (Fin.last L.chain.n)) :=
  Path.concat h.vertex h.edge

set_option maxHeartbeats 400000 in
/-- The projected path is read by exactly the density list of the time
slice. The marked numerator test is used only on this axis. -/
theorem passage : L.Passage t h.path := by
  refine ⟨congrFun (L.chain.first_ends a b).1 (p, 0, t),
    congrFun (L.chain.first_ends a b).2 (p, 0, t), ?_⟩
  intro τ Y X Y' P Q A k H T _ f
  let y := (p, (0 : G), t)
  have H' : Node.AffineEvaluation (Y := Y) F y (fixedNumerators p B) k X Y' P Q A :=
    ⟨H.cop, H.coords, H.first, H.second, H.numerator⟩
  let xy := fun (i : Fin L.chain.n) (s : ℝ) =>
    let M := L.chain.pair (L.chain.centre i)
    M.left.disc.xy (y, segmentCoord (M.proj (L.sections i.castSucc y))
      (M.proj (L.sections i.succ y)) s)
  have form (i : Fin L.chain.n) (s : I) : (h.edge i s).val = xy i s := rfl
  have piece := fun (i : Fin L.chain.n) =>
    (L.chain.pair (L.chain.centre i)).left.segment_piece H'
      (L.sections i.castSucc) (L.sections i.succ)
      (h.inside i).1 (h.inside i).2.1 (h.inside i).2.2 (h.edge i) (form i) τ
  let R : Clock.Chain (Y := Y) X Y' P Q A (L.chain.forms L.sections y τ) :=
    Clock.Chain.ofLocus (Y := Y) (Z := F.fibre y) k H.coords h.vertex h.edge xy form
      (fun i => (piece i).1) (fun j i => (piece i).2 j)
  refine ⟨⟨R, rfl, rfl, ?_⟩⟩
  intro c hc
  exact (pathEval_concat h.vertex h.edge (hc.map (Betti.pull ℚ (f.comp k)))).symm

/-- At time zero the connectors to the original subdivision points are
constant, so the full chord sum reads the original arc. -/
theorem central (h₀ : L.Valid 0) {x z : F.fibre base₀} (q : Path x z)
    (hq : ∀ s, (q s).val = γ s) {R : Type} [AddCommGroup R]
    {c : (cochain R (F.fibre base₀)).E 1} (hc : (cochain R _).Cycle c) :
    pathEval h₀.path c = pathEval q c := by
  have hv : L.chain.Vertices base₀ L.sections := L.vertices.moving
  have r := L.chain.replace hv (i := ()) (u := fun _ : Unit => base₀)
    (g := fun z : Unit × I => (q z.2).val)
    tendsto_const_nhds (continuous_subtype_val.comp (q.continuous.comp continuous_snd))
    hq (Eventually.of_forall fun _ s => (q s).property)
  obtain ⟨N⟩ := r.self_of_nhds
  have sum := N.sum_fixed hc
    (by change (q 0).val = L.sections 0 base₀; rw [hq, hv.initial, L.chain.start])
    (by change (q 1).val = L.sections (Fin.last L.chain.n) base₀
        rw [hq, hv.initial, L.chain.finish])
  refine (pathEval_concat h₀.vertex h₀.edge hc).trans
    (Eq.trans ?_ (sum.trans ?_))
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact DFunLike.congr_fun (pathEval_congr (p := h₀.edge j) (q := N.chord j)
      (fun s => Subtype.ext (N.formula j s).symm)) c
  · exact DFunLike.congr_fun (pathEval_congr (p := N.old) (q := q)
      (fun s => Subtype.ext (N.original s))) c

end Valid

variable (L)

/-- The common geometric representative on a short time disc. This is
also the same representative on every logarithmic sheet. -/
def raw (t : ℂ) (s : I) : ℂ × ℂ := by
  classical
  exact if h : L.Valid t then (h.path s).val else 0

theorem raw_eq (h : L.Valid t) (s : I) : L.raw t s = (h.path s).val := by
  classical
  simp only [raw, dite_eq_left h]

/-- A single continuous track on a radius or a turn, with exact affine
endpoints. Its lift to each fibre carries the clock on every sheet. -/
structure Motion (time : I → ℂ) where
  path : ∀ i, Path (a.moving (p, 0, time i)) (b.moving (p, 0, time i))
  cont : Continuous (fun z : I × I => path z.1 z.2)
  track : ∀ i s, path i s = L.raw (time i) s
  reads : ∀ i, ∃ (x z : F.fibre (p, 0, time i)) (q : Path x z),
    L.Passage (time i) q ∧ ∀ s, (q s).val = path i s

private theorem continuous_sections {time : I → ℂ} (ht : Continuous time)
    (h : ∀ i, L.Valid (time i)) (j : Fin (L.chain.n + 1)) :
    Continuous (fun i => L.sections j (p, 0, time i)) :=
  continuous_iff_continuousAt.mpr fun i =>
    ((h i).analytic j).continuousAt.comp (f := fun i => (p, (0 : G), time i))
      (continuous_const.prodMk (continuous_const.prodMk ht)).continuousAt

private theorem continuous_edge {time : I → ℂ} (ht : Continuous time)
    (h : ∀ i, L.Valid (time i)) (j : Fin L.chain.n) :
    Continuous (fun z : I × I => ((h z.1).edge j z.2).val) := by
  let y := fun i => (p, (0 : G), time i)
  let M := L.chain.pair (L.chain.centre j)
  let k := M.proj
  let W := M.left.window
  let seg := fun z : I × I => segmentCoord (k (L.sections j.castSucc (y z.1)))
    (k (L.sections j.succ (y z.1))) z.2
  have cy : Continuous y := continuous_const.prodMk (continuous_const.prodMk ht)
  have cs (m : Fin (L.chain.n + 1)) :
      Continuous (fun z : I × I => k (L.sections m (y z.1))) :=
    k.continuous.comp ((L.continuous_sections ht h m).comp continuous_fst)
  have cseg : Continuous seg := (cs j.castSucc).add
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      ((cs j.succ).sub (cs j.castSucc)))
  apply continuous_iff_continuousAt.mpr
  intro z
  have hi := (h z.1).inside j
  have hm : seg z ∈ Metric.ball (k (γ (L.chain.centre j))) W.r :=
    segmentCoord_mem hi.2.1.2 hi.2.2.2 z.2.property
  exact (W.regular _ hi.1 _ hm).disc.continuousAt.comp
    (f := fun z : I × I => (y z.1, seg z)) ((cy.comp continuous_fst).prodMk cseg).continuousAt

/-- One neighbourhood suffices for every continuous parameter path.
The family constructed over it fixes the prescribed sections pointwise. -/
theorem motion :
    ∃ U ∈ 𝓝 (0 : ℂ), ∀ {time : I → ℂ}, Continuous time →
      (∀ i, time i ∈ U) → Nonempty (L.Motion time) := by
  refine ⟨{t | L.Valid t}, L.eventually_valid, ?_⟩
  intro time ht small
  have h : ∀ i, L.Valid (time i) := small
  let path (i : I) : Path (a.moving (p, 0, time i)) (b.moving (p, 0, time i)) :=
    ((h i).path.map continuous_subtype_val).cast
      (h i).passage.start.symm (h i).passage.stop.symm
  refine ⟨⟨path, ?_, fun i s => (L.raw_eq (h i) s).symm,
    fun i => ⟨_, _, (h i).path, (h i).passage, fun _ => rfl⟩⟩⟩
  exact continuous_concat (X := fun i => ↥(F.fibre (p, 0, time i)))
    (fun _ => ⟨Subtype.val, continuous_subtype_val⟩)
    (fun i => (h i).vertex) (fun i => (h i).edge)
    (L.continuous_sections ht h 0) (L.continuous_edge ht h)

/-- Compare any lift of the central track to the original affine path.
The statement is independent of the endpoint casts used in gluing. -/
theorem central_reading {x z x' z' : F.fibre base₀} (q : Path x z) (l : Path x' z')
    (hq : ∀ s, (q s).val = L.raw 0 s) (hl : ∀ s, (l s).val = γ s)
    {R : Type} [AddCommGroup R] {c : (cochain R (F.fibre base₀)).E 1}
    (hc : (cochain R _).Cycle c) : pathEval q c = pathEval l c := by
  have h := L.eventually_valid.self_of_nhds
  have eq : ∀ s, q s = h.path s :=
    fun s => Subtype.ext ((hq s).trans (L.raw_eq h s))
  rw [pathEval_congr eq]
  exact h.central l hl hc

end ExteriorChain
end SectionConjecture.LogBound.PlaneAnchor.Arc
