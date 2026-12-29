import OAI.NumberTheory.Transcendence.Lefschetz.Move
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Finite

/-!
# Descending local movement through the two branches of each node

C2.16 of #2721 for trperiod, Lemma `lem:gen`. Near a point of the
normalization, a local movement need only respect the one branch section
through that point, if there is one. Properness of the quotient gives a
neighbourhood downstairs on which these local choices commute with all
the identifications.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.CentralStiff

open Filter Set Topology OAI.NumberTheory.Transcendence.Betti

private lemma continuousAt_of_closed {D W V : Type}
    [TopologicalSpace D] [TopologicalSpace W] [TopologicalSpace V]
    {π : D → W} (hπ : IsClosedMap π) (onto : Function.Surjective π)
    {h : W → V} {w : W} (hl : ∀ x, π x = w → ContinuousAt (h ∘ π) x) :
    ContinuousAt h w := by
  rw [ContinuousAt, tendsto_def]
  intro U hU
  have near := hπ.eventually_nhds_fiber (p := fun z => h (π z) ∈ U) w (by
    intro x hx
    change π x = w at hx
    exact (hl x hx).eventually_mem (s := U) (by simpa only [Function.comp_apply, hx] using hU))
  change ∀ᶠ v in 𝓝 w, h v ∈ U
  filter_upwards [near] with v hv
  obtain ⟨x, rfl⟩ := onto v
  exact hv x rfl

variable {X Y B E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

private def Moved (f : X → B) (τ : E → Bool → B → X) (p : X × B) (z : X) : Prop :=
  f z = p.2 ∧ (p.2 = f p.1 → z = p.1) ∧ ∀ i b, p.1 = τ i b (f p.1) → z = τ i b p.2

variable [T2Space X] [Finite E]

private lemma move_near (f : X → B) (hf : Continuous f) (τ : E → Bool → B → X)
    (ht : ∀ i b, Continuous (τ i b)) (sec : ∀ i b s, f (τ i b s) = s)
    (sep : ∀ s i j b c, τ i b s = τ j c s → i = j ∧ b = c)
    (mv : ∀ x, CanMove f ∅ x) (mark : ∀ s i b, CanMove f (range (τ i b)) (τ i b s))
    (x : X) :
    ∃ m : X × B → X, ∀ᶠ p in 𝓝 (x, f x), ContinuousAt m p ∧ Moved f τ p (m p) := by
  obtain ⟨S, move, unique⟩ : ∃ S, CanMove f S x ∧
      ∀ i b, x = τ i b (f x) → S = range (τ i b) := by
    by_cases h : ∃ i b, x = τ i b (f x)
    · obtain ⟨i, b, hi⟩ := h
      refine ⟨range (τ i b), ?_, ?_⟩
      · rw [hi]
        exact mark _ _ _
      · intro j c hj
        obtain ⟨rfl, rfl⟩ := sep _ _ _ _ _ (hi.symm.trans hj)
        rfl
    · exact ⟨∅, mv x, fun i b hi => (h ⟨i, b, hi⟩).elim⟩
  have keep : ∀ᶠ p : X × B in 𝓝 (x, f x), ∀ i b, p.1 = τ i b (f p.1) → S = range (τ i b) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    by_cases h : x = τ i b (f x)
    · exact Eventually.of_forall fun _ _ => unique i b h
    · have op : IsOpen {p : X × B | p.1 ≠ τ i b (f p.1)} :=
        isOpen_ne_fun continuous_fst ((ht i b).comp (hf.comp continuous_fst))
      filter_upwards [op.eventually_mem (x := (x, f x)) h] with p hp
      have ne : p.1 ≠ τ i b (f p.1) := hp
      exact fun he => (ne he).elim
  obtain ⟨m, hm⟩ := CanMove.iff_exists.mp move
  refine ⟨m, ?_⟩
  filter_upwards [hm, keep] with p hp hk
  obtain ⟨hc, hbase, hs, hid⟩ := hp
  refine ⟨hc, hbase, hid, ?_⟩
  intro i b e
  rw [hk i b e] at hs
  obtain ⟨a, ha⟩ := hs.mpr ⟨_, e.symm⟩
  exact ha.symm.trans (congrArg (τ i b) ((sec i b a).symm.trans ((congrArg f ha).trans hbase)))

omit [Finite E] in
private lemma move_near_finite (f : X → B) (τ : E → Bool → B → X)
    {D : Set X} (hD : D.Finite)
    (h : ∀ x, ∃ m : X × B → X, ∀ᶠ p in 𝓝 (x, f x), ContinuousAt m p ∧ Moved f τ p (m p)) :
    ∃ m : X × B → X, ∀ x ∈ D, ∀ᶠ p in 𝓝 (x, f x), ContinuousAt m p ∧ Moved f τ p (m p) := by
  classical
  obtain ⟨U, hU, disj⟩ := hD.t2_separation
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice h
  let M := fun p : X × B =>
    if e : ∃ x ∈ D, p.1 ∈ U x then m e.choose p else p.1
  refine ⟨M, ?_⟩
  intro x hx
  have agree : ∀ᶠ p : X × B in 𝓝 (x, f x), M p = m x p := by
    have near : ∀ᶠ p : X × B in 𝓝 (x, f x), p.1 ∈ U x :=
      continuousAt_fst.eventually_mem ((hU x).2.mem_nhds (hU x).1)
    filter_upwards [near] with p hp
    have e : ∃ z ∈ D, p.1 ∈ U z := ⟨x, hx, hp⟩
    have he : e.choose = x := by
      by_contra ne
      exact Set.disjoint_left.mp (disj e.choose_spec.1 hx ne) e.choose_spec.2 hp
    unfold M
    rw [dite_eq_left e, he]
  filter_upwards [hm x, eventually_eventually_nhds.mpr agree] with p hp he
  refine ⟨hp.1.congr (he.mono fun _ e => e.symm), ?_⟩
  rw [he.self_of_nhds]
  exact hp.2

/-- A proper quotient identifying pairs of disjoint sections inherits
the local movement property. The operation on each branch fixes a point
already in the requested fibre and takes its marked point to the marked
point of that fibre. Thus it descends even at a double point. -/
theorem descend_moves (q : X → Y) (g : Y → B) (f : X → B)
    (hq : IsProperMap q) (onto : Function.Surjective q) (hf : Continuous f)
    (eq : ∀ x, g (q x) = f x) (τ : E → Bool → B → X)
    (ht : ∀ i b, Continuous (τ i b)) (sec : ∀ i b s, f (τ i b s) = s)
    (sep : ∀ s i j b c, τ i b s = τ j c s → i = j ∧ b = c)
    (glue : ∀ s i, q (τ i true s) = q (τ i false s))
    (rel : ∀ x x', q x = q x' → x = x' ∨ ∃ i b, x = τ i b (f x) ∧ x' = τ i (!b) (f x))
    (mv : ∀ x, CanMove f ∅ x) (mark : ∀ s i b, CanMove f (range (τ i b)) (τ i b s)) :
    ∀ y, CanMove g ∅ y := by
  intro y
  have fin : (q ⁻¹' {y}).Finite := by
    obtain ⟨x, hx⟩ := onto y
    refine ((Set.finite_range (fun a : E × Bool => τ a.1 a.2 (f x))).insert x).subset ?_
    intro z hz
    change q z = y at hz
    rcases rel x z (hx.trans hz.symm) with e | ⟨i, b, _, e⟩
    · exact Or.inl e.symm
    · exact Or.inr ⟨(i, !b), e.symm⟩
  obtain ⟨m, hm⟩ := move_near_finite f τ fin (move_near f hf τ ht sec sep mv mark)
  let Q : X × B → Y × B := Prod.map q id
  have proper : IsProperMap Q := hq.prodMap isProperMap_id
  obtain ⟨r, hr⟩ := onto.hasRightInverse
  let s : Y × B → X × B := Prod.map r id
  have hs (p : Y × B) : Q (s p) = p := Prod.ext (hr _) rfl
  have good : ∀ᶠ t in 𝓝 (y, g y), ∀ p, Q p = t → ContinuousAt m p ∧ Moved f τ p (m p) := by
    refine proper.isClosedMap.eventually_nhds_fiber
      (p := fun p => ContinuousAt m p ∧ Moved f τ p (m p)) (y, g y) ?_
    rintro ⟨x, b⟩ he
    change (q x, b) = (y, g y) at he
    obtain ⟨hx, hb⟩ := Prod.mk.inj he
    rw [hb, ← hx, eq]
    exact hm x hx
  let d := fun t => q (m (s t))
  have desc : ∀ᶠ t in 𝓝 (y, g y), ∀ p, Q p = t → q (m p) = d t := by
    filter_upwards [good] with t ht'
    intro p hp
    have base : Q p = Q (s t) := hp.trans (hs t).symm
    have he : q p.1 = q (s t).1 := congrArg Prod.fst base
    have hb : p.2 = (s t).2 := congrArg (fun t : Y × B => t.2) base
    rcases rel _ _ he with e | ⟨i, b, e, e'⟩
    · exact congrArg (fun a => q (m a)) (Prod.ext e hb)
    · have h : f p.1 = f (s t).1 := (eq _).symm.trans ((congrArg g he).trans (eq _))
      rw [h] at e'
      unfold d
      rw [(ht' p hp).2.2.2 i b e, (ht' _ (hs t)).2.2.2 i (!b) e', hb]
      cases b
      · exact (glue _ _).symm
      · exact glue _ _
  refine CanMove.iff_exists.mpr ⟨d, ?_⟩
  filter_upwards [good, eventually_eventually_nhds.mpr desc] with t ht' hd
  have moved := (ht' _ (hs t)).2
  refine ⟨?_, (eq _).trans moved.1, Iff.rfl, ?_⟩
  · apply continuousAt_of_closed proper.isClosedMap (fun p => ⟨s p, hs p⟩)
    intro p hp
    refine (hq.continuous.continuousAt.comp (ht' p hp).1).congr ?_
    have near : Tendsto Q (𝓝 p) (𝓝 t) := by
      simpa only [hp] using proper.continuous.tendsto p
    filter_upwards [near.eventually hd] with z hz
    exact hz z rfl
  · intro e
    have base : q (s t).1 = t.1 := congrArg Prod.fst (hs t)
    have h : (s t).2 = f (s t).1 := by rw [← eq, base]; exact e
    exact (congrArg q (moved.2.1 h)).trans base

end SectionConjecture.LogBound.PlaneAnchor.Relative.CentralStiff
