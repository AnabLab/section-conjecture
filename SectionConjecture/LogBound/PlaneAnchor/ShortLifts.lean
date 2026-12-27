import SectionConjecture.LogBound.PlaneAnchor.Meridian
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Short lifts detect degree-one classes

C2.9 of the plane-anchor plan on issue #2721, as stated in issue #3414.
Short closed lifted words detect degree-one cohomology on a finite covering.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.NumberTheory.Transcendence.Betti

/-- Evaluate words in path order. The reverse letter comes with its own path. -/
def routeWord {B A : Type} [TopologicalSpace B] {b : B} (γ : A → Path b b) :
    List A → Path b b
  | [] => Path.refl b
  | i :: w => (γ i).trans (routeWord γ w)

namespace ShortLifts

open Path.Homotopic.Quotient

variable {B E A R : Type} [TopologicalSpace B] [TopologicalSpace E] [AddCommGroup R]
  {b : B} {p : E → B}

/-- Evaluation of a cocycle on a path homotopy class. -/
def eval {z : (cochain R E).E 1} (hz : (cochain R E).Cycle z)
    {x y : E} (q : Path.Homotopic.Quotient x y) : R :=
  Quotient.lift (fun q ↦ pathEval q z) (fun _ _ h ↦ pathEval_homotopic hz h) q

/-- Evaluation is additive in path order. -/
lemma eval_trans {z : (cochain R E).E 1} (hz : (cochain R E).Cycle z)
    {x y t : E} (q : Path.Homotopic.Quotient x y) (r : Path.Homotopic.Quotient y t) :
    eval hz (q.trans r) = eval hz q + eval hz r := by
  induction q, r using Path.Homotopic.Quotient.ind₂ with
  | mk q r => exact pathEval_trans hz q r

/-- Mapping path classes preserves concatenation. -/
lemma map_trans {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x y z : X} (q : Path.Homotopic.Quotient x y) (r : Path.Homotopic.Quotient y z)
    (f : C(X, Y)) : (q.trans r).map f = (q.map f).trans (r.map f) := by
  induction q, r using Path.Homotopic.Quotient.ind₂ with
  | mk q r => exact congrArg mk (Path.map_trans q r f.continuous)

/-- Changing endpoints commutes with concatenation. -/
lemma cast_trans {x y z x' y' z' : B} (q : Path.Homotopic.Quotient x y)
    (r : Path.Homotopic.Quotient y z) (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (q.cast hx hy).trans (r.cast hy hz) = (q.trans r).cast hx hz := by
  subst x'; subst y'; subst z'
  simp

/-- Read a cocycle along the lift of a based homotopy class. -/
def weight (hp : IsCoveringMap p) {z : (cochain R E).E 1} (hz : (cochain R E).Cycle z)
    (g : FundamentalGroup B b) (x : p ⁻¹' {b}) : R :=
  eval hz (hp.liftPathQuotient g x)

/-- Any path class with the required projection computes the lifted reading. -/
lemma weight_of_map (hp : IsCoveringMap p) {z : (cochain R E).E 1}
    (hz : (cochain R E).Cycle z) (g : FundamentalGroup B b) (x y : p ⁻¹' {b})
    (q : Path.Homotopic.Quotient x.val y.val)
    (hq : q.map ⟨p, hp.continuous⟩ = (FundamentalGroup.toPath g).cast x.property y.property) :
    weight hp hz g x = eval hz q := by
  have hy := hp.monodromy_eq_of_map_eq q hq
  subst y
  unfold weight
  congr 1
  apply hp.injective_path_homotopic_map
  exact (hp.map_liftPathQuotient g x).trans hq.symm

/-- The constant base loop has zero lifted reading. -/
lemma weight_one (hp : IsCoveringMap p) {z : (cochain R E).E 1}
    (hz : (cochain R E).Cycle z) (x : p ⁻¹' {b}) : weight hp hz 1 x = 0 := by
  rw [weight_of_map hp hz 1 x x (refl x.val) ?_]
  · exact pathEval_refl hz x.val
  · change mk ((Path.refl x.val).map hp.continuous) =
      (refl b).cast x.property x.property
    apply congrArg mk
    ext t
    exact x.property

/-- Lifted readings add along the monodromy action, in Mathlib's multiplication order. -/
lemma weight_mul (hp : IsCoveringMap p) {z : (cochain R E).E 1}
    (hz : (cochain R E).Cycle z) (g h : FundamentalGroup B b) (x : p ⁻¹' {b}) :
    weight hp hz (g * h) x = weight hp hz h x + weight hp hz g (hp.monodromy h x) := by
  rw [weight_of_map hp hz (g * h) x (hp.monodromy g (hp.monodromy h x))
    ((hp.liftPathQuotient h x).trans (hp.liftPathQuotient g (hp.monodromy h x))) ?_]
  · exact eval_trans hz _ _
  · rw [map_trans, hp.map_liftPathQuotient, hp.map_liftPathQuotient]
    exact cast_trans h g x.property (hp.monodromy h x).property
      (hp.monodromy g (hp.monodromy h x)).property

/-- Reversing a base loop reverses its lifted reading. -/
lemma weight_inv (hp : IsCoveringMap p) {z : (cochain R E).E 1}
    (hz : (cochain R E).Cycle z) (g : FundamentalGroup B b) (x : p ⁻¹' {b}) :
    weight hp hz g⁻¹ (hp.monodromy g x) = -weight hp hz g x := by
  have h := weight_mul hp hz g⁻¹ g x
  rw [inv_mul_cancel, weight_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The fundamental group class of a word evaluated in path order. -/
def wordClass (γ : A → Path b b) (w : List A) : FundamentalGroup B b :=
  FundamentalGroup.fromPath (mk (routeWord γ w))

/-- The empty word represents the identity. -/
lemma wordClass_nil (γ : A → Path b b) : wordClass γ [] = 1 := rfl

/-- A leading letter is multiplied on the right, with Mathlib's path convention. -/
lemma wordClass_cons (γ : A → Path b b) (a : A) (w : List A) :
    wordClass γ (a :: w) = wordClass γ w * FundamentalGroup.fromPath (mk (γ a)) := rfl

/-- Concatenation of words reverses the order of multiplication of their classes. -/
lemma wordClass_append (γ : A → Path b b) (u w : List A) :
    wordClass γ (u ++ w) = wordClass γ w * wordClass γ u := by
  induction u with
  | nil => simp [wordClass_nil]
  | cons a u ih => simp only [List.cons_append, wordClass_cons, ih, mul_assoc]

/-- Reversing letters and their order represents the inverse class. -/
lemma wordClass_reverse (γ : A → Path b b) (rev : A → A)
    (hr : ∀ i, γ (rev i) = (γ i).symm) (w : List A) :
    wordClass γ (w.reverse.map rev) = (wordClass γ w)⁻¹ := by
  induction w with
  | nil => simp only [List.reverse_nil, List.map_nil, wordClass_nil, inv_one]
  | cons a w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      wordClass_append, wordClass_cons, wordClass_nil, one_mul, ih, mul_inv_rev]
    rw [hr]
    rfl

/-- A generating alphabet with reverse letters represents every based homotopy class. -/
lemma wordClass_surjective (γ : A → Path b b) (rev : A → A)
    (hr : ∀ i, γ (rev i) = (γ i).symm)
    (gen : Subgroup.closure (Set.range (fun i ↦ FundamentalGroup.fromPath (mk (γ i)))) = ⊤) :
    Function.Surjective (wordClass γ) := by
  intro g
  have hg : g ∈ Subgroup.closure
      (Set.range (fun i ↦ FundamentalGroup.fromPath (mk (γ i)))) := by rw [gen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a, rfl⟩ := hg
    exact ⟨[a], by simp only [wordClass_cons, wordClass_nil, one_mul]⟩
  | one => exact ⟨[], rfl⟩
  | mul g h _ _ ihg ihh =>
    obtain ⟨u, rfl⟩ := ihg
    obtain ⟨w, rfl⟩ := ihh
    exact ⟨w ++ u, wordClass_append γ w u⟩
  | inv g _ ih =>
    obtain ⟨w, rfl⟩ := ih
    exact ⟨w.reverse.map rev, wordClass_reverse γ rev hr w⟩

/-- Word endpoints agree with the permutation action used in the short-loop lemma. -/
lemma stop_eq (hp : IsCoveringMap p) (γ : A → Path b b) (x : p ⁻¹' {b}) (w : List A) :
    Meridian.stop (fun a ↦ hp.monodromyPerm b (FundamentalGroup.fromPath (mk (γ a)))) x w =
      hp.monodromy (wordClass γ w) x := by
  induction w generalizing x with
  | nil => exact (congrFun hp.monodromy_refl x).symm
  | cons a w ih =>
    change Meridian.stop _ (hp.monodromy (mk (γ a)) x) w = _
    rw [ih]
    exact (hp.monodromy_trans_apply (mk (γ a)) (mk (routeWord γ w)) x).symm

/-- The combinatorial reading of a word is the cocycle reading of its lift. -/
lemma read_eq (hp : IsCoveringMap p) {z : (cochain R E).E 1}
    (hz : (cochain R E).Cycle z) (γ : A → Path b b) (x : p ⁻¹' {b}) (w : List A) :
    Meridian.read (fun a ↦ hp.monodromyPerm b (FundamentalGroup.fromPath (mk (γ a))))
      (fun a x ↦ weight hp hz (FundamentalGroup.fromPath (mk (γ a))) x) x w =
        weight hp hz (wordClass γ w) x := by
  induction w generalizing x with
  | nil => exact (weight_one hp hz x).symm
  | cons a w ih =>
    change weight hp hz (FundamentalGroup.fromPath (mk (γ a))) x +
      Meridian.read _ _ (hp.monodromy (mk (γ a)) x) w = _
    rw [ih, wordClass_cons, weight_mul]

/-- A closed path with the given pointwise projection computes the weight. -/
lemma weight_loop (hp : IsCoveringMap p) {z : (cochain R E).E 1}
    (hz : (cochain R E).Cycle z) (v : Path b b) (x : p ⁻¹' {b}) (q : Path x.val x.val)
    (hq : ∀ t, p (q t) = v t) :
    weight hp hz (FundamentalGroup.fromPath (mk v)) x = pathEval q z := by
  apply weight_of_map hp hz _ x x (mk q)
  apply congrArg mk
  ext t
  exact hq t

/-- Every closed monodromy orbit has a lift with exactly the specified parametrization. -/
lemma exists_closed_lift (hp : IsCoveringMap p) (v : Path b b) (x : p ⁻¹' {b})
    (hv : hp.monodromy (mk v) x = x) :
    ∃ q : Path x.val x.val, ∀ t, p (q t) = v t := by
  let L := hp.liftPath v x.val (v.source.trans x.property.symm)
  refine ⟨⟨L, hp.liftPath_zero .., ?_⟩, ?_⟩
  · exact congrArg Subtype.val hv
  · intro t
    exact congrFun (hp.liftPath_lifts v x.val (v.source.trans x.property.symm)) t

end ShortLifts

open ShortLifts in
/-- Short loops above a generating alphabet detect every class on a finite
cover. Each component is tested at a sheet over the same base point. -/
theorem short_lifts {B E A R : Type} [TopologicalSpace B] [TopologicalSpace E]
    [PathConnectedSpace B] [AddCommGroup R] {p : E → B} (hp : IsCoveringMap p)
    (b : B) {d : ℕ} (s : Fin d ≃ {x : E // p x = b})
    (γ : A → Path b b) (rev : A → A) (hr : ∀ i, γ (rev i) = (γ i).symm)
    (gen : Subgroup.closure (Set.range (fun i => FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ i)))) = ⊤)
    (c : cohom R E 1)
    (test : ∀ (i : Fin d) (w : List A), w.length ≤ 2 * d - 1 →
      ∀ q : Path (s i).val (s i).val, (∀ t, p (q t) = routeWord γ w t) →
        loopValue q c = 0) :
    c = 0 := by
  classical
  obtain ⟨z, hz, rfl⟩ := (cochain R E).cl_surj c
  let sheets : Fin d ≃ p ⁻¹' {b} := s
  let _ : Fintype (p ⁻¹' {b}) := Fintype.ofEquiv (Fin d) sheets
  have card : Fintype.card (p ⁻¹' {b}) = d :=
    (Fintype.card_congr sheets.symm).trans (Fintype.card_fin d)
  let act (a : A) := hp.monodromyPerm b
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ a)))
  let f (a : A) (x : p ⁻¹' {b}) :=
    weight hp hz (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ a))) x
  have hrev (a : A) :
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ (rev a))) =
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ a)))⁻¹ := by
    rw [hr]
    rfl
  have act_rev (a : A) (x : p ⁻¹' {b}) : act (rev a) (act a x) = x := by
    dsimp only [act]
    rw [hrev, map_inv]
    exact Equiv.symm_apply_apply _ x
  have f_rev (a : A) (x : p ⁻¹' {b}) : f (rev a) (act a x) = -f a x := by
    dsimp only [f, act]
    rw [hrev]
    exact weight_inv hp hz _ x
  have allWords (x : p ⁻¹' {b}) (w : List A)
      (hw : hp.monodromy (wordClass γ w) x = x) : weight hp hz (wordClass γ w) x = 0 := by
    have short (u : List A) (hu : u.length ≤ 2 * Fintype.card (p ⁻¹' {b}) - 1)
        (hs : Meridian.stop act x u = x) : Meridian.read act f x u = 0 := by
      have hm : hp.monodromy (wordClass γ u) x = x := (stop_eq hp γ x u).symm.trans hs
      obtain ⟨q, hq⟩ := exists_closed_lift hp (routeWord γ u) x hm
      have htest : loopValue q ((cochain R E).cl z) = 0 := by
        obtain ⟨i, rfl⟩ := s.surjective x
        exact test i u (by simpa only [card] using hu) q hq
      rw [loopValue_cl q hz] at htest
      exact (read_eq hp hz γ x u).trans ((weight_loop hp hz _ x q hq).trans htest)
    have hw' : Meridian.stop act x w = x := (stop_eq hp γ x w).trans hw
    exact (read_eq hp hz γ x w).symm.trans
      (Meridian.short_loops act f rev act_rev f_rev x short w hw')
  have allBased (x : p ⁻¹' {b}) (q : Path x.val x.val) :
      loopValue q ((cochain R E).cl z) = 0 := by
    let v : Path b b := (q.map hp.continuous).cast x.property.symm x.property.symm
    obtain ⟨w, hw⟩ := wordClass_surjective γ rev hr gen
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk v))
    have hm : hp.monodromy (Path.Homotopic.Quotient.mk v) x = x := by
      apply hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk q)
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      rfl
    have hzero := allWords x w (by rw [hw]; exact hm)
    rw [hw, weight_loop hp hz v x q (fun _ ↦ rfl)] at hzero
    exact (loopValue_cl q hz).trans hzero
  apply loopValue_ext
  intro x q
  obtain ⟨y, hy⟩ := hp.comp_subtypeVal_pathComponent_surjective x b
  let l : Path y.val x := (mem_pathComponent_iff.mp y.property).somePath.symm
  let e : p ⁻¹' {b} := ⟨y.val, hy⟩
  have hzero := allBased e ((l.trans q).trans l.symm)
  rw [loopValue_conj] at hzero
  simpa only [map_zero] using hzero

end SectionConjecture.LogBound.PlaneAnchor.Comb
