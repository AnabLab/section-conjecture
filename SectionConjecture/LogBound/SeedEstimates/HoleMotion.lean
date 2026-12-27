import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Moving all punctures while fixing the auxiliary point

For trmark 164–182, use a small perturbation of the identity on the
complex plane. The sum of its displacement bounds is smaller than the
cutoff radius. This gives injectivity without constructing an inverse.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.HoleMotion

open Filter Topology
open scoped unitInterval

variable {A : Type} [Fintype A]

private def weight (r : ℝ) (z c : ℂ) : ℝ :=
  max (r - dist z c) 0 / r

private def push (r : ℝ) (a b : A → ℂ) (z : ℂ) :=
  ∑ i, weight r z (a i) • (b i - a i)

private theorem push_le {r : ℝ} (hr : 0 < r) (a b : A → ℂ) (z w : ℂ) :
    ‖push r a b z - push r a b w‖ ≤ dist z w / r * ∑ i, dist (b i) (a i) := by
  unfold push
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  unfold weight
  rw [← sub_div, abs_div, abs_of_pos hr]
  apply div_le_div_of_nonneg_right _ hr.le
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_dist_sub_le z w _

/-- The displacement at another fibre depends continuously on its holes. -/
def move (r : ℝ) (a b : A → ℂ) (z : ℂ) : ℂ := z + push r a b z

theorem inj {r : ℝ} (hr : 0 < r) {a b : A → ℂ} (near : ∑ i, dist (b i) (a i) < r) :
    Function.Injective (move r a b) := by
  intro z w he
  by_contra ne
  have h : push r a b z - push r a b w = w - z := by
    unfold move at he
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, he, add_comm])
  have bound := push_le hr a b z w
  rw [h, ← dist_eq_norm, dist_comm w z] at bound
  exact (not_lt_of_ge bound) <| calc
    dist z w / r * ∑ i, dist (b i) (a i) < dist z w / r * r :=
      mul_lt_mul_of_pos_left near (div_pos (dist_pos.mpr ne) hr)
    _ = dist z w := div_mul_cancel₀ _ hr.ne'

theorem hole {r : ℝ} (hr : 0 < r) (a b : A → ℂ)
    (sep : ∀ i j, i ≠ j → r < dist (a i) (a j)) (i : A) :
    move r a b (a i) = b i := by
  classical
  unfold move push
  rw [Finset.sum_eq_single i]
  · simp [weight, hr.le, hr.ne']
  · intro j _ ne
    simp [weight, max_eq_right (sub_nonpos.mpr (sep i j ne.symm).le)]
  · simp

theorem aux {r : ℝ} (a b : A → ℂ) (away : ∀ i, r < dist 1 (a i)) :
    move r a b 1 = 1 := by
  unfold move push
  rw [Finset.sum_eq_zero]
  · exact add_zero _
  · intro j _
    simp [weight, max_eq_right (sub_nonpos.mpr (away j).le)]

variable {T : Type} [TopologicalSpace T]

theorem continuous {r : ℝ} {a : A → ℂ} {b : T → A → ℂ} {z : T → ℂ}
    (cb : ∀ i, Continuous fun t => b t i) (cz : Continuous z) :
    Continuous fun t => move r a (b t) (z t) := by
  unfold move push weight
  fun_prop

variable (p : T → A → ℂ) (cont : ∀ i, Continuous fun t => p t i)
    (sep : ∀ t, Function.Injective (p t)) (away : ∀ t i, (1 : ℂ) ≠ p t i)

/-- A patch works in both directions and for every point of the source
fibre at once. In particular an arbitrary source loop can use the patch. -/
def Patch (U : Set T) (r : ℝ) : Prop :=
  0 < r ∧ (∀ x ∈ U, ∀ i j, i ≠ j → r < dist (p x i) (p x j)) ∧
    (∀ x ∈ U, ∀ i, r < dist 1 (p x i)) ∧
    ∀ x ∈ U, ∀ y ∈ U, ∑ i, dist (p y i) (p x i) < r

include cont sep away in
theorem patch (t : T) : ∃ U ∈ 𝓝 t, ∃ r, Patch p U r := by
  have pairs : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → r < dist (p t i) (p t j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    · exact ((gt_mem_nhds (dist_pos.mpr ((sep t).ne e))) : ∀ᶠ r : ℝ in 𝓝 0,
        r < dist (p t i) (p t j)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h _ => h
  have point : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r < dist 1 (p t i) :=
    eventually_all.mpr fun i => (show ∀ᶠ r : ℝ in 𝓝 0, r < dist 1 (p t i)
      from gt_mem_nhds (dist_pos.mpr (away t i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, ⟨h,q⟩,hr⟩ := ((pairs.and point).and self_mem_nhdsWithin).exists
  have u : ∀ᶠ x in 𝓝 t, ∀ i j, i ≠ j → r < dist (p x i) (p x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    · exact (((cont i).dist (cont j)).continuousAt.eventually
        (lt_mem_nhds (h i j e))).mono fun _ h _ => h
  have v : ∀ᶠ x in 𝓝 t, ∀ i, r < dist 1 (p x i) :=
    eventually_all.mpr fun i =>
      (continuous_const.dist (cont i)).continuousAt.eventually (lt_mem_nhds (q i))
  let d := fun x : T × T => ∑ i, dist (p x.2 i) (p x.1 i)
  have hd : Continuous d := by unfold d; fun_prop
  have hv : d (t,t) < r := by simpa [d] using (show 0 < r from hr)
  obtain ⟨L,hL,M,hM,hLM⟩ := (mem_nhds_prod_iff (x := t) (y := t)).mp
    (hd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hv))
  exact ⟨_, inter_mem (u.and v) (inter_mem hL hM), r, hr, fun _ hx => hx.1.1,
    fun _ hx => hx.1.2, fun x hx y hy => hLM (a := (x,y)) ⟨hx.2.1,hy.2.2⟩⟩

/-- The total space of the punctured fibres. -/
def Region (p : T → A → ℂ) := {z : T × ℂ | ∀ i, z.2 ≠ p z.1 i}

variable {X : Type} [TopologicalSpace X] {o : X}

/-- Project a vertical loop. Every projection has the same value on
the auxiliary section over all fibres. -/
def read (f : C(↥(Region p), X)) (hf : ∀ z, ∀ h, f ⟨(z,1),h⟩ = o)
    (x : T) (w : Path (1 : ℂ) 1) (hw : ∀ t i, w t ≠ p x i) : Path o o where
  toFun t := f ⟨(x,w t),hw t⟩
  continuous_toFun := f.continuous.comp ((continuous_const.prodMk w.continuous).subtype_mk _)
  source' := by
    have h : ((x,(1 : ℂ)) : T × ℂ) ∈ Region p := by rw [← w.source]; exact hw 0
    refine Eq.trans ?_ (hf x h)
    exact congrArg f (Subtype.ext (Prod.ext rfl w.source))
  target' := by
    have h : ((x,(1 : ℂ)) : T × ℂ) ∈ Region p := by rw [← w.target]; exact hw 1
    refine Eq.trans ?_ (hf x h)
    exact congrArg f (Subtype.ext (Prod.ext rfl w.target))

include cont in
private theorem sweep {U : Set T} {r : ℝ} (hr : Patch p U r)
    {x y : T} (path : JoinedIn U x y)
    (w : Path (1 : ℂ) 1) (hw : ∀ t i, w t ≠ p x i) :
    ∃ (v : Path (1 : ℂ) 1) (hv : ∀ t i, v t ≠ p y i),
      ∀ (f : C(↥(Region p), X)) (hf : ∀ z, ∀ h, f ⟨(z,1),h⟩ = o),
      (read p f hf x w hw).Homotopic (read p f hf y v hv) := by
  have hx := path.source_mem
  obtain ⟨a,ha⟩ := path
  let u (b : I × I) := move r (p x) (p (a b.1)) (w b.2)
  have cu : Continuous u :=
    continuous (fun i => (cont i).comp (a.continuous.comp continuous_fst))
      (w.continuous.comp continuous_snd)
  have h (b : I × I) (i : A) : u b ≠ p (a b.1) i := by
    rw [← hole hr.1 (p x) (p (a b.1)) (hr.2.1 x hx) i]
    exact (inj hr.1 (hr.2.2.2 x hx _ (ha b.1))).ne (hw b.2 i)
  have endpt (s t : I) (ht : w t = 1) : u (s,t) = 1 := by
    change move r _ _ (w t) = 1
    rw [ht]
    exact aux _ _ (hr.2.2.1 x hx)
  let v : Path (1 : ℂ) 1 :=
    ⟨⟨fun t => u (1,t), cu.comp (continuous_const.prodMk continuous_id)⟩,
      endpt 1 0 w.source, endpt 1 1 w.target⟩
  have hv (t : I) (i : A) : v t ≠ p y i := by
    have he := h (1,t) i
    change u (1,t) ≠ p (a 1) i at he
    rwa [a.target] at he
  let L : C(I × I, ↥(Region p)) :=
    ⟨fun b => ⟨(a b.1,u b),h b⟩, ((a.continuous.comp continuous_fst).prodMk cu).subtype_mk _⟩
  refine ⟨v, hv, fun f hf => ⟨{
    toContinuousMap := f.comp L
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro t
    apply congrArg f
    apply Subtype.ext
    exact Prod.ext a.source (show u (0,t) = w t by simp [u, move, push])
  · intro t
    exact congrArg f (Subtype.ext (Prod.ext a.target rfl))
  · intro s t ht
    have wt : w t = 1 := by
      rcases ht with rfl | ht
      · exact w.source
      · rw [Set.mem_singleton_iff.mp ht, w.target]
    have hu := endpt s t wt
    have he : (a s,(1 : ℂ)) ∈ Region p := by rw [← hu]; exact h (s,t)
    have hw' : (x,(1 : ℂ)) ∈ Region p := by rw [← wt]; exact hw t
    refine Eq.trans ?_ ((hf _ he).trans ((hf _ hw').symm.trans ?_))
    · exact congrArg f (Subtype.ext (Prod.ext rfl hu))
    · exact congrArg f (Subtype.ext (Prod.ext rfl wt.symm))

include cont sep away in
/-- A loop in one fibre gives a loop in any other fibre. The same
destination loop works simultaneously for every continuous projection
constant on the section. No bound on the size of the base is used. -/
theorem carry [LocallyPathConnectedSpace T] [PreconnectedSpace T] (o : X)
    (x y : T) (w : Path (1 : ℂ) 1) (hw : ∀ t i, w t ≠ p x i) :
    ∃ (v : Path (1 : ℂ) 1) (hv : ∀ t i, v t ≠ p y i),
      ∀ (f : C(↥(Region p), X)) (hf : ∀ z, ∀ h, f ⟨(z,1),h⟩ = o),
        (read p f hf x w hw).Homotopic (read p f hf y v hv) := by
  let G (z : T) := ∃ (v : Path (1 : ℂ) 1) (hv : ∀ t i, v t ≠ p z i),
      ∀ (f : C(↥(Region p), X)) (hf : ∀ s, ∀ h, f ⟨(s,1),h⟩ = o),
        (read p f hf x w hw).Homotopic (read p f hf z v hv)
  have step {U : Set T} {r : ℝ} (hr : Patch p U r)
      {a b : T} (k : JoinedIn U a b) (ga : G a) : G b := by
    obtain ⟨u,hu,hu'⟩ := ga
    obtain ⟨v,hv,hv'⟩ := sweep (o := o) p cont hr k u hu
    exact ⟨v,hv,fun f hf => (hu' f hf).trans (hv' f hf)⟩
  have hg : IsLocallyConstant G := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
    obtain ⟨U,hU,r,hr⟩ := patch p cont sep away z
    filter_upwards [pathComponentIn_mem_nhds hU] with b (k : JoinedIn U z b)
    exact propext ⟨step hr k.symm, step hr k⟩
  change G y
  rw [hg.apply_eq_of_preconnectedSpace y x]
  exact ⟨w,hw,fun _ _ => Path.Homotopic.refl _⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.HoleMotion
