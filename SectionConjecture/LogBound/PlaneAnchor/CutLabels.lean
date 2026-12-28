import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Properness of the cut exterior and its marked seams

This is C2 step 5 of the plan on issue #2721 (issue #3470). Over a neighbourhood `K` of zero with
compact preimage, the strict interiors of finitely many disjoint node boxes are deleted from the
total family. The remaining cut exterior is compact, hence proper over the base. Near each of its
points over zero, either no box is present, or membership in the exterior and all boundary labels
are read off from a single branch coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Set Filter Topology

variable {X B E A : Type}

/-- Branch coordinates after division by the two nonzero cuts. -/
def cutAxis (d : Bool) (w : ℂ × ℂ) : ℂ := bif d then w.2 else w.1

/-- A closed patch over the chosen base neighbourhood. -/
def cutBox (p : X → B) (K : Set B) (U : Set X) (z : X → ℂ × ℂ) : Set X :=
  {x | p x ∈ K ∧ x ∈ U ∧ ‖z x‖ ≤ 1}

/-- Only points strictly inside both coordinate discs are deleted. -/
def cutExterior (p : X → B) (K : Set B) (U : E → Set X) (z : E → X → ℂ × ℂ) : Set X :=
  (p ⁻¹' K) \ ⋃ i, {x | x ∈ U i ∧ ‖z i x‖ < 1}

namespace CutLabels

/-- The maximum norm in terms of a selected coordinate and the other one. -/
theorem norm_eq_max (d : Bool) (w : ℂ × ℂ) : ‖w‖ = max ‖cutAxis d w‖ ‖cutAxis (!d) w‖ := by
  cases d
  · exact Prod.norm_def w
  · exact (Prod.norm_def w).trans (max_comm _ _)

/-- The coordinate product does not depend on which branch is selected. -/
theorem cutAxis_mul (d : Bool) (w : ℂ × ℂ) : cutAxis d w * cutAxis (!d) w = w.1 * w.2 := by
  cases d
  · rfl
  · exact mul_comm _ _

/-- Two points agree if both their branch coordinates do. -/
theorem ext_cutAxis (d : Bool) {v w : ℂ × ℂ} (h : cutAxis d v = cutAxis d w)
    (h' : cutAxis (!d) v = cutAxis (!d) w) : v = w := by
  cases d
  · exact Prod.ext h h'
  · exact Prod.ext h' h

/-- Each branch coordinate is continuous. -/
theorem continuous_cutAxis (d : Bool) : Continuous (cutAxis d) := by
  cases d
  · exact continuous_fst
  · exact continuous_snd

/-- A point of norm one with vanishing coordinate product has one coordinate of norm one, and
its other coordinate is zero. -/
theorem exists_branch {w : ℂ × ℂ} (hn : ‖w‖ = 1) (h0 : w.1 * w.2 = 0) :
    ∃ d, ‖cutAxis d w‖ = 1 ∧ cutAxis (!d) w = 0 := by
  rcases mul_eq_zero.mp h0 with h | h
  · refine ⟨true, ?_, h⟩
    simpa [cutAxis, Prod.norm_def, h] using hn
  · refine ⟨false, ?_, h⟩
    simpa [cutAxis, Prod.norm_def, h] using hn

end CutLabels

open CutLabels in
/-- On the central exterior every germ is either disjoint from all
labels or has membership and all labels determined by one coordinate. -/
theorem cut_labels [TopologicalSpace X] [T2Space X] [TopologicalSpace B] [T2Space B]
    [Zero B] [Finite E] (p : X → B) (hp : Continuous p) (K : Set B)
    (hK : K ∈ 𝓝 (0 : B)) (hc : IsCompact (p ⁻¹' K))
    (U : E → Set X) (z : E → X → ℂ × ℂ) (q : E → B → ℂ)
    (op : ∀ i, IsOpen (U i)) (cz : ∀ i, ContinuousOn (z i) (U i))
    (zero : ∀ i, q i 0 = 0)
    (eqn : ∀ i x, x ∈ U i → (z i x).1 * (z i x).2 = q i (p x))
    (box : ∀ i, IsCompact (cutBox p K (U i) (z i)))
    (inj : ∀ i, InjOn (fun x => (p x, z i x)) (cutBox p K (U i) (z i)))
    (apart : ∀ i j, i ≠ j → Disjoint (cutBox p K (U i) (z i)) (cutBox p K (U j) (z j)))
    (boundary : E × Bool → B → A → X) (phase : E × Bool → A → ℂ)
    (unit : ∀ i a, ‖phase i a‖ = 1)
    (rim : ∀ i b, b ∈ K → ∀ a,
      let x := boundary i b a
      p x = b ∧ x ∈ cutBox p K (U i.1) (z i.1) ∧ cutAxis i.2 (z i.1 x) = phase i a) :
    let O := cutExterior p K U z
    IsCompact O ∧ IsProperMap (fun x : O => p x.val) ∧
    (∀ i b, b ∈ K → ∀ a, boundary i b a ∈ O ∧ p (boundary i b a) = b) ∧
    ∀ x ∈ O, p x = 0 →
      (∀ᶠ y in 𝓝 x, y ∈ O ∧ ∀ j a, y ≠ boundary j (p y) a) ∨
      ∃ i : E × Bool, x ∈ U i.1 ∧ ‖cutAxis i.2 (z i.1 x)‖ = 1 ∧
        ∀ᶠ y in 𝓝 x, y ∈ U i.1 ∧
          (y ∈ O ↔ 1 ≤ ‖cutAxis i.2 (z i.1 y)‖) ∧
          ∀ j a, y = boundary j (p y) a ↔ j = i ∧ cutAxis i.2 (z i.1 y) = phase i a := by
  intro O
  have hO : ∀ y, y ∈ O ↔ p y ∈ K ∧ ∀ i, ¬(y ∈ U i ∧ ‖z i y‖ < 1) := by
    intro y
    simp only [O, cutExterior, Set.mem_sdiff, mem_preimage, mem_iUnion, mem_ofPred_eq, not_exists]
  have hopen : ∀ i, IsOpen {x | x ∈ U i ∧ ‖z i x‖ < 1} := fun i =>
    (cz i).norm.isOpen_inter_preimage (op i) isOpen_Iio
  have hcomp : IsCompact O := hc.diff (isOpen_iUnion hopen)
  -- a point of one box lies in no other box
  have same : ∀ {i j y}, y ∈ cutBox p K (U i) (z i) → y ∈ cutBox p K (U j) (z j) → i = j := by
    intro i j y hi hj
    by_contra hij
    exact disjoint_left.mp (apart i j hij) hi hj
  refine ⟨hcomp, ?_, ?_, ?_⟩
  · have : CompactSpace O := isCompact_iff_compactSpace.mp hcomp
    exact (hp.comp continuous_subtype_val).isProperMap
  · intro i b hb a
    obtain ⟨h1, h2, h3⟩ := rim i b hb a
    refine ⟨(hO _).mpr ⟨h2.1, fun j hj => ?_⟩, h1⟩
    obtain rfl : i.1 = j := same h2 ⟨h2.1, hj.1, hj.2.le⟩
    have h4 := (le_max_left _ _).trans_eq (norm_eq_max i.2 (z i.1 (boundary i b a))).symm
    rw [h3, unit] at h4
    exact absurd hj.2 h4.not_gt
  · intro x hx hx0
    have hpK : ∀ᶠ y in 𝓝 x, p y ∈ K := hp.continuousAt (by rwa [hx0])
    have hmiss : ∀ᶠ y in 𝓝 x, ∀ j, x ∉ cutBox p K (U j) (z j) →
        y ∉ cutBox p K (U j) (z j) := by
      refine eventually_all.mpr fun j => ?_
      by_cases hj : x ∈ cutBox p K (U j) (z j)
      · exact Eventually.of_forall fun y h => absurd hj h
      · exact ((box j).isClosed.isOpen_compl.eventually_mem hj).mono fun y hy _ => hy
    by_cases hex : ∃ e, x ∈ cutBox p K (U e) (z e)
    · right
      obtain ⟨e, he⟩ := hex
      have hn : ‖z e x‖ = 1 :=
        he.2.2.antisymm (not_lt.mp fun h => ((hO x).mp hx).2 e ⟨he.2.1, h⟩)
      obtain ⟨d, hd, hd'⟩ := exists_branch hn (by rw [eqn e x he.2.1, hx0, zero])
      refine ⟨(e, d), he.2.1, hd, ?_⟩
      have hUe : ∀ᶠ y in 𝓝 x, y ∈ U e := (op e).eventually_mem he.2.1
      have hoth : ∀ᶠ y in 𝓝 x, ‖cutAxis (!d) (z e y)‖ < 1 := by
        have hcont : ContinuousAt (fun y => ‖cutAxis (!d) (z e y)‖) x :=
          ((continuous_cutAxis (!d)).continuousAt.comp
            ((cz e).continuousAt ((op e).mem_nhds he.2.1))).norm
        exact hcont.eventually_lt continuousAt_const (by simp [hd'])
      filter_upwards [hpK, hmiss, hUe, hoth] with y hyK hym hyU hyo
      -- the only box that can contain `y` is that of `e`
      have only : ∀ {j}, y ∈ cutBox p K (U j) (z j) → j = e := by
        intro j hj
        by_contra hje
        exact hym j (fun h => hje (same h he)) hj
      refine ⟨hyU, ?_, ?_⟩
      · rw [hO]
        constructor
        · rintro ⟨-, h⟩
          by_contra hlt
          exact h e ⟨hyU, by rw [norm_eq_max d]; exact max_lt (not_le.mp hlt) hyo⟩
        · refine fun h => ⟨hyK, fun j hj => ?_⟩
          obtain rfl := only ⟨hyK, hj.1, hj.2.le⟩
          exact absurd hj.2 (h.trans
            ((le_max_left _ _).trans_eq (norm_eq_max d (z j y)).symm)).not_gt
      · intro j a
        constructor
        · intro hy
          obtain ⟨-, h2, h3⟩ := rim j (p y) hyK a
          rw [← hy] at h2 h3
          obtain ⟨j, c⟩ := j
          obtain rfl : j = e := only h2
          obtain rfl : c = d := by
            by_contra hcd
            rw [← Bool.eq_not_of_ne hcd] at hyo
            exact hyo.ne ((congrArg norm h3).trans (unit _ a))
          exact ⟨rfl, h3⟩
        · rintro ⟨rfl, hya⟩
          obtain ⟨h1, h2, h3⟩ := rim (e, d) (p y) hyK a
          have hy1 : ‖cutAxis d (z e y)‖ = 1 := (congrArg norm hya).trans (unit _ a)
          have hybox : y ∈ cutBox p K (U e) (z e) :=
            ⟨hyK, hyU, by rw [norm_eq_max d]; exact max_le hy1.le hyo.le⟩
          have hsel : cutAxis d (z e y) = cutAxis d (z e (boundary (e, d) (p y) a)) :=
            hya.trans h3.symm
          have hne : cutAxis d (z e y) ≠ 0 := norm_ne_zero_iff.mp (by simp [hy1])
          have hprod : cutAxis d (z e y) * cutAxis (!d) (z e y) =
              cutAxis d (z e y) * cutAxis (!d) (z e (boundary (e, d) (p y) a)) := by
            conv_rhs => rw [hsel]
            rw [cutAxis_mul, cutAxis_mul, eqn e y hyU, eqn e _ h2.2.1, h1]
          exact inj e hybox h2
            (Prod.ext h1.symm (ext_cutAxis d hsel (mul_left_cancel₀ hne hprod)))
    · left
      filter_upwards [hpK, hmiss] with y hyK hym
      have hno : ∀ j, y ∉ cutBox p K (U j) (z j) := fun j => hym j fun h => hex ⟨j, h⟩
      refine ⟨(hO y).mpr ⟨hyK, fun j hj => hno j ⟨hyK, hj.1, hj.2.le⟩⟩, fun j a hy => ?_⟩
      have h2 := (rim j (p y) hyK a).2.1
      rw [← hy] at h2
      exact hno j.1 h2

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
