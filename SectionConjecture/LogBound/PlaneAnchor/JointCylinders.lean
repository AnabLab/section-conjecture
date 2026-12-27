import SectionConjecture.LogBound.PlaneAnchor.NeckTests
import Mathlib.Topology.CompactOpen

/-!
# The simultaneous collar data from individually placed cylinders

The exterior marks at the two ends already include the prescribed gluing
phase. Equal edge and circle coordinates therefore refer to exactly the
same exterior point in the two fibres. On the central fibre a single
point on each middle circle suffices to identify the node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open Set
open scoped unitInterval

variable {E O X Y : Type} [TopologicalSpace E] [TopologicalSpace O]
    [TopologicalSpace X] [TopologicalSpace Y]

/-- The radius of the middle circle in the central cone parametrization. -/
def waistTime : I :=
  ⟨1 / 2, (half_pos zero_lt_one).le, (half_lt_self zero_lt_one).le⟩

/-- The inputs to the simultaneous collapse together with the exact seam
test. The three arguments for `collar_data` are `hn`, `hy` and `edge`. -/
structure CollarInputs (old : C(O, X)) (near : C(O, Y))
    (cone : C(E × I × Circle, X)) (neck : C(E × I × Circle, Y))
    (node : C(E, X)) (t : I) : Prop where
  ht : 0 < t
  ht' : t < 1
  hi : Function.Injective node
  ho : Function.Injective old
  ha : Function.Injective near
  hn : Function.Injective neck
  hmid : ∀ e z, cone (e, t, z) = node e
  hf : ∀ r s, cone r = cone s →
    r = s ∨ (r.1 = s.1 ∧ r.2.1 = t ∧ s.2.1 = t)
  seam : ∀ a r, near a = neck r ↔ old a = cone r
  hx : ∀ x, x ∈ range old ∨ x ∈ range cone
  hy : ∀ y, y ∈ range near ∨ y ∈ range neck
  edge : ∀ r, neck r ∈ range near ↔ r.2.1 = 0 ∨ r.2.1 = 1

omit [TopologicalSpace E] in
private lemma same_edge {n : E → C(I × Circle, Y)}
    (apart : ∀ i j, i ≠ j → Disjoint (range (n i)) (range (n j)))
    {i j : E} {r s : I × Circle} (h : n i r = n j s) : i = j := by
  by_contra hn
  exact Set.disjoint_left.mp (apart i j hn) ⟨r, h⟩ ⟨s, rfl⟩

variable [DiscreteTopology E]

/-- Combine the placed cylinders over the discrete set of edges. -/
def assemble (n : E → C(I × Circle, Y)) : C(E × I × Circle, Y) :=
  ContinuousMap.uncurry ⟨n, continuous_of_discreteTopology⟩

/-- Each slice recovers the original parametrized cylinder. -/
theorem collar_assemble (n : E → C(I × Circle, Y)) (e : E) :
    collar (assemble n) e = n e :=
  ContinuousMap.ext fun _ => rfl

private lemma assembled_cover (near : C(O, Y)) (n : E → C(I × Circle, Y))
    (cover : ∀ y, y ∈ range near ∨ ∃ e, y ∈ range (n e)) :
    ∀ y, y ∈ range near ∨ y ∈ range (assemble n) := by
  intro y
  rcases cover y with h | ⟨e, r, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨(e, r), hr⟩

/-- Use the per-edge injectivity and pinching laws of the placed cylinders.
The two endpoint labels are points of the same abstract exterior. No
independent injectivity or disjointness of these labels is needed. -/
theorem joint_inputs (old : C(O, X)) (near : C(O, Y))
    (c : E → C(I × Circle, X)) (n : E → C(I × Circle, Y)) (node : C(E, X))
    (ho : Function.Injective old) (ha : Function.Injective near)
    (smooth : ∀ e, Function.Injective (n e))
    (pinched : ∀ e {r s : I × Circle}, c e r = c e s ↔
      r = s ∨ (r.1 : ℝ) = 1 / 2 ∧ (s.1 : ℝ) = 1 / 2)
    (dc : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j)))
    (dn : ∀ i j, i ≠ j → Disjoint (range (n i)) (range (n j)))
    (centre : ∀ e, c e (waistTime, 1) = node e)
    (hx : ∀ x, x ∈ range old ∨ ∃ e, x ∈ range (c e))
    (hy : ∀ y, y ∈ range near ∨ ∃ e, y ∈ range (n e))
    (lower upper : E → Circle → O)
    (lo : ∀ e z, near (lower e z) = n e (0, z) ∧ old (lower e z) = c e (0, z))
    (up : ∀ e z, near (upper e z) = n e (1, z) ∧ old (upper e z) = c e (1, z))
    (oldEnds : ∀ e r, c e r ∈ range old → r.1 = 0 ∨ r.1 = 1)
    (nearEnds : ∀ e r, n e r ∈ range near → r.1 = 0 ∨ r.1 = 1) :
    CollarInputs old near (assemble c) (assemble n) node waistTime := by
  have ends (e : E) (r : I × Circle) (hr : r.1 = 0 ∨ r.1 = 1) :
      ∃ a, near a = n e r ∧ old a = c e r := by
    rcases r with ⟨u, z⟩
    change u = 0 ∨ u = 1 at hr
    rcases hr with rfl | rfl
    · exact ⟨lower e z, lo e z⟩
    · exact ⟨upper e z, up e z⟩
  refine ⟨(unitInterval.coe_pos (x := waistTime)).mp (half_pos zero_lt_one),
    (unitInterval.coe_lt_one (x := waistTime)).mp (half_lt_self zero_lt_one),
    ?_, ho, ha, ?_, ?_, ?_, ?_,
    assembled_cover old c hx, assembled_cover near n hy, ?_⟩
  · intro i j h
    exact same_edge dc ((centre i).trans (h.trans (centre j).symm))
  · rintro ⟨i, r⟩ ⟨j, s⟩ h
    change n i r = n j s at h
    have hij := same_edge dn h
    subst j
    exact Prod.ext rfl (smooth i h)
  · intro e z
    exact ((pinched e (r := (waistTime, z)) (s := (waistTime, 1))).mpr
      (Or.inr ⟨rfl, rfl⟩)).trans (centre e)
  · rintro ⟨i, r⟩ ⟨j, s⟩ h
    change c i r = c j s at h
    have hij := same_edge dc h
    subst j
    rcases (pinched i (r := r) (s := s)).mp h with hrs | ⟨hr, hs⟩
    · exact Or.inl (Prod.ext rfl hrs)
    · exact Or.inr ⟨rfl, Subtype.ext hr, Subtype.ext hs⟩
  · rintro a ⟨e, r⟩
    change near a = n e r ↔ old a = c e r
    constructor
    · intro h
      obtain ⟨b, hb, hb'⟩ := ends e r (nearEnds e r ⟨a, h⟩)
      exact (congrArg old (ha (h.trans hb.symm))).trans hb'
    · intro h
      obtain ⟨b, hb, hb'⟩ := ends e r (oldEnds e r ⟨a, h⟩)
      exact (congrArg near (ho (h.trans hb'.symm))).trans hb
  · rintro ⟨e, r⟩
    refine ⟨nearEnds e r, fun hr => ?_⟩
    obtain ⟨a, ha', -⟩ := ends e r hr
    exact ⟨a, ha'⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
