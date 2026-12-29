import SectionConjecture.LogBound.PlaneAnchor.SweptMark
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Filter
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped Topology unitInterval

/-- C2.5, C2.16, trperiod, Lemma `lem:gen`. Sweep the original smooth
fibre along a marked ray. If the projected sweep extends at zero, then
at every short cut its loops read the initial marked row inside any
prescribed tube around the limiting parametrized loop. -/
theorem carried_tube {H : Hall} {n Z : Type} [TopologicalSpace Z]
    (X : SchFT H.A) (m : Marking H n (Cell.single X) 1)
    (a : I → H.Mark) (ha : ContinuousOn a (Set.Ioi 0)) (view : X.X.pt ℂ → Z)
    (g : C(↥(Set.Ioi (0 : I)) × X.pt (H.seat (H.loc (a 1))), X.X.pt ℂ))
    (covers : ∀ t y, X.π.pt (g (t, y)) = H.seat (H.loc (a t.val)))
    (start : ∀ y, g (⟨1, by simp⟩, y) = y.val)
    (f : C(I × X.pt (H.seat (H.loc (a 1))), Z))
    (hf : ∀ (t : ↥(Set.Ioi (0 : I))) y, f (t.val, y) = view (g (t, y)))
    {x : X.pt (H.seat (H.loc (a 1)))} (γ : Path x x)
    (O : Set (I × Z)) (ho : IsOpen O) (hg : ∀ j, (j, f (0, γ j)) ∈ O) :
    ∀ᶠ t in 𝓝[>] (0 : I), ∃ (y : X.pt (H.seat (H.loc (a t)))) (δ : Path y y),
      (∀ j, (j, view (δ j).val) ∈ O) ∧ ∀ k,
        loopValue δ (Cell.singleB _ ℚ 1 X (m.b (a t) k)) =
          loopValue γ (Cell.singleB _ ℚ 1 X (m.b (a 1) k)) := by
  have hΦ : Continuous fun p : I × I => (p.2, f (p.1, γ p.2)) := by fun_prop
  have tube : ∀ᶠ t in 𝓝 (0 : I), ∀ j ∈ (Set.univ : Set I), (j, f (t, γ j)) ∈ O :=
    isCompact_univ.eventually_forall_of_forall_eventually fun j _ =>
      hΦ.continuousAt.eventually_mem (ho.mem_nhds (hg j))
  filter_upwards [nhdsWithin_le_nhds tube, self_mem_nhdsWithin] with t htO ht
  have hpos (r : I) : max t r ∈ Set.Ioi (0 : I) := lt_of_lt_of_le ht (le_max_left t r)
  let τ : C(I, ↥(Set.Ioi (0 : I))) :=
    ⟨fun r => ⟨max t r, hpos r⟩, (continuous_const.max continuous_id).subtype_mk _⟩
  let t' : ↥(Set.Ioi (0 : I)) := ⟨t, ht⟩
  have hτ0 : τ 0 = t' := Subtype.ext (max_eq_left unitInterval.nonneg')
  have hτ1 : τ 1 = ⟨1, by simp⟩ := Subtype.ext (max_eq_right unitInterval.le_one')
  let y : X.pt (H.seat (H.loc (a t))) := ⟨g (t', x), covers t' x⟩
  let δ : Path y y :=
    { toFun := fun j => ⟨g (t', γ j), covers t' (γ j)⟩
      continuous_toFun :=
        (g.continuous.comp (continuous_const.prodMk γ.continuous)).subtype_mk _
      source' := Subtype.ext (congrArg (fun z => g (t', z)) γ.source)
      target' := Subtype.ext (congrArg (fun z => g (t', z)) γ.target) }
  refine ⟨y, δ, fun j => ?_, fun k => ?_⟩
  · have h1 : view (δ j).val = f (t, γ j) := (hf t' (γ j)).symm
    rw [h1]
    exact htO j trivial
  · let b : C(I, H.Mark) :=
      ⟨fun r => a (max t r), ha.comp_continuous (continuous_const.max continuous_id) hpos⟩
    let F : C(I × I, X.X.pt ℂ) :=
      ⟨fun p => g (τ p.1, γ p.2), g.continuous.comp ((τ.continuous.comp continuous_fst).prodMk
        (γ.continuous.comp continuous_snd))⟩
    refine swept_mark m b (s := a t) (t := a 1) (congrArg (fun z => a z.val) hτ0)
      (congrArg (fun z => a z.val) hτ1) δ γ F (fun r u => covers (τ r) (γ u)) (fun u => ?_)
      (fun u => ?_) (fun r => ?_) k
    · show g (τ 0, γ u) = g (t', γ u)
      rw [hτ0]
    · show g (τ 1, γ u) = (γ u).val
      rw [hτ1]
      exact start (γ u)
    · show g (τ r, γ 1) = g (τ r, γ 0)
      rw [γ.source, γ.target]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
