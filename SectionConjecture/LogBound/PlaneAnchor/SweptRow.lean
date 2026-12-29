import SectionConjecture.LogBound.PlaneAnchor.SweptMark
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UnitInterval

/-!
# One marked row along a short radial family of loops

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. A family of loops on
the positive part of a short ray has a fixed marked row. An extension in
ambient coordinates suffices to control the loops at the central fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Filter Matrix
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped Topology unitInterval

/-- A positive shortening preserves the right-hand germ at zero. -/
theorem map_short_ray {ε : I} (hε : 0 < ε) :
    Filter.map (fun t : I => ε * t) (𝓝[>] (0 : I)) = 𝓝[>] (0 : I) := by
  apply Filter.ext
  intro s
  rw [Filter.mem_map, mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one : (0 : I) < 1),
    mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one : (0 : I) < 1)]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨ε * r, mul_pos hε hr, ?_⟩
    intro t ht
    have he : 0 < (ε : ℝ) := unitInterval.coe_pos.mpr hε
    have hte : (t : ℝ) ≤ (ε : ℝ) :=
      Subtype.coe_le_coe.mpr (ht.2.le.trans unitInterval.mul_le_left)
    let u : I := ⟨(t : ℝ) / (ε : ℝ), unitInterval.div_mem t.property.1 ε.property.1 hte⟩
    have hu : u ∈ Set.Ioo (0 : I) r := by
      refine ⟨unitInterval.coe_pos.mp (div_pos (unitInterval.coe_pos.mpr ht.1) he), ?_⟩
      change (t : ℝ) / (ε : ℝ) < (r : ℝ)
      rw [div_lt_iff₀ he, mul_comm]
      exact ht.2
    have eq : ε * u = t := Subtype.ext (mul_div_cancel₀ (t : ℝ) he.ne')
    exact eq ▸ (h hu : ε * u ∈ s)
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, ?_⟩
    intro t ht
    exact h ⟨mul_pos hε ht.1, unitInterval.mul_le_right.trans_lt ht.2⟩

set_option maxHeartbeats 400000 in
/-- The row in coordinates changed by `A` reads on all the positive loops.
In the original time variable it is represented in every open tube about
the projected central loop, eventually as time tends to zero from the right. -/
theorem swept_row {H : Hall} {n Z : Type} [Fintype n] [DecidableEq n] [TopologicalSpace Z]
    (X : SchFT H.A) (m : Marking H n (Cell.single X) 1)
    (a : I → H.Mark) (ha : ContinuousOn a (Set.Ioi 0))
    {ε : I} (hε : 0 < ε) (A : GL n ℚ) (view : X.X.pt ℂ → Z)
    (g : C(↥(Set.Ioi (0 : I)) × I, X.X.pt ℂ))
    (covers : ∀ t j, X.π.pt (g (t, j)) = H.seat (H.loc (a (ε * t.val))))
    (closed : ∀ t, g (t, 1) = g (t, 0))
    (f : C(I × I, Z))
    (hf : ∀ (t : ↥(Set.Ioi (0 : I))) j, f (t.val, j) = view (g (t, j))) :
    ∃ row : n → ℚ,
      (∀ (t : ↥(Set.Ioi (0 : I))) {x : X.pt (H.seat (H.loc (a (ε * t.val))))}
        (δ : Path x x), (∀ j, (δ j).val = g (t, j)) →
        ∀ k, loopValue δ (Cell.singleB _ ℚ 1 X (m.b (a (ε * t.val)) k)) =
          (row ᵥ* A.val) k) ∧
      ∀ O : Set (I × Z), IsOpen O → (∀ j, (j, f (0, j)) ∈ O) →
        ∀ᶠ l in 𝓝[>] (0 : I), ∃ (x : X.pt (H.seat (H.loc (a l)))) (δ : Path x x),
          (∀ j, (j, view (δ j).val) ∈ O) ∧
          ∀ k, loopValue δ (Cell.singleB _ ℚ 1 X (m.b (a l) k)) = (row ᵥ* A.val) k := by
  have loops (t : ↥(Set.Ioi (0 : I))) :
      ∃ (x : X.pt (H.seat (H.loc (a (ε * t.val))))) (δ : Path x x),
        ∀ j, (δ j).val = g (t, j) := by
    have cg : Continuous (fun j : I => g (t, j)) :=
      g.continuous.comp (continuous_const.prodMk continuous_id)
    refine ⟨⟨g (t, 0), covers t 0⟩,
      ⟨⟨fun j => ⟨g (t, j), covers t j⟩, cg.subtype_mk _⟩,
        rfl, Subtype.ext (closed t)⟩, fun j => rfl⟩
  let last : ↥(Set.Ioi (0 : I)) := ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  obtain ⟨y, γ, hγ⟩ := loops last
  let v : n → ℚ := fun k =>
    loopValue γ (Cell.singleB _ ℚ 1 X (m.b (a (ε * last.val)) k))
  let row := v ᵥ* A.inv
  have undo : row ᵥ* A.val = v := by
    unfold row
    rw [Matrix.vecMul_vecMul, A.inv_val, Matrix.vecMul_one]
  have read (t : ↥(Set.Ioi (0 : I))) {x : X.pt (H.seat (H.loc (a (ε * t.val))))}
      (δ : Path x x) (hδ : ∀ j, (δ j).val = g (t, j)) (k : n) :
      loopValue δ (Cell.singleB _ ℚ 1 X (m.b (a (ε * t.val)) k)) = (row ᵥ* A.val) k := by
    have hp : 0 < t.val := t.property
    let b : C(I, ↥(Set.Ioi (0 : I))) :=
      ⟨fun r => ⟨max t.val r, hp.trans_le (le_max_left _ _)⟩,
        (continuous_const.max continuous_id).subtype_mk _⟩
    have h₀ : b 0 = t := Subtype.ext (max_eq_left hp.le)
    have h₁ : b 1 = last := Subtype.ext (max_eq_right (show t.val ≤ 1 from le_top))
    have cs : Continuous (fun r => ε * (b r).val) :=
      continuous_const.mul (continuous_subtype_val.comp b.continuous)
    let mark : C(I, H.Mark) := ⟨fun r => a (ε * (b r).val),
      ha.comp_continuous cs (fun r => mul_pos hε (b r).property)⟩
    let F : C(I × I, X.X.pt ℂ) := ⟨fun p => g (b p.1, p.2),
      g.continuous.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    rw [undo]
    exact swept_mark m mark
      (congrArg (fun r : ↥(Set.Ioi (0 : I)) => a (ε * r.val)) h₀)
      (congrArg (fun r : ↥(Set.Ioi (0 : I)) => a (ε * r.val)) h₁)
      δ γ F (fun r j => covers (b r) j)
      (fun j => (congrArg (fun r => g (r, j)) h₀).trans (hδ j).symm)
      (fun j => (congrArg (fun r => g (r, j)) h₁).trans (hγ j).symm)
      (fun r => closed (b r)) k
  refine ⟨row, ?_, ?_⟩
  · intro t x δ hδ k
    exact read t δ hδ k
  intro O ho hg
  have near := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : I))
    (P := fun t j : I => (j, f (t, j)) ∈ O)
    (fun j _ => (ho.preimage (continuous_snd.prodMk f.continuous)).mem_nhds (hg j))
  rw [← map_short_ray hε, Filter.eventually_map]
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with l hl hn
  let t : ↥(Set.Ioi (0 : I)) := ⟨l, hl⟩
  obtain ⟨x, δ, hδ⟩ := loops t
  refine ⟨x, δ, fun j => ?_, read t δ hδ⟩
  change (j, view (δ j).val) ∈ O
  rw [hδ, ← hf]
  exact hn j (Set.mem_univ j)

section

variable {H : Hall} {n Z : Type} [Fintype n] [DecidableEq n] [TopologicalSpace Z]
    (X : SchFT H.A) (m : Marking H n (Cell.single X) 1)
    (a : I → H.Mark) (view : X.X.pt ℂ → Z) (f₀ : I → Z)
    (P : I → (n → ℚ) → Prop)

/-- A family of loops for positive times with a continuous projection down
to time zero. At each positive time test the readings on the actual loop.
No comparison of the different marked fibres is part of this condition. -/
def SweepsTo : Prop :=
  ∃ ε : I, 0 < ε ∧ ∃ (g : C(↥(Set.Ioi (0 : I)) × I, X.X.pt ℂ)) (f : C(I × I, Z)),
    (∀ t j, X.π.pt (g (t, j)) = H.seat (H.loc (a (ε * t.val)))) ∧
    (∀ t, g (t, 1) = g (t, 0)) ∧
    (∀ (t : ↥(Set.Ioi (0 : I))) j, f (t.val, j) = view (g (t, j))) ∧
    (∀ j, f (0, j) = f₀ j) ∧
    ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
      ∃ (x : X.pt (H.seat (H.loc (a (ε * t))))) (δ : Path x x),
        (∀ j, (δ j).val = g (⟨t, ht⟩, j)) ∧
        P (ε * t) (fun k => loopValue δ (Cell.singleB _ ℚ 1 X (m.b (a (ε * t)) k)))

/-- The comparison of markings and the open-tube condition are consequences
of a single continuous sweep. -/
theorem SweepsTo.row (h : SweepsTo X m a view f₀ P)
    (ha : ContinuousOn a (Set.Ioi 0)) (A : GL n ℚ) :
    ∃ row : n → ℚ, (∀ᶠ t in 𝓝[>] (0 : I), P t (row ᵥ* A.val)) ∧
      ∀ O : Set (I × Z), IsOpen O → (∀ j, (j, f₀ j) ∈ O) →
        ∀ᶠ l in 𝓝[>] (0 : I), ∃ (x : X.pt (H.seat (H.loc (a l)))) (δ : Path x x),
          (∀ j, (j, view (δ j).val) ∈ O) ∧
          ∀ k, loopValue δ (Cell.singleB _ ℚ 1 X (m.b (a l) k)) = (row ᵥ* A.val) k := by
  obtain ⟨ε, hε, g, f, covers, closed, proj, init, tests⟩ := h
  obtain ⟨row, same, tube⟩ := swept_row X m a ha hε A view g covers closed f proj
  refine ⟨row, ?_, fun O ho near => tube O ho (fun j => by rw [init]; exact near j)⟩
  rw [← map_short_ray hε, Filter.eventually_map]
  filter_upwards [self_mem_nhdsWithin, tests] with t ht test
  obtain ⟨x, δ, eq, hP⟩ := test ht
  rw [← funext (same ⟨t, ht⟩ δ eq)]
  exact hP

end

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
