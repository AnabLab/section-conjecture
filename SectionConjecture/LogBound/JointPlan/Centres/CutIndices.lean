import SectionConjecture.LogBound.JointPlan.Centres.AdaptedCuts

/-!
# One integral multiplier for all weight cuts

For #2720 and #3672, doubt 5. Use this once for the prescribed coordinates
and once for the quotient by the restriction. Rational lifting at each
cut suffices. Both index bounds concern the original lattices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice

variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M]

private theorem clear_one (C F : Submodule ℤ M)
    (h : ∀ y ∈ C, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • y ∈ F) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ C, (n : ℤ) • y ∈ F := by
  classical
  obtain ⟨G, hG, hC⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian C)
  have hs : G ⊆ C := by rw [← hC]; exact Submodule.subset_span
  choose m hm hmF using fun y : G => h y (hs y.property)
  let := hG.fintype
  let n := ∏ y, m y
  refine ⟨n, Finset.prod_pos fun i _ => hm i, ?_⟩
  change C ≤ F.comap ((n : ℤ) • LinearMap.id)
  rw [← hC, Submodule.span_le]
  intro y hy
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (⟨y,hy⟩ : G))
  change (n : ℤ) • y ∈ F
  rw [show n = _ from hk, Nat.cast_mul, mul_comm, mul_smul]
  exact F.smul_mem _ (hmF ⟨y,hy⟩)

/-- A positive integer chosen before all cuts. The index set itself
need not be finite, only the list of pairs of submodules. -/
theorem clear_cuts {ι : Type} (C F : ι → Submodule ℤ M)
    (finite : (Set.range fun t => (C t, F t)).Finite)
    (h : ∀ t, ∀ y ∈ C t, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • y ∈ F t) :
    ∃ n : ℕ, 0 < n ∧ ∀ t,
      (C t).map ((n : ℤ) • LinearMap.id) ≤ F t := by
  classical
  let U := Set.range fun t => (C t, F t)
  have step (p : U) : ∃ n : ℕ, 0 < n ∧ ∀ y ∈ p.val.1, (n : ℤ) • y ∈ p.val.2 := by
    obtain ⟨t, ht⟩ := p.property
    rw [← ht]
    exact clear_one _ _ (h t)
  choose m hm hmF using step
  let : Fintype U := finite.fintype
  let n := ∏ p, m p
  refine ⟨n, Finset.prod_pos fun i _ => hm i, fun t => ?_⟩
  rw [Submodule.map_le_iff_le_comap]
  intro y hy
  let p : U := ⟨(C t, F t), t, rfl⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ p)
  change (n : ℤ) • y ∈ F t
  rw [show n = _ from hk, Nat.cast_mul, mul_comm, mul_smul]
  exact (F t).smul_mem _ (hmF p y hy)

/-- In the weight calculation, two cuts with the same set of included
weights have the same image and the same prescribed target. The single
integer obtained here works even for thresholds outside the weight range. -/
theorem clear_weight_cuts {I : Type} [Finite I] (μ : I → ℝ)
    (C F : ℝ → Submodule ℤ M)
    (step : ∀ t u, (∀ i, μ i ≤ t ↔ μ i ≤ u) → C t = C u ∧ F t = F u)
    (h : ∀ t, ∀ y ∈ C t, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • y ∈ F t) :
    ∃ n : ℕ, 0 < n ∧ ∀ t,
      (C t).map ((n : ℤ) • LinearMap.id) ≤ F t := by
  classical
  apply clear_cuts C F _ h
  let g : ℝ → Set I := fun t => {i | μ i ≤ t}
  let u (s : Set.range g) : ℝ := s.property.choose
  refine (Set.finite_range fun s => (C (u s), F (u s))).subset ?_
  rintro _ ⟨t, rfl⟩
  let s : Set.range g := ⟨g t, t, rfl⟩
  have he : g (u s) = g t := s.property.choose_spec
  obtain ⟨hc,hf⟩ := step (u s) t fun i => Set.ext_iff.mp he i
  exact ⟨s, Prod.ext hc hf⟩

end SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
