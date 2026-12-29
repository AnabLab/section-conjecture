import SectionConjecture.LogBound.PlaneAnchor.NodalWeights

/-!
# The component test in the continued marking

The adapted collapse is exact over the rationals. A central class
vanishes on the normalization precisely when its component readings
are zero. Transport both tests by the change of marking used for the
logarithm.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitWeight

open Matrix Module Smoothing OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

local notation "φ" => algebraMap ℚ ℂ

private theorem complex_exact {n c : Type} [Fintype n] [Fintype c]
    (D : Matrix n n ℚ) (A : Matrix n c ℚ)
    (h : LinearMap.range A.mulVecLin = LinearMap.ker D.mulVecLin) :
    LinearMap.range (A.map φ).mulVecLin = LinearMap.ker (D.map φ).mulVecLin := by
  have hz : D * A = 0 := by
    classical
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact LinearMap.mem_ker.mp (h.le ⟨_, rfl⟩ : A.mulVecLin (Pi.single i 1) ∈ _)
  refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_ker_iff.mpr ?_) ?_
  · rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, hz, Matrix.map_zero _ (map_zero _),
      Matrix.mulVecLin_zero]
  · have hk := D.mulVecLin.finrank_range_add_finrank_ker
    have ht := (D.map φ).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, ← h, ← Matrix.rank, Module.finrank_pi] at hk
    rw [← Matrix.rank, Matrix.rank_map, Module.finrank_pi] at ht
    rw [← Matrix.rank, Matrix.rank_map]
    omega

variable {G I c : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    [Fintype c]

local notation "N" => G ⊕ I ⊕ G

/-- On the adapted rows use exactly the component coordinates. -/
theorem graph_test (p : G → ℤ) (A : Matrix (N) c ℚ)
    (h : LinearMap.range A.mulVecLin = LinearMap.ker (logRows I p).mulVecLin)
    (W : Submodule ℂ (c → ℂ))
    (test : ∀ v, v ∈ W ↔ ∀ i : I, (A.map φ *ᵥ v) (.inr (.inl i)) = 0) :
    W.map (A.map φ).mulVecLin = LinearMap.range ((logRows I p).map φ).mulVecLin := by
  let D := ((logRows I p).map φ).mulVecLin
  have im := complex_exact _ _ h
  have waist (x : N → ℂ) : x ∈ LinearMap.ker D ↔ ∀ g, x (.inl g) = 0 := by
    change x ∈ weight ((logRows I p).map φ).mulVecLin 1 ↔ _
    rw [Smoothing.logRows_weight]
    simp [std, Sum.forall]
  have graph (x : N → ℂ) :
      x ∈ LinearMap.range D ↔ (∀ g, x (.inl g) = 0) ∧ (∀ i, x (.inr (.inl i)) = 0) := by
    change x ∈ weight ((logRows I p).map φ).mulVecLin 0 ↔ _
    rw [Smoothing.logRows_weight]
    simp [std, Sum.forall]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (graph _).mpr ⟨(waist _).mp (im.le ⟨v, rfl⟩), (test v).mp hv⟩
  · intro hx
    obtain ⟨h₁, h₂⟩ := (graph _).mp hx
    obtain ⟨v, rfl⟩ := im.ge ((waist _).mpr h₁)
    exact ⟨v, (test v).mpr h₂, rfl⟩

/-- The same rational continuation sends both the kernel and the
graph to the spaces used to construct the continued plane fibre. -/
theorem collapse_graph (p : G → ℤ) (A B : Matrix (N) c ℚ)
    (D : Matrix (N) (N) ℚ) (g : GL (N) ℚ)
    (hD : g.val * logRows I p * g.inv = D) (hb : g.val * A = B)
    (h : LinearMap.range A.mulVecLin = LinearMap.ker (logRows I p).mulVecLin)
    (W : Submodule ℂ (c → ℂ))
    (test : ∀ v, v ∈ W ↔ ∀ i : I, (A.map φ *ᵥ v) (.inr (.inl i)) = 0) :
    LinearMap.range (B.map φ).mulVecLin = LinearMap.ker (D.map φ).mulVecLin ∧
    W.map (B.map φ).mulVecLin = LinearMap.range (D.map φ).mulVecLin := by
  rw [← hb, Matrix.map_mul, Matrix.mulVecLin_mul, LinearMap.range_comp, Submodule.map_comp,
    complex_exact _ _ h, graph_test p A h W test]
  exact ⟨in_marking _ _ _ hD 1, in_marking _ _ _ hD 0⟩

end SectionConjecture.LogBound.PlaneAnchor.LimitWeight
