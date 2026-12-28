import SectionConjecture.LogBound.PlaneAnchor.FiniteRoute

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval

/-- Propagate a square verified on sufficiently short paths from each mark.
The open neighbourhood may depend on the class being moved. -/
theorem local_sail (S : Hall) (X : S.Mark → Type*) (Y : S.Mark → Type*)
    (A : ∀ s t, S.Route (S.loc s) (S.loc t) → X s ≃ X t)
    (B : ∀ s t, S.Route (S.loc s) (S.loc t) → Y s ≃ Y t)
    (a : ∀ s x, A s s (.refl _) x = x) (b : ∀ s y, B s s (.refl _) y = y)
    (ha : ∀ s t u (r : S.Route (S.loc s) (S.loc t)) (q : S.Route (S.loc t) (S.loc u)) x,
      A s u (r.trans q) x = A t u q (A s t r x))
    (hb : ∀ s t u (r : S.Route (S.loc s) (S.loc t)) (q : S.Route (S.loc t) (S.loc u)) y,
      B s u (r.trans q) y = B t u q (B s t r y))
    (c : ∀ s, X s → Y s)
    (short : ∀ s x, ∃ U ∈ 𝓝 (S.loc s), ∀ (t : S.Mark) (p : Path (S.loc s) (S.loc t)),
      Set.range p ⊆ U → B s t (S.sail ⟦p⟧) (c s x) = c t (A s t (S.sail ⟦p⟧) x)) :
    ∀ (s t : S.Mark) (p : Path.Homotopic.Quotient (S.loc s) (S.loc t)) x,
      B s t (S.sail p) (c s x) = c t (A s t (S.sail p) x) := by
  intro s t p x
  induction p with
  | mk γ => ?_
  -- the partial path up to time `τ`, ending at a mark above `γ τ`
  let π : ∀ (τ : I) (m : S.Mark), S.loc m = γ τ → Path (S.loc s) (S.loc m) :=
    fun τ m h => (γ.subpath 0 τ).cast γ.source.symm h
  -- the square along the partial path, at every mark above `γ τ`
  let P : I → Prop := fun τ => ∀ (m : S.Mark) (h : S.loc m = γ τ),
    B s m (S.sail (Path.Homotopic.Quotient.mk (π τ m h))) (c s x) =
      c m (A s m (S.sail (Path.Homotopic.Quotient.mk (π τ m h))) x)
  have hcast {a b a' b' : S.Pt} (ha' : a' = a) (hb' : b' = b) {p q : Path a b}
      (hpq : p.Homotopic q) : (p.cast ha' hb').Homotopic (q.cast ha' hb') := by
    subst ha' hb'
    exact hpq
  -- consecutive partial paths compose
  have hcomp (τ τ' : I) (m m' : S.Mark) (h : S.loc m = γ τ) (h' : S.loc m' = γ τ') :
      Path.Homotopic.Quotient.mk (π τ' m' h') =
        (Path.Homotopic.Quotient.mk (π τ m h)).trans
          (Path.Homotopic.Quotient.mk ((γ.subpath τ τ').cast h h')) := by
    rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    exact (hcast γ.source.symm h' (Path.Homotopic.subpath_trans_subpath γ 0 τ τ')).symm
  -- a square along a piece moves the square along the partial path, in both directions
  have step (τ τ' : I) (m m' : S.Mark) (h : S.loc m = γ τ) (h' : S.loc m' = γ τ')
      (hq : B m m' (S.sail (Path.Homotopic.Quotient.mk ((γ.subpath τ τ').cast h h')))
          (c m (A s m (S.sail (Path.Homotopic.Quotient.mk (π τ m h))) x)) =
        c m' (A m m' (S.sail (Path.Homotopic.Quotient.mk ((γ.subpath τ τ').cast h h')))
          (A s m (S.sail (Path.Homotopic.Quotient.mk (π τ m h))) x))) :
      (B s m (S.sail (Path.Homotopic.Quotient.mk (π τ m h))) (c s x) =
          c m (A s m (S.sail (Path.Homotopic.Quotient.mk (π τ m h))) x) ↔
        B s m' (S.sail (Path.Homotopic.Quotient.mk (π τ' m' h'))) (c s x) =
          c m' (A s m' (S.sail (Path.Homotopic.Quotient.mk (π τ' m' h'))) x)) := by
    rw [hcomp τ τ' m m' h h', S.sail_trans, ha, hb, ← hq]
    exact (B m m' _).injective.eq_iff.symm
  -- near each time the square holds at all marks or at none
  have hloc (τ : I) : ∀ᶠ τ' in 𝓝 τ, (P τ ↔ P τ') ∧ (P τ' ↔ P τ) := by
    obtain ⟨m₀, h₀⟩ := S.surjective (γ τ)
    obtain ⟨U, hU, hshort⟩ :=
      short m₀ (A s m₀ (S.sail (Path.Homotopic.Quotient.mk (π τ m₀ h₀))) x)
    have hV : γ ⁻¹' U ∈ 𝓝 τ := γ.continuous.continuousAt.preimage_mem_nhds (h₀ ▸ hU)
    have hq (τ'' : I) (hsub : Set.uIcc τ τ'' ⊆ γ ⁻¹' U) (m' : S.Mark)
        (h' : S.loc m' = γ τ'') :
        B m₀ m' (S.sail (Path.Homotopic.Quotient.mk ((γ.subpath τ τ'').cast h₀ h')))
            (c m₀ (A s m₀ (S.sail (Path.Homotopic.Quotient.mk (π τ m₀ h₀))) x)) =
          c m' (A m₀ m' (S.sail (Path.Homotopic.Quotient.mk ((γ.subpath τ τ'').cast h₀ h')))
            (A s m₀ (S.sail (Path.Homotopic.Quotient.mk (π τ m₀ h₀))) x)) := by
      refine hshort m' _ ?_
      rw [Path.cast_coe, Path.range_subpath]
      exact Set.image_subset_iff.mpr hsub
    have hself : Set.uIcc τ τ ⊆ γ ⁻¹' U := by
      rw [Set.uIcc_self]
      exact Set.singleton_subset_iff.mpr (mem_of_mem_nhds hV)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    filter_upwards [Metric.ball_mem_nhds τ hε] with τ' hτ'
    have hsub : Set.uIcc τ τ' ⊆ γ ⁻¹' U := by
      intro u hu
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hτ' ⊢
      rw [Set.mem_uIcc] at hu
      have h1 := abs_lt.mp hτ'
      apply abs_lt.mpr
      rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
      · have e1 : (τ : ℝ) ≤ u := Subtype.coe_le_coe.mpr hu1
        have e2 : (u : ℝ) ≤ τ' := Subtype.coe_le_coe.mpr hu2
        constructor <;> linarith
      · have e1 : (τ' : ℝ) ≤ u := Subtype.coe_le_coe.mpr hu1
        have e2 : (u : ℝ) ≤ τ := Subtype.coe_le_coe.mpr hu2
        constructor <;> linarith
    have key : P τ ↔ P τ' := by
      constructor
      · intro hP m' h'
        exact (step τ τ' m₀ m' h₀ h' (hq τ' hsub m' h')).mp (hP m₀ h₀)
      · intro hP' m h
        obtain ⟨m', h'⟩ := S.surjective (γ τ')
        have h0 := (step τ τ' m₀ m' h₀ h' (hq τ' hsub m' h')).mpr (hP' m' h')
        exact (step τ τ m₀ m h₀ h (hq τ hself m h)).mp h0
    exact ⟨key, key.symm⟩
  -- the square holds at the start, by a constant short path
  have h0 : P 0 := by
    intro m h
    obtain ⟨U, hU, hshort⟩ := short s x
    refine hshort m (π 0 m h) ?_
    rintro _ ⟨u, rfl⟩
    have hu : π 0 m h u = S.loc s := by
      change (γ.subpath 0 0).cast γ.source.symm h u = S.loc s
      rw [Path.cast_coe, Path.subpath_self, Path.refl_apply, Path.source]
    rw [hu]
    exact mem_of_mem_nhds hU
  have h1 : P 1 :=
    (PreconnectedSpace.induction₂' (fun τ τ' => P τ ↔ P τ') hloc ⟨fun _ _ _ => Iff.trans⟩
      0 1).mp h0
  have hend : π 1 t γ.target.symm = γ := by
    change (γ.subpath 0 1).cast γ.source.symm γ.target.symm = γ
    rw [Path.subpath_zero_one]
    rfl
  have := h1 t γ.target.symm
  rw [hend] at this
  exact this

end SectionConjecture.LogBound.PlaneAnchor.Transport
