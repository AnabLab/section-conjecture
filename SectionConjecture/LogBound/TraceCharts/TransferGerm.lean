import SectionConjecture.LogBound.TraceCharts.SheetEmbedding

/-!
# Transfer of ordered sheet readings to a period path

Trmean 217–250. The restriction of one reference marking identifies
the base along the displacement. All rows keep the same joint reading
and the same window index on a common neighbourhood of the origin.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence Filter Topology

variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E] {m n w : ℕ}

/-- Transport an ordered injection across equality of the base points
without changing the reading or the window of any row. -/
theorem transfer_embedding {ρ ρ' : R →+* ℂ} (h : ρ = ρ')
    (a : Fin n ↪ Sol ρ E × Fin w) :
    ∃ a' : Fin n ↪ Sol ρ' E × Fin w,
      ∀ i, (a' i).1.toRingHom = (a i).1.toRingHom ∧ (a' i).2 = (a i).2 := by
  subst ρ'
  exact ⟨a, fun _ => ⟨rfl, rfl⟩⟩

variable {X Y Z : Type} [TopologicalSpace Y] [Zero Y] [TopologicalSpace Z] [Zero Z]

/-- Pull the ordered readings back along a continuous displacement
such as `γ z = z • x`. A single reference row certifies the new
period representative, even before the row order is chosen. -/
theorem transfer_ordered_germ {S : Set X} (ρ : X → R →+* ℂ) (v : Y → X) (p : Z → X)
    (Q : Fin m → Y → E →+* ℂ) {W : Set Y} (hW : W ∈ 𝓝 0)
    (hQ : ∀ t x, ContinuousOn (fun y => Q t y x) W)
    (ha : ∀ y ∈ W, v y ∈ S ∧ ∀ {n w : ℕ} (order : Fin n ≃ Fin m × Fin w),
      ∃ a : Fin n ↪ Sol (ρ (v y)) E × Fin w,
        ∀ i, (a i).1.toRingHom = Q (order i).1 y ∧ (a i).2 = (order i).2)
    (γ : Z → Y) (hc : Continuous γ) (hγ : γ 0 = 0) (t₀ : Fin m)
    (href : ∀ᶠ z in 𝓝 0, (Q t₀ (γ z)).comp (algebraMap R E) = ρ (p z)) :
    ∃ V ∈ 𝓝 (0 : Z), Set.MapsTo γ V W ∧ (∀ z ∈ V, ρ (v (γ z)) = ρ (p z)) ∧
      ∀ {n w : ℕ} (order : Fin n ≃ Fin m × Fin w),
        (∀ i x, ContinuousOn (fun z => Q (order i).1 (γ z) x) V) ∧
        ∀ z ∈ V, ∃ a : Fin n ↪ Sol (ρ (p z)) E × Fin w,
          ∀ i, (a i).1.toRingHom = Q (order i).1 (γ z) ∧ (a i).2 = (order i).2 := by
  have hg : Tendsto γ (𝓝 0) (𝓝 0) := hγ ▸ hc.continuousAt (x := 0)
  have h : ∀ᶠ z in 𝓝 0, γ z ∈ W ∧ ρ (v (γ z)) = ρ (p z) := by
    filter_upwards [hg hW, href] with z hz hr
    obtain ⟨a, he⟩ := (ha _ hz).2 (Equiv.prodUnique (Fin m) (Fin 1)).symm
    have h₀ : (a t₀).1.toRingHom = Q t₀ (γ z) := (he t₀).1
    refine ⟨hz, Eq.trans ?_ hr⟩
    rw [← h₀]
    exact RingHom.ext fun x => ((a t₀).1.commutes x).symm
  obtain ⟨V, hv, ho, hz⟩ := mem_nhds_iff.mp h
  have hmap : Set.MapsTo γ V W := fun _ hu => (hv hu).1
  refine ⟨V, ho.mem_nhds hz, hmap, fun _ hu => (hv hu).2, fun {_ _} order => ⟨?_, ?_⟩⟩
  · exact fun i x => (hQ (order i).1 x).comp hc.continuousOn hmap
  · intro z hu
    obtain ⟨a, he⟩ := (ha _ (hmap hu)).2 order
    obtain ⟨a', he'⟩ := transfer_embedding (hv hu).2 a
    exact ⟨a', fun i => ⟨(he' i).1.trans (he i).1, (he' i).2.trans (he i).2⟩⟩

end SectionConjecture.LogBound.TraceCharts
