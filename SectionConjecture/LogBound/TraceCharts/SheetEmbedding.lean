import SectionConjecture.LogBound.TraceCharts.ReadSheet

/-!
# Separating the selected sheets after displacement

Trmean 217–224. Rows have both a joint marking and a window index.
A finite injection at the algebraic centre remains an injection on
one neighbourhood of that centre. Reuse the same window indices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence Filter Topology

variable {R D I Y : Type} [CommRing R] [CommRing D] [Algebra R D] [Finite I]
  [TopologicalSpace Y] {y₀ : Y} {w : ℕ}

/-- Separate all the continued readings lying over the given base
on a common neighbourhood. -/
theorem eventually_sheet_embedding (τ : qbar →+* ℂ) (δ : I → D →+* qbar) (s : I → Fin w)
    (hi : Function.Injective fun i => (δ i, s i))
    (ρ : Y → R →+* ℂ) (Q : I → Y → D →+* ℂ)
    (h₀ : ∀ i, Q i y₀ = τ.comp (δ i))
    (hc : ∀ i x, ContinuousAt (fun y => Q i y x) y₀)
    (hb : ∀ i, ∀ᶠ y in 𝓝 y₀, ∀ x, Q i y (algebraMap R D x) = ρ y x) :
    ∀ᶠ y in 𝓝 y₀, ∃ e : I ↪ Sol (ρ y) D × Fin w,
      ∀ i, (e i).1.toRingHom = Q i y ∧ (e i).2 = s i := by
  have hs : ∀ᶠ y in 𝓝 y₀, ∀ i j, Q i y = Q j y → s i = s j → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ _ => he
    by_cases hw : s i = s j
    · obtain ⟨x, hx⟩ : ∃ x, δ i x ≠ δ j x := by
        by_contra! h
        exact he (hi (Prod.ext (RingHom.ext h) hw))
      have hd : Q i y₀ x - Q j y₀ x ≠ 0 := by
        rw [h₀, h₀, RingHom.comp_apply, RingHom.comp_apply]
        exact sub_ne_zero.mpr (τ.injective.ne hx)
      filter_upwards [((hc i x).sub (hc j x)).eventually_ne hd] with y hy hij
      exact (hy (sub_eq_zero.mpr (RingHom.congr_fun hij x))).elim
    exact Eventually.of_forall fun _ _ h => (hw h).elim
  filter_upwards [hs, eventually_all.mpr hb] with y hy h
  let f (i : I) : Sol (ρ y) D × Fin w := (⟨Q i y, h i⟩, s i)
  have hinj : Function.Injective f := by
    intro i j hij
    exact hy i j (congrArg (fun p : Sol (ρ y) D × Fin w => p.1.toRingHom) hij)
      (congrArg Prod.snd hij)
  exact ⟨⟨f, hinj⟩, fun _ => ⟨rfl, rfl⟩⟩

end SectionConjecture.LogBound.TraceCharts
