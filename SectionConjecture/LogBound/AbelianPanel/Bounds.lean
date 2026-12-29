import SectionConjecture.LogBound.AbelianPanel.Comparison

/-!
# Filtration bounds for the two ends of the relative sequence
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel

/-- The weights and extreme Hodge steps of a smooth projective single. -/
theorem single_bounds {A : Type} [CommRing A] {X : SchFT A}
    [Smooth X.π] [IsProjective X.π] {s : A →+* ℂ} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] {M : MHS n}
    {b : Basis n ℚ ((single X).HB (Sp.pt s) ℚ i)} (h : FitsMHS (Sp.pt s) b M) :
    (∀ w, w < i → M.W w = ⊥) ∧ (∀ w, i ≤ w → M.W w = ⊤) ∧
      (∀ p, p ≤ 0 → M.F p = ⊤) ∧ (∀ p, i < p → M.F p = ⊥) := by
  have := Geo.Mixed.assembled
  have := Geo.Comparison.assembled
  have := Geo.LogComparison.assembled
  have := HBFinite.assembled
  let Z := SFT.baseChange X (Sp.map s)
  have : Smooth Z.π := MorphismProperty.of_isPullback (X.cart _).pb inferInstance
  have : IsProjective Z.π := MorphismProperty.of_isPullback (X.cart _).pb inferInstance
  have c := Along.isCart_singleCart (X.cart (Sp.map s))
  have e : (Sp.map s).pt (Sp.pt (.id ℂ)) = Sp.pt s := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  obtain ⟨w, f⟩ := h (.id ℂ) _ e c
  have inj := (c.bijective_pullB ℂ i e).1.comp (cast_basis b).bijective_linearCombination.1
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [w, projective_W_bot _ _ _ hj, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact inj
  · rw [w, projective_W_top _ _ _ hj, Submodule.comap_top]
  · rw [f, F_eq_top _ _ _ hj, Submodule.comap_top]
  · rw [f, F_eq_bot_of_lt _ _ _ (fun _ => by simpa using hj), Submodule.comap_bot,
      LinearMap.ker_eq_bot]
    exact inj

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The absolute mixed Hodge structure on the fixed Betti coordinates. -/
lemma absolute_mhs {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)} {N : MHS ι}
    (hn : FitsMHS (base H) a N) (v : H.Mark) :
    FitsMHS (H.seat (H.loc v)) (constantBetti v a) N := by
  apply FitsMHS.pull (σ := algebraMap H.E H.A) (u := Along.singleCart
    (G.alg.cart (Sp.map (algebraMap H.E H.A)))) hn (Along.isCart_singleCart _) (seat_over H v)
  intro i
  rw [constantBetti, Basis.map_apply]
  rfl

end SectionConjecture.LogBound.AbelianPanel
