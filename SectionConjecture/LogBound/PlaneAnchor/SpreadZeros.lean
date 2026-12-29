import SectionConjecture.LogBound.PlaneAnchor.SpreadVanishing

/-!
# Keeping the same list of singular points

A point misses every label if one can choose a coordinate for each
label that separates it from the point. Take all such choices before
shrinking, including those for which some of the factors coincide.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- If the list contains every common zero at an injective mark,
it remains exhaustive at every mark on a common principal open.
The list may have repetitions and may be empty. -/
theorem spread_zeros {R σ ι N : Type} [CommRing R] [IsDomain R] [Finite σ] [Finite N]
    (u : R →+* ℂ) (inj : Function.Injective u)
    (f : ι → MvPolynomial σ R) (a : N → σ → R)
    (h : ∀ x : σ → ℂ, (∀ i, eval₂ u x (f i) = 0) → ∃ j, x = u ∘ a j) :
    ∃ b : R, b ≠ 0 ∧ ∀ v : R →+* ℂ, v b ≠ 0 →
      ∀ x : σ → ℂ, (∀ i, eval₂ v x (f i) = 0) → ∃ j, x = v ∘ a j := by
  classical
  let := Fintype.ofFinite N
  let := Fintype.ofFinite σ
  let g (e : N → σ) : MvPolynomial σ R := ∏ j, (X (e j) - C (a j (e j)))
  have formula (v : R →+* ℂ) (x : σ → ℂ) (e : N → σ) :
      eval₂ v x (g e) = ∏ j, (x (e j) - v (a j (e j))) := by
    change eval₂Hom v x _ = _
    unfold g
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [_root_.map_sub]
    simp
  have van (e : N → σ) (x : σ → ℂ) (hx : ∀ i, eval₂ u x (f i) = 0) :
      eval₂ u x (g e) = 0 := by
    obtain ⟨j, rfl⟩ := h x hx
    rw [formula]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  choose b hb hz using fun e => spread_vanishing u inj f (g e) (van e)
  refine ⟨∏ e, b e, Finset.prod_ne_zero_iff.mpr (fun e _ => hb e), ?_⟩
  intro v hv x hx
  by_contra! miss
  choose e he using fun j => Function.ne_iff.mp (miss j)
  have live : v (b e) ≠ 0 := by
    rw [map_prod] at hv
    exact Finset.prod_ne_zero_iff.mp hv e (Finset.mem_univ _)
  have vanishing := hz e v live x hx
  rw [formula] at vanishing
  exact (Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (he j)) vanishing

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
