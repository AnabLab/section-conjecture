import SectionConjecture.LogBound.AbelianPanel.Shape

/-!
# Matching absolute frames for the abelian panel

The rank of the universal vector extension is the size of the Betti frame.
Use the dual of any Lie basis and the two de Rham comparisons to choose
the matching basis in naive cohomology.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems Cell Geo AGp Module

namespace SectionConjecture.LogBound.AbelianPanel

private lemma matching_basis {k A N ι : Type} {M : Type*}
    [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Fintype ι]
    (b : Basis ι k A) (p : Dual k A →ₗ[k] M) (q : N →ₗ[k] M)
    (hp : Function.Bijective p) (hq : Function.Bijective q) :
    ∃ d : Basis ι k N, ∀ j, q (d j) = p (b.coord j) := by
  classical
  let u := LinearEquiv.ofBijective p hp
  let v := LinearEquiv.ofBijective q hq
  refine ⟨b.dualBasis.map (u.trans v.symm), fun j => ?_⟩
  rw [Basis.map_apply, LinearEquiv.trans_apply, Basis.coe_dualBasis]
  exact v.apply_symm_apply (u (b.coord j))

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι]
    (E : G.VecExt) (h : G.AbVar) (hu : E.Universal)

include h hu

/-- Betti and Lie bases can use the same index type. -/
theorem matching_rank (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)) :
    finrank H.E E.total.ratLie = Fintype.card ι := by
  have := UVETheory.assembled
  have := AGp.ExpTheory.assembled
  have := h.toGood.connected (base H)
  obtain ⟨m, -⟩ := h.exists_mark_dim (base H)
  rw [← finrank_eq_card_basis a, finrank_eq_card_basis m.betti, Fintype.card_fin,
    ← h.finrank_lattice_dim (base H), hu.finrank_lattice h.semi]
  rfl

/-- The absolute basis calibrated to the chosen coordinates on the extension. -/
theorem exists_matching_d (b : Basis ι H.E E.total.ratLie) :
    ∃ d : Basis ι H.E ((single G.alg).HN 1),
      ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (b.coord j) := by
  have := UVETheory.assembled
  have := AGp.ExpTheory.assembled
  have := AGp.GeometryTheory.assembled
  have := Geo.Comparison.assembled
  exact matching_basis b E.deRham ((single G.alg).fromN 1)
    (hu.deRham_bijective (algebraMap H.E ℂ) h.semi)
    (fromN_bijective (single G.alg) (algebraMap H.E ℂ) (fun _ => h.smooth) 1)

end SectionConjecture.LogBound.AbelianPanel
