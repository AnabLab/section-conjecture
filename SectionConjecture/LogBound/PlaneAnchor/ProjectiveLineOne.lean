import SectionConjecture.LogBound.PlaneAnchor.SmoothAvoid
import OAI.NumberTheory.Transcendence.Geo.An.CP
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry OAI.NumberTheory.Transcendence Analytic Betti

/-- C2.5 of #2721, trperiod, Lemma `lem:gen`. The joining component
contributes no rational first cohomology to the normalization. -/
theorem projective_line_one :
    PathConnectedSpace (CP (Fin 2)) ∧ Subsingleton (cohom ℚ (CP (Fin 2)) 1) := by
  have := CManifold.lpc (CP (Fin 2))
  have hpc : PathConnectedSpace (CP (Fin 2)) :=
    pathConnectedSpace_iff_connectedSpace.mpr { toNonempty := inferInstance }
  refine ⟨hpc, ?_⟩
  let e := (CP.chart (0 : Fin 2)).toOpenPartialHomeomorph.symm
  have he : Topology.IsOpenEmbedding e := e.isOpenEmbedding rfl
  let f : C({j : Fin 2 // j ≠ 0} → ℂ, CP (Fin 2)) := ⟨e, he.continuous⟩
  have hrange : (Set.range f)ᶜ ⊆ {x : CP (Fin 2) | ¬ PSpace.InChart x 0} := by
    intro x hx hc
    exact hx ⟨(CP.chart 0) x, (CP.chart 0).left_inv hc⟩
  have hsub : ({x : CP (Fin 2) | ¬ PSpace.InChart x 0} : Set _).Subsingleton := by
    intro x hx y hy
    obtain ⟨v, hv⟩ := PSpace.exists_rep x
    obtain ⟨w, hw⟩ := PSpace.exists_rep y
    have hv0 : v 0 = 0 := by
      by_contra h
      exact hx (hv.inChart_iff.mpr (isUnit_iff_ne_zero.mpr h))
    have hw0 : w 0 = 0 := by
      by_contra h
      exact hy (hw.inChart_iff.mpr (isUnit_iff_ne_zero.mpr h))
    refine (hv.eq_iff_cross hw).mpr fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hv0, hw0, mul_comm]
  have hdim (x : CP (Fin 2)) : 0 < cdim x := by
    rw [CP.cdim_eq]
    simp
  have hsurj := (paths_removal hdim f he.isInducing
    ((hsub.anti hrange).finite.countable)).2.2 0 0
  refine ⟨fun a b => ?_⟩
  have key (c : cohom ℚ (CP (Fin 2)) 1) : c = 0 := by
    refine loopValue_ext_based (x := f 0) fun p => ?_
    obtain ⟨γ, hγ⟩ := hsurj (Path.Homotopic.Quotient.mk p)
    have hγ' : γ = Path.Homotopic.Quotient.mk (Path.refl 0) := Subsingleton.elim _ _
    have hp : p.Homotopic (Path.refl (f 0)) := by
      apply Path.Homotopic.Quotient.eq.mp
      rw [← hγ, hγ']
      exact (Path.Homotopic.Quotient.mk_map _ f).symm
    rw [loopValue_homotopic hp, loopValue_refl, map_zero]
  rw [key a, key b]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
