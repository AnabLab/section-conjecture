import OAI.NumberTheory.Transcendence.Modularity.EC.Scheme

/-!
# Lifting a plane equation

Prefix II of #2920, before the finite covers of trmark 193–220.
A regular partial derivative in the residue field gives a unit over the
thickening. The first-order formula is exact on its square-zero kernel.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry MvPolynomial

/-- Lift a unimodular zero of a plane equation across a square-zero thickening. -/
theorem lift_plane_zero {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (P : MvPolynomial (Fin 3) R)
    (regular : ∀ {K : Type} [Field K] (g : R →+* K) (v : Fin 3 → K),
      v ≠ 0 → eval₂ g v P = 0 → ∃ i, eval v (pderiv i (MvPolynomial.map g P)) ≠ 0)
    (q : B →+* A) [IsLocalHom q] (hq : Function.Surjective q)
    (h2 : RingHom.ker q ^ 2 = ⊥) (f : R →+* B) (v : Fin 3 → A)
    (hv : PSpace.Unimod v) (he : eval₂ (q.comp f) v P = 0) :
    ∃ w : Fin 3 → B, q ∘ w = v ∧ PSpace.Unimod w ∧ eval₂ f w P = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, q ∘ w = v := by
    choose w hw using fun i => hq (v i)
    exact ⟨w, funext hw⟩
  let g := (IsLocalRing.residue A).comp q
  obtain ⟨j, hj⟩ := hv.exists_isUnit
  have hn : g ∘ w ≠ 0 := fun h => (hj.map (IsLocalRing.residue A)).ne_zero (congrFun h j)
  have hw : q (eval₂ f w P) = 0 := by rw [eval₂_comp_left, he]
  have hg : eval₂ (g.comp f) (g ∘ w) P = 0 := by
    rw [← eval₂_comp_left]
    exact (congrArg (IsLocalRing.residue A) hw).trans (map_zero _)
  obtain ⟨i, hi⟩ := regular (g.comp f) (g ∘ w) hn hg
  rw [← map_map, pderiv_map, eval_map, ← eval₂_comp] at hi
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp ((isUnit_map_iff g _).mp hi.isUnit)
  let d := -(u * eval₂ f w P)
  have hd : q d = 0 := by simp [d, hw]
  have hd2 : d ^ 2 = 0 := by
    rw [← Ideal.mem_bot, ← h2, sq, sq]
    exact Ideal.mul_mem_mul hd hd
  let w' := Function.update w i (w i + d)
  have hq' : q ∘ w' = q ∘ w := by
    funext l
    by_cases h : l = i <;> simp [h, w', hd]
  refine ⟨w', hq', PSpace.unimod_of_isUnit (i := j) ((isUnit_map_iff q (w' j)).mp ?_), ?_⟩
  · change IsUnit ((q ∘ w') j)
    rwa [hq']
  · rw [eval₂_eq_eval_map, OAI.NumberTheory.Transcendence.Modularity.EC.newton_eval _ _ _ hd2,
      eval_map]
    dsimp only [d]
    linear_combination -(eval₂ f w P) * hu

end SectionConjecture.LogBound.PlaneAnchor
