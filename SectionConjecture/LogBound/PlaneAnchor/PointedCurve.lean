import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.Geo.Affine.WLSliceProof
import OAI.NumberTheory.Transcendence.Geo.Betti.RelVanishing
import OAI.NumberTheory.Transcendence.Geo.Betti.PathConnected
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # The pointed slice and relative injectivity for its actual marking -/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Betti

/-- Relative pullback along a map with vanishing degree-one relative cohomology. -/
theorem relative_mono {D Y X : Type} [TopologicalSpace D] [TopologicalSpace Y]
    [TopologicalSpace X] (u : C(D, Y)) (v : C(D, X)) (f : C(Y, X))
    (e : f.comp u = v.comp (.id D))
    (h : Subsingleton (relCohom ℚ f 1)) :
    Function.Injective (relPullH ℚ u v f (.id D) e 1) := by
  have h0 : Subsingleton (relCohom ℚ (ContinuousMap.id D) 0) := by
    rw [relCohom_zero_iff (show (-1 : ℤ) + 1 = 0 by decide), pullH_id, pullH_id]
    exact ⟨Function.surjective_id, Function.injective_id⟩
  exact ((relPullH_mate (R := ℚ) e (show (0 : ℤ) + 1 = 1 by decide)).mpr
    ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _⟩).2

/-- The smooth projective curve through any finite list of K-points is
already available before taking a plane model. -/
theorem pointed_curve {K : Type} [Field K] [CharZero K]
    (X : SchFT K) [Smooth X.π] [IsProjective X.π]
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d) (hp : 1 ≤ d)
    {ι : Type} [Finite ι] (p : ι → (SFT.base (Sp K) ⟶ X)) :
    ∃ (Y : SchFT K) (f : Y ⟶ X) (q : ι → (SFT.base (Sp K) ⟶ Y)),
      IsClosedImmersion f.hom ∧ (∀ i, q i ≫ f = p i) ∧
      Smooth Y.π ∧ IsProjective Y.π ∧ (∀ y, Y.π.rdim y = 1) ∧
      ∀ s : K →+* ℂ,
        (PathConnectedSpace (X.pt (Sp.pt s)) → PathConnectedSpace (Y.pt (Sp.pt s))) ∧
        Function.Injective (pullH ℚ (f.an (Sp.pt s)) 1) ∧
        ∀ {D : Type} [TopologicalSpace D]
          (u : C(D, Y.pt (Sp.pt s))) (v : C(D, X.pt (Sp.pt s)))
          (e : (f.an (Sp.pt s)).comp u = v.comp (.id D)),
          Function.Injective (relPullH ℚ u v (f.an (Sp.pt s)) (.id D) e 1) := by
  have := IsProjective.isQuasiProjective X.π
  obtain ⟨Y, f, q, hf, hq, sm, dim, hv⟩ := WeakLefschetz.StrongSlice.assembled X d hd p 1 hp
  have pf : IsProjective f.hom := .of_isClosedImmersion _
  have py : IsProjective Y.π := by rw [← f.over]; infer_instance
  refine ⟨Y, f, q, hf, hq, sm, py, dim, fun s => ?_⟩
  have hinj (i : ℤ) (hi : i ≤ 1) :=
    ((relCohom_zero_iff (sub_add_cancel i 1)).mp (hv s i hi)).2
  refine ⟨?_, hinj 1 le_rfl, fun u v e => relative_mono u v _ e (hv s 1 le_rfl)⟩
  exact (pathConnectedSpace_iff_of_bijective_pull (f.an (Sp.pt s)) (A := ℚ)
    ⟨hinj 0 (by decide), ((relCohom_zero_iff rfl).mp (hv s _ (by omega))).1⟩).mpr

end SectionConjecture.LogBound.PlaneAnchor
