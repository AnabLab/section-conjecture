import SectionConjecture.PartI.LocalPDOpen
import SectionConjecture.PartI.GeometricCover
import SectionConjecture.Standard.HochschildSerreMiddleRational
import SectionConjecture.Standard.LocalEulerRational
import SectionConjecture.Standard.SurfaceGroupH1Rational

/-!
# Inputs for the middle graded piece of `H²(U, ℚ_p(1))`

Inputs for `finrank_ker_resGeomTwist_quotient` (`LocalGradedPieces.lean`, draft §5,
splitglobal.tex l.338–346 and l.372–374): the middle graded piece `F¹/F²` of the Hochschild–Serre
filtration of `H²(U, ℚ_p(1))` is `H¹(L, V_p J)`, of dimension `2 g_U [L : ℚ_p]`.

* `ContinuousCohomology.bijective_map_of_continuousMulEquiv`: an isomorphism of groups and of
  coefficients induces an isomorphism on continuous cohomology.
* `finrank_H1_geomSub`: `H¹(Δ_U, ℚ_p(1))` has dimension `2 g_U` with
  `g_U = 1 + (g − 1)[Δ : Δ_U]`. `Δ_U` is the geometric pro-`p` group of a cover of genus `g_U`
  (`exists_curve_geomProP_equiv`, Riemann–Hurwitz), hence a pro-`p` surface group
  (`nonempty_continuousMulEquiv_geomProP`), and acts trivially on `ℚ_p(1)`; then
  `Standard.finrank_H1_rat_surfaceProP`.
* `finrank_continuousCohomology_zero_eq_zero`: `H⁰` vanishes when there are no invariants.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

section Transport

variable {k : Type} [CommRing k] [TopologicalSpace k]

/-- The map on cohomology of a pair `(φ, f)` with `φ` and `f` the identity is the identity. -/
theorem ContinuousCohomology.map_eq_id_of_forall {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : TopRep k G} (φ : G →ₜ* G) (hφ : ∀ g, φ g = g)
    (f : TopRep.res (φ : G →* G) X ⟶ X) (hf : ∀ v, f.hom v = v) (n : ℕ) :
    ContinuousCohomology.map φ f n = 𝟙 _ := by
  obtain rfl : φ = ContinuousMonoidHom.id G := ContinuousMonoidHom.ext hφ
  obtain rfl : f = 𝟙 X := TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext hf))
  exact ContinuousCohomology.map_id X n

/-- **Cohomology is invariant under isomorphism.** An isomorphism `e : A ≅ B` of topological
groups and a morphism `f : res_e X ⟶ Y` with continuous linear inverse `f'` induce a bijection
`Hⁿ(B, X) → Hⁿ(A, Y)`. -/
theorem ContinuousCohomology.bijective_map_of_continuousMulEquiv {A B : Type} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] (e : A ≃ₜ* B) {X : TopRep k B} {Y : TopRep k A}
    (f : TopRep.res ((e : A →ₜ* B) : A →* B) X ⟶ Y) (f' : Y.V →L[k] X.V)
    (h₁ : ∀ v, f' (f.hom v) = v) (h₂ : ∀ v, f.hom (f' v) = v) (n : ℕ) :
    Function.Bijective (ContinuousCohomology.map (e : A →ₜ* B) f n) := by
  let g : TopRep.res ((e.symm : B →ₜ* A) : B →* A) Y ⟶ X :=
    TopRep.ofHom
      { toContinuousLinearMap := f'
        isIntertwining' := fun b ↦ ContinuousLinearMap.ext fun v ↦ by
          change f' (Y.ρ (e.symm b) v) = X.ρ b (f' v)
          have hc := TopRep.hom_comm_apply f (e.symm b) (f' v)
          change f.hom (X.ρ (e (e.symm b)) (f' v)) = Y.ρ (e.symm b) (f.hom (f' v)) at hc
          rw [e.apply_symm_apply, h₂] at hc
          rw [← hc, h₁] }
  have hgf := ContinuousCohomology.map_comp (e : A →ₜ* B) (e.symm : B →ₜ* A) f g n
  have hfg := ContinuousCohomology.map_comp (e.symm : B →ₜ* A) (e : A →ₜ* B) g f n
  rw [ContinuousCohomology.map_eq_id_of_forall _ (fun b ↦ e.apply_symm_apply b) _
    (fun v ↦ h₁ v)] at hgf
  rw [ContinuousCohomology.map_eq_id_of_forall _ (fun a ↦ e.symm_apply_apply a) _
    (fun v ↦ h₂ v)] at hfg
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨ContinuousCohomology.map (e.symm : B →ₜ* A) g n y, ?_⟩⟩
  · have := congrArg (ContinuousCohomology.map (e.symm : B →ₜ* A) g n) hxy
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← hgf] at this
    simpa using this
  · rw [← CategoryTheory.comp_apply, ← hfg]
    rfl

/-- `H⁰(G, X) = 0` when `X` has no nonzero invariants (`ContinuousCohomology.zeroIso`). -/
theorem finrank_continuousCohomology_zero_eq_zero {K₀ G : Type} [Field K₀] [TopologicalSpace K₀]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : TopRep K₀ G)
    (hX : ∀ v : X.V, (∀ g, X.ρ g v = v) → v = 0) :
    Module.finrank K₀ (continuousCohomology 0 X) = 0 := by
  have : Subsingleton (continuousCohomology 0 X) := by
    refine ⟨fun a b ↦ (ContinuousCohomology.zeroIso X).toContinuousLinearEquiv.injective ?_⟩
    refine Subtype.ext ?_
    rw [hX _ ((ContRepresentation.mem_invariants _).mp (Subtype.prop _)),
      hX _ ((ContRepresentation.mem_invariants _).mp (Subtype.prop _))]
  exact Module.finrank_zero_of_subsingleton

end Transport

section Local

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
  (φ : Field.absoluteGaloisGroup k →* ℚ_[p]ˣ)

/-- **`H¹(Δ_U, ℚ_p(1))` has dimension `2 g_U`** (draft §5, splitglobal.tex l.340 and l.348–351,
"`dim(J_n) = 1 + (g − 1)p^{2gn}`. The dimension formula follows from Hurwitz."). Let the curve
have genus `g ≥ 1` and let `U` be an open subgroup of `Π_v`. Then `H¹(Δ_U, ℚ_p(1))` has dimension
`2 g_U` with `g_U = 1 + (g − 1)[Δ : Δ_U]`: `Δ_U` is the geometric pro-`p` group of a cover of
genus `g_U` (`exists_curve_geomProP_equiv`), so a pro-`p` surface group of genus `g_U`
(`nonempty_continuousMulEquiv_geomProP`), which acts trivially on `ℚ_p(1)`
(`Standard.finrank_H1_rat_surfaceProP`). -/
theorem finrank_H1_geomSub (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (U : Subgroup (LocalGroup p ρ π k ι)) (hU : IsOpen (U : Set (LocalGroup p ρ π k ι))) :
    Module.finrank ℚ_[p] (continuousCohomology 1
      (TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U 1))) =
        2 * (1 + (genus K F - 1) * (geomSub p π k ι U).index) := by
  have hV : IsOpen (geomSub p π k ι U : Set (GeomProP K F p)) :=
    hU.preimage (OuterPullback.continuous_incl _)
  obtain ⟨C, E, _, _, _, _, hC, hgen, ⟨e₁⟩⟩ := exists_curve_geomProP_equiv hF p _ hV
  have : CharZero C := (algebraMap C E).charZero
  obtain ⟨e₂⟩ := nonempty_continuousMulEquiv_geomProP hC p
  let e : geomSub p π k ι U ≃ₜ* SurfaceProP p (genus C E) := e₁.symm.trans e₂
  have htriv (d : geomSub p π k ι U) :
      (((φ ^ 1) (OuterPullback.proj _ ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) :
        ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
    change (((φ ^ 1) (OuterPullback.proj _ (OuterPullback.incl _ (d : GeomProP K F p))) :
      ℚ_[p]ˣ) : ℚ_[p]) = 1
    rw [OuterPullback.proj_incl, map_one, Units.val_one]
  let f : TopRep.res ((e : geomSub p π k ι U →ₜ* SurfaceProP p (genus C E)) :
        geomSub p π k ι U →* SurfaceProP p (genus C E))
        (trivialRep ℚ_[p] ℚ_[p] (SurfaceProP p (genus C E))) ⟶
      TopRep.res (inclOpen p π k ι U : geomSub p π k ι U →* U) (twistOpen p π k ι φ U 1) :=
    TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℚ_[p] ℚ_[p]
        isIntertwining' := fun d ↦ by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          change x = (((φ ^ 1) (OuterPullback.proj _
            ((inclOpen p π k ι U d : U) : LocalGroup p ρ π k ι)) : ℚ_[p]ˣ) : ℚ_[p]) • x
          rw [htriv, one_smul] }
  have hbij := ContinuousCohomology.bijective_map_of_continuousMulEquiv e f
    (ContinuousLinearMap.id ℚ_[p] ℚ_[p]) (fun _ ↦ rfl) (fun _ ↦ rfl) 1
  rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, finrank_H1_rat_surfaceProP]
  have h1 : (1 : ℤ) ≤ genus K F := by exact_mod_cast hg
  zify [hg]
  linear_combination hgen

end Local

end SectionConjecture
