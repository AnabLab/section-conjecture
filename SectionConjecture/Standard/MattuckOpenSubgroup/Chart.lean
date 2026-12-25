import Mathlib.RingTheory.Smooth.StandardSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Jacobian
import SectionConjecture.PartI.Defect

/-!
# Arcs in the free coordinates of a smooth affine chart
-/

noncomputable section

namespace SectionConjecture.Standard.Mattuck

open MvPolynomial Filter Topology
open scoped ContDiff
open OAI.NumberTheory.Transcendence.PolyImplicit

/-- On a standard smooth chart one can move the free coordinates along a line, with
linear bounds on the variation of every regular function. -/
theorem exists_arc {K F : Type} [Field K] [NontriviallyNormedField F] [CompleteSpace F]
    [Algebra K F] {n : ℕ} (S : Type) [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    [Algebra.IsStandardSmoothOfRelativeDimension n K S] (z : S →ₐ[K] F) :
    ∃ a : Fin n → S, ∀ v : Fin n → F, ∃ y : F → (S →ₐ[K] F),
      (∀ r : S, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0 : F), ‖y t r - z r‖ ≤ C * ‖t‖) ∧
      ∀ᶠ t in 𝓝 (0 : F), ∀ i, y t (a i) - z (a i) = t * v i := by
  classical
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := n) (R := K) (S := S)
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  let : Fintype (Set.range P.map) := Fintype.ofFinite _
  let : Fintype ↥((Set.range P.map)ᶜ) := Fintype.ofFinite _
  let m := Equiv.ofInjective P.map P.map_inj
  have hcard : Fintype.card ↥((Set.range P.map)ᶜ) = n := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr m, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact hdim
  -- Reindex the presentation so the variables in the Jacobian minor are the right summand.
  let e : Fin n ⊕ σ ≃ ι :=
    (Equiv.sumComm _ _).trans
      ((Equiv.sumCongr m (Fintype.equivFinOfCardEq hcard).symm).trans
        (Equiv.Set.sumCompl (Set.range P.map)))
  have he (j : σ) : e (.inr j) = P.map j := rfl
  let Q := P.reindex e (Equiv.refl σ)
  have hmap (j : σ) : Q.map j = Sum.inr j := e.symm_apply_eq.mpr (he j).symm
  let x₀ := fun i ↦ z (Q.val i)
  let x := x₀ ∘ Sum.inl
  let u := x₀ ∘ Sum.inr
  have hxu : Sum.elim x u = x₀ := by
    funext i
    cases i <;> rfl
  have hregular : Solution Q.relation x u := by
    rw [Solution, hxu]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [← MvPolynomial.comp_aeval_apply, Q.aeval_val_relation, map_zero]
    · let J : Matrix σ σ F := Matrix.of fun i j ↦ aeval x₀ (pderiv (.inr j) (Q.relation i))
      change J.det ≠ 0
      have hJ : J.transpose = (aeval x₀).mapMatrix Q.jacobiMatrix := by
        ext i j
        simp only [J, Matrix.transpose_apply, Matrix.of_apply, AlgHom.mapMatrix_apply,
          Matrix.map_apply, Q.jacobiMatrix_apply, hmap]
      rw [← Matrix.det_transpose J, hJ, ← AlgHom.map_det, ← MvPolynomial.comp_aeval_apply,
        ← Q.algebraMap_apply, ← Q.jacobian_eq_jacobiMatrix_det]
      exact (Q.jacobian_isUnit.map z).ne_zero
  obtain ⟨g, hg, hdiff, hsol⟩ := hregular.local_exists (U := Set.univ) Filter.univ_mem
  refine ⟨fun i ↦ Q.val (.inl i), fun v ↦ ?_⟩
  let line (t : F) : Fin n → F := x + t • v
  have hline₀ : line 0 = x := by simp [line]
  have hline : DifferentiableAt F line 0 :=
    (differentiableAt_id.smul_const v).const_add x
  let w (t : F) : Fin n ⊕ σ → F := Sum.elim (line t) (g (line t))
  have hw₀ : w 0 = x₀ := by
    change Sum.elim (line 0) (g (line 0)) = x₀
    rw [hline₀, hg, hxu]
  have hw : DifferentiableAt F w 0 := by
    have hg' : DifferentiableAt F (g ∘ line) 0 := by
      apply DifferentiableAt.comp
      · rw [hline₀]
        exact hdiff.differentiableAt (by simp)
      · exact hline
    apply differentiableAt_pi.mpr
    rintro (i | j)
    · exact differentiableAt_pi.mp hline i
    · exact differentiableAt_pi.mp hg' j
  have hzero : ∀ᶠ t in 𝓝 (0 : F), ∀ j, aeval (w t) (Q.relation j) = 0 := by
    have htendsto : Tendsto line (𝓝 0) (𝓝 x) := hline₀ ▸ hline.continuousAt
    filter_upwards [htendsto.eventually hsol] with t ht
    exact ht.2.1
  let evalQ := aeval (R := K) Q.val
  have hlift (t : F) (ht : ∀ j, aeval (w t) (Q.relation j) = 0) :
      RingHom.ker evalQ.toRingHom ≤ RingHom.ker (aeval (w t)).toRingHom := by
    change RingHom.ker (aeval (R := K) Q.val) ≤ _
    rw [← Q.ker_eq_ker_aeval_val, ← Q.span_range_relation_eq_ker]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact ht j
  let y (t : F) : S →ₐ[K] F :=
    if ht : ∀ j, aeval (w t) (Q.relation j) = 0 then
      AlgHom.liftOfSurjective evalQ Q.aeval_val_surjective _ (hlift t ht)
    else z
  have hy : ∀ᶠ t in 𝓝 (0 : F), (y t).comp evalQ = aeval (w t) := by
    filter_upwards [hzero] with t ht
    simp only [y, dite_eq_left ht, AlgHom.liftOfSurjective_comp]
  refine ⟨y, ?_, ?_⟩
  · intro r
    obtain ⟨q, rfl⟩ := Q.aeval_val_surjective r
    have hdq : DifferentiableAt F (fun t ↦ aeval (w t) q) 0 :=
      (((contDiff_aeval (n := 1) q).differentiable (by simp)) (w 0)).comp 0 hw
    obtain ⟨C, hC, hbound⟩ := hdq.isBigO_sub.exists_pos
    refine ⟨C, hC, ?_⟩
    filter_upwards [hy, hbound.bound] with t ht h
    have hq := DFunLike.congr_fun ht q
    change y t (aeval Q.val q) = _ at hq
    have hzq : aeval x₀ q = z (aeval Q.val q) := (MvPolynomial.comp_aeval_apply Q.val z q).symm
    simpa only [hq, hw₀, hzq, sub_zero] using h
  · filter_upwards [hy] with t ht i
    have hi := DFunLike.congr_fun ht (X (.inl i))
    change y t (aeval Q.val (X (Sum.inl i))) = aeval (w t) (X (Sum.inl i)) at hi
    simp only [aeval_X] at hi
    rw [hi]
    change (x i + t * v i) - x i = _
    exact add_sub_cancel_left _ _

open AlgebraicGeometry CategoryTheory in
/-- The neutral element lies in a standard smooth affine chart of dimension `A.dimNat`. -/
theorem exists_standardSmooth_originChart {k : Type} [Field k] (A : SAV.AbVar k) :
    ∃ O : AV.OriginChart A, Algebra.IsStandardSmoothOfRelativeDimension A.dimNat k O.R := by
  let X := A.sch.left
  let π := A.sch.hom
  let x : X := AV.image (0 : A.Point k)
  have : Smooth π := inferInstanceAs (Smooth A.toTC.toOver.hom)
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : SmoothOfRelativeDimension A.dimNat π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun y ↦ by
      have hy : (π.rdim y : WithBot ℕ∞) = A.dim := π.rdim_eq_dim y
      simp [SAV.AbVar.dimNat, ← hy]⟩
  obtain ⟨U, _, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := A.dimNat) (f := π) x
  have hU : U = ⊤ := le_antisymm le_top fun y _ ↦ by
    rw [Subsingleton.elim y (π x)]
    exact e hx
  subst U
  let S := Γ(X, V)
  let a : CommRingCat.of k ⟶ S := (Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ V le_top
  let : Algebra k S := a.hom.toAlgebra
  have ha : hV.fromSpec ≫ π = (SAV.spec k S).hom := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top _) hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  let i : SAV.spec k S ⟶ A.sch := Over.homMk hV.fromSpec ha
  have : IsOpenImmersion i.left := hV.isOpenImmersion_fromSpec
  let C : AV.Chart A := { R := S, inclusion := i }
  obtain ⟨f, hf⟩ := SAV.lift_spec_patch i (Additive.toMul (0 : A.Point k)) (by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum k) y default]
    change x ∈ Set.range hV.fromSpec
    rwa [hV.range_fromSpec])
  refine ⟨⟨C, f, congrArg Additive.ofMul hf⟩, ?_⟩
  change Algebra.IsStandardSmoothOfRelativeDimension A.dimNat k S
  apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap A.dimNat).mp
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hs

end SectionConjecture.Standard.Mattuck
