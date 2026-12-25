import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Prime
import SectionConjecture.Standard.PicardAbelMap

/-!
# The degree-one linear system of a rational point in positive genus
-/

namespace SectionConjecture.AbelUnramified

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.LineBundle
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

/-- Every section of the line bundle of a single rational point vanishes at that point
on a smooth projective curve of positive genus. -/
theorem rawMap_eq_zero_of_hypersurface {k : Type} [Field k] (X : SmoothProjCurve k)
    [IsIntegral X.toOver.left] [AlgebraicGeometry.IsNoetherian X.toOver.left]
    (hg : X.toSFT.X.𝒪.self.h X.toSFT.π 1 ≠ 0) (p : star k ⟶ X.toSFT)
    (L : X.toSFT.X.Line) (s : X.toSFT.X.Raw) (hs : L.Reg s) (hp : p.hom.IsHypersurface s)
    (t : X.toSFT.X.Raw) (ht : L.Reg t) : p.hom.rawMap t = 0 := by
  classical
  by_contra ht0
  let Y := X.toOver.left
  let x₀ : Sp k := (⊥ : PrimeSpectrum k)
  obtain ⟨Q, hQ⟩ := X.exists_primeDiv_of_section p.over
  have hk : pointIdeal Q.val = p.hom.ker := by
    rw [hQ, ← show basePt k = (⊥ : PrimeSpectrum k) from Subsingleton.elim _ _]
    exact point_ker_sect p
  have hcut : L.CutsPrime s Q := LineBundle.CutsPrime.of_span hs fun x => by
    rw [hk, hp.stalk]
  have htu : IsUnit (t Q.val) := by
    rw [hQ]
    by_contra htnu
    have hz := map_nonunit (p.hom.mapOs x₀) (t (p.hom x₀))
      (show t (p.hom x₀) ∈ IsLocalRing.maximalIdeal _ from htnu)
    have hbot : IsLocalRing.maximalIdeal ((Sp k).Os x₀) = ⊥ := by
      apply IsLocalRing.isField_iff_maximalIdeal_eq.mp
      change IsField ((Sp k).presheaf.stalk x₀)
      rw [show x₀ = genericPoint (Sp k) from Subsingleton.elim _ _]
      exact Field.toIsField ((Sp k).functionField)
    rw [hbot] at hz
    apply ht0
    funext y
    have hy : y = x₀ := Subsingleton.elim _ _
    subst y
    exact Ideal.mem_bot.mp hz
  have ht' : t ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have htG := ht.genericValue_ne_zero ht'
  let ρ : Y.functionField := Y.genericValue t / Y.genericValue s
  have hρ : ρ ≠ 0 := div_ne_zero htG hcut.nonzero
  have hdiv : (1 : Y.Line).divisor ρ =
      L.divisor (Y.genericValue t) - Finsupp.single Q 1 := by
    simpa [ρ, hcut.divisor] using LineBundle.divisor_div (L := L) (K := L) htG hcut.nonzero
  have hordρ (x : Y.PrimeDiv) : Y.ord ρ x =
      (L.divisor (Y.genericValue t) - Finsupp.single Q 1 : Y.WeilDiv) x := by
    rw [← hdiv, LineBundle.divisor_apply, LineBundle.fiberValue, LineBundle.weight_one, div_one]
  obtain ⟨F, _, _, ζ, hF, hflat, hmono⟩ := X.exists_curveFunctionField
  obtain ⟨e, ι, he, hord, -⟩ := X.exists_model_places ζ hflat hmono
  have hgF : genus k F ≠ 0 := by
    rw [← JacobianGenus.finrank_cohomology_one_eq_genus hF X ζ ⟨hflat, hmono⟩,
      ← JacobianGenus.h_eq_finrank_cohomology]
    exact hg
  let P := e.symm Q
  have hEP : e P = Q := e.apply_symm_apply Q
  have hPr : P.IsRational := by
    change P.degree = 1
    rw [he, hEP, hQ]
    exact TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section p.over x₀
  have hu : ι.symm ρ ≠ 0 := (map_ne_zero_iff _ ι.symm.injective).mpr hρ
  apply hgF (genus_eq_zero_of_single_simple_pole hF hPr (u := ι.symm ρ) ?_ ?_)
  · rw [hord P _ hu, ι.apply_symm_apply, hEP, hordρ, Finsupp.sub_apply,
      Finsupp.single_eq_same, ht.divisor_apply ht' Q, Ring.ord_of_isUnit htu]
    rfl
  · intro R hR
    have hRQ : e R ≠ Q := fun h => hR (e.injective (h.trans hEP.symm))
    rw [hord R _ hu, ι.apply_symm_apply, hordρ, Finsupp.sub_apply,
      Finsupp.single_eq_of_ne hRQ, sub_zero]
    exact ht.divisor_nonneg ht' (e R)

end SectionConjecture.AbelUnramified
