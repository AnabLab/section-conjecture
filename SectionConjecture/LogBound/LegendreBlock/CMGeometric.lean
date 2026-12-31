import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Cubic
import OAI.NumberTheory.Transcendence.Modularity.EC.AV
import OAI.NumberTheory.Transcendence.MixedTate.AV.XPeriods
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeOps
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Complex multiplication on the literal auxiliary cubic

Fxstart 10–26. At parameter −1 the geometric Legendre curve has
equation y² = x³ − x. Its order-four symmetry is defined over any
base with a chosen square root i of −1. On the scheme, its square
is inversion. Additivity in degree one turns this into a negative
identity on cohomology in the original integral marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.CMGeometric

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open OAI.NumberTheory.Transcendence Modularity IteratedPeriods.Legendre

section Automorphism

variable {K : Type} [CommRing K] (σ : Geometry.R →+* K) (hs : σ Geometry.t = -1)
    (i : K) (hi : i ^ 2 = -1)

/-- The affine action of the change is (u²x,u³y), so u must be −i. -/
private def scale : Kˣ :=
  ⟨-i, i, by rw [neg_mul, ← pow_two, hi, neg_neg], by rw [mul_neg, ← pow_two, hi, neg_neg]⟩

private theorem scale_inv : ((scale i hi)⁻¹).val = i := rfl

/-- An automorphism of the elliptic curve, including its point at infinity. -/
def iso : (Geometry.E.map σ).Iso (Geometry.E.map σ) where
  c := ⟨scale i hi, 0, 0, 0⟩
  eq := by
    have fourth : i ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2*2 from rfl, pow_mul, hi]
      simp
    apply EC.coe_injective
    rw [EC.change_coe]
    ext <;> simp [EC.map, Geometry.E, Geometry.curve, variableChange_def, hs, scale_inv, fourth]

/-- On the affine chart the map negates x and multiplies y by i. -/
theorem affine {P : (Geometry.E.map σ).Pt} (h : P.IsAff) :
    ((iso σ hs i hi).pt P).x = -P.x ∧ ((iso σ hs i hi).pt P).y = i * P.y := by
  rw [EC.Iso.x_pt _ h, EC.Iso.y_pt _ h]
  have sq : (-i)^2 = -1 := by rw [neg_sq, hi]
  have cube : (-i)^3 = i := by rw [pow_succ, sq, neg_one_mul, neg_neg]
  change (-i)^2 * P.x + 0 = -P.x ∧ (-i)^3 * P.y + 0 * (-i)^2 * P.x + 0 = i * P.y
  rw [sq, cube]
  simp

/-- Two changes of coordinates compose to inversion. -/
theorem square :
    (iso σ hs i hi).trans (iso σ hs i hi) = (Geometry.E.map σ).negIso := by
  apply EC.Iso.ext
  rw [EC.Iso.trans_c, VariableChange.mul_def, EC.negIso_c]
  apply VariableChange.ext
  · apply Units.ext
    change (-i) * (-i) = -1
    rw [neg_mul_neg, ← pow_two, hi]
  all_goals simp [iso, EC.map, Geometry.E, Geometry.curve]

/-- The square in the endomorphism ring is negative identity. -/
theorem end_square : (iso σ hs i hi).hom ^ 2 = -1 := by
  rw [pow_two, EC.Hom.mul_def, ← EC.Iso.trans_hom, square, EC.negIso_hom]

/-- The same square holds for the underlying scheme maps. -/
theorem scheme_square :
    (iso σ hs i hi).schemeIso.hom ≫ (iso σ hs i hi).schemeIso.hom =
      (Geometry.E.map σ).negIso.schemeIso.hom := by
  change (iso σ hs i hi).hom.mor ≫ (iso σ hs i hi).hom.mor =
    (Geometry.E.map σ).negIso.hom.mor
  rw [← EC.Hom.comp_mor, ← EC.Iso.trans_hom, square]

/-- The same formula after extension of scalars. -/
theorem map_iso {S : Type} [CommRing S] (f : K →+* S) :
    (iso σ hs i hi).map f = iso (f.comp σ)
      (by rw [RingHom.comp_apply, hs, map_neg, map_one]) (f i)
      (by rw [← map_pow, hi, map_neg, map_one]) := by
  apply EC.Iso.ext
  rw [EC.Iso.map_c]
  apply VariableChange.ext
  · exact Units.ext (map_neg f i)
  all_goals exact map_zero f

/-- A return preserving the chosen square root fixes the morphism. -/
theorem return_iso (f : K →+* K) (fix : f i = i)
    (e : (Geometry.E.map σ).map f = Geometry.E.map σ) :
    (iso σ hs i hi).mapTo f e e = iso σ hs i hi := by
  apply EC.Iso.ext
  rw [EC.Iso.mapTo_c]
  apply VariableChange.ext
  · apply Units.ext
    change f (-i) = -i
    rw [map_neg, fix]
  all_goals exact map_zero f

end Automorphism

open Cell Module PeriodBounds.GeometricFamilies

section Negation

variable {K : Type} [Field K] (A : EC K) (s : K →+* ℂ)

/-- Pullback by inversion in degree one, including integral coefficients. -/
theorem pullB_neg_one (R : Type) [Ring R] (x : (single A.scheme).HB (Sp.pt s) R 1) :
    pullB (Sp.pt s) R 1 (singleMap (-1 : A.End).mor) x = -x := by
  have := AGp.ExpTheory.assembled
  have := A.av.toGood.connected (Sp.pt s)
  let F := AddMonoidHom.mk'
    (fun f : A.agp ⟶ A.agp => pullB (Sp.pt s) R 1 (singleMap f.alg) x)
    (fun f g => AGp.pullB_single_add s f g x)
  have id : F (𝟙 A.agp) = x := by
    change pullS _ _ _ (singleMap (AGp.Hom.alg (𝟙 A.agp))) x = x
    rw [AGp.id_alg, singleMap_id, pullS_id]
    rfl
  rw [← EC.Hom.agp_alg, EC.Hom.agp_neg, EC.Hom.agp_one]
  exact (map_neg F (𝟙 A.agp)).trans (congrArg Neg.neg id)

include s in
/-- The de Rham action of inversion in degree one. -/
theorem pullD_neg_one (x : (single A.scheme).HD 1) :
    pullD 1 (singleMap (-1 : A.End).mor) x = -x := by
  have := AGp.ExpTheory.assembled
  have := Geo.Comparison.assembled
  have := A.av.toGood.connected (Sp.pt s)
  let F := AddMonoidHom.mk'
    (fun f : A.agp ⟶ A.agp => pullD 1 (singleMap f.alg) x)
    (fun f g => AGp.pullD_single_add s f g x)
  have id : F (𝟙 A.agp) = x := by
    change pullD 1 (singleMap (AGp.Hom.alg (𝟙 A.agp))) x = x
    rw [AGp.id_alg, singleMap_id, pullD_id]
    rfl
  rw [← EC.Hom.agp_alg, EC.Hom.agp_neg, EC.Hom.agp_one]
  exact (map_neg F (𝟙 A.agp)).trans (congrArg Neg.neg id)

end Negation

section Cohomology

variable {K : Type} [Field K] (σ : Geometry.R →+* K) (hs : σ Geometry.t = -1)
    (i : K) (hi : i ^ 2 = -1) (s : K →+* ℂ)

local notation "X" => single (EC.scheme (EC.map Geometry.E σ))

/-- The action on the cell used for both realizations. -/
def onCell : X ⟶ X := singleMap (iso σ hs i hi).hom.mor

/-- Composing twice gives the cell map induced by inversion. -/
theorem onCell_square :
    onCell σ hs i hi ≫ onCell σ hs i hi =
      singleMap (-1 : (Geometry.E.map σ).End).mor := by
  rw [onCell, ← singleMap_comp, ← EC.Hom.comp_mor, ← EC.Iso.trans_hom, square, EC.negIso_hom]

/-- Complex multiplication squares to minus one on first Betti cohomology. -/
theorem betti_square (R : Type) [Ring R] :
    (pullB (Sp.pt s) R 1 (onCell σ hs i hi)) ^ 2 = -1 := by
  apply LinearMap.ext
  intro x
  rw [pow_two]
  change pullS _ R 1 (onCell σ hs i hi) (pullS _ R 1 (onCell σ hs i hi) x) = -x
  rw [← pullS_comp_apply, onCell_square]
  exact pullB_neg_one _ s R x

include s in
/-- Complex multiplication squares to minus one on first de Rham cohomology. -/
theorem deRham_square :
    (pullD 1 (onCell σ hs i hi)) ^ 2 = -1 := by
  apply LinearMap.ext
  intro x
  rw [pow_two]
  change pullD 1 (onCell σ hs i hi) (pullD 1 (onCell σ hs i hi) x) = -x
  rw [← pullD_comp_apply, onCell_square]
  exact pullD_neg_one _ s x

end Cohomology

section Comparison

variable {K : Type} [Field K] {Y : Cell (SchFT K)} (s : K →+* ℂ) (u : Y ⟶ Y)
    (b : Basis (Fin 2) ℚ (Y.HB (Sp.pt s) ℚ 1))
    (d : Basis (Fin 2) K (Y.HN 1))

set_option maxHeartbeats 400000 in
/-- The integral matrix is read in the given Betti marking. Its
comparison uses the same morphism on naive de Rham cohomology. -/
theorem integral_comparison (sq : (pullB (Sp.pt s) ℚ 1 u) ^ 2 = -1)
    (lat : Y.IntegralBasis (Sp.pt s) 1 b)
    (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (fits : FitsPeriod (Sp.pt s) b d P) :
    let D := (LinearMap.toMatrix d d (pullN 1 u)).map s
    ∃ J : Matrix (Fin 2) (Fin 2) ℤ,
      J.map (algebraMap ℤ ℚ) = LinearMap.toMatrix b b (pullB (Sp.pt s) ℚ 1 u) ∧
      (J.map (algebraMap ℤ ℚ)) ^ 2 = -1 ∧
      (J.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) * P.val = P.val * D := by
  have := Geo.Comparison.assembled
  intro D
  obtain ⟨J, eq⟩ := lat.exists_matrix lat (pullB (Sp.pt s) ℤ 1 u) (pullB (Sp.pt s) ℚ 1 u)
    (fun x => postS_pullS _ _ (algebraMap ℤ ℚ).toAddMonoidHom u x)
  refine ⟨J, eq, ?_, ?_⟩
  · rw [eq, LinearMap.toMatrix_pow, sq, map_neg, LinearMap.toMatrix_one]
  · rw [eq]
    exact (FitsPeriod.square (s := s) (t := s) fits fits
      (g := pullB (Sp.pt s) ℚ 1 u) (f := pullN 1 u)
      (Expresses.toMatrix b b _) (Expresses.toMatrix d d _)
      (pullB (Sp.pt s) ℂ 1 u)
      (fun x => postS_pullS _ _ (algebraMap ℚ ℂ).toAddMonoidHom u x)
      (period_pull u s)).symm

/-- A basis adapted to the actual Hodge line gives the triangular
comparison needed for both symmetric-power generators. -/
theorem upper (first : Y.periodN s 1 (d 0) ∈ Y.F s 1 1)
    (second : Y.periodN s 1 (d 1) ∉ Y.F s 1 1) :
    ((LinearMap.toMatrix d d (pullN 1 u)).map s) 1 0 = 0 := by
  have := Geo.Comparison.assembled
  let D := LinearMap.toMatrix d d (pullN 1 u)
  let F := Y.F s 1 1
  have m : Y.periodN s 1 (pullN 1 u (d 0)) ∈ F := by
    rw [period_pull]
    exact pullB_mem_F u first
  have e : pullN 1 u (d 0) = D 0 0 • d 0 + D 1 0 • d 1 := by
    simpa only [Fin.sum_univ_two] using (Expresses.toMatrix d d (pullN 1 u)).eq 0
  rw [e, map_add, map_smulₛₗ, map_smulₛₗ] at m
  have tail := F.sub_mem m (F.smul_mem (s (D 0 0)) first)
  rw [add_sub_cancel_left] at tail
  change s (D 1 0) = 0
  by_contra nz
  exact second ((F.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr nz)).mp tail)

end Comparison
end SectionConjecture.LogBound.LegendreBlock.CMGeometric
end
