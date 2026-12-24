import Mathlib.Topology.Algebra.Module.FiniteDimension
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.PartI.Defect
import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.Ideal.Cotangent.Localization

/-!
# Nonnegativity of the logarithmic defect

For the rank bound in draft §5 (`defect`), a divided chart coordinate of a
rational point lies in the diagonal embedding of the number field. Its limit
lies in the finite-dimensional span over `ℚ_[p]` of that diagonal embedding.
-/

open CategoryTheory AlgebraicGeometry SAV IsLocalRing
open TauCeti.AlgebraicGeometry TauCeti.AlgHom

namespace SectionConjecture.AV.OriginChart

noncomputable section

variable {K : Type} [Field K]

attribute [local instance] RingHom.ker_isPrime

/-- At a regular rational point, the augmentation cotangent space has the
dimension of the local ring. -/
private theorem finrank_at_augmentation {R : Type} [CommRing R] [Algebra K R]
    (e : R →ₐ[K] K) (S : Type) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S (RingHom.ker (e : R →+* K))] [IsRegularLocalRing S] :
    (Module.finrank K (RingHom.ker (e : R →+* K)).Cotangent : WithBot ℕ∞) = ringKrullDim S := by
  let I := RingHom.ker (e : R →+* K)
  have : I.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun x ↦ ⟨algebraMap K R x, e.commutes x⟩)
  let : Algebra K S := Algebra.restrictScalars K R S
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq' rfl
  let E := (Ideal.cotangentLocalizationEquiv (Rₚ := S) I).restrictScalars K
  have hres : Module.finrank K (ResidueField S) = 1 := by
    refine Module.finrank_of_bijective_algebraMap ⟨(algebraMap K _).injective, ?_⟩
    intro x
    obtain ⟨a, ha⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdeal I S).surjective x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨e r, ?_⟩
    have hc : Ideal.Quotient.mk I (algebraMap K R (e r)) = Ideal.Quotient.mk I r :=
      Ideal.Quotient.eq.mpr (by
        rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes,
          Algebra.algebraMap_self_apply, sub_self])
    exact (congrArg (IsLocalization.AtPrime.equivQuotMaximalIdeal I S) hc).trans ha
  have : IsScalarTower K (ResidueField S) (CotangentSpace S) :=
    IsScalarTower.to₁₃₄ K S _ _
  have h := Module.finrank_mul_finrank K (ResidueField S) (CotangentSpace S)
  rw [hres, one_mul] at h
  rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace S).mp inferInstance, h]
  exact congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) E.finrank_eq

/-- The cotangent space of an origin chart has the dimension of the variety. -/
theorem finrank_cotangent_origin {A : AbVar K} (O : OriginChart A) :
    Module.finrank K (RingHom.ker (O.origin : O.R →+* K)).Cotangent = A.dimNat := by
  let x := kernelPoint O.origin
  let S := (Spec (CommRingCat.of O.R)).presheaf.stalk x
  let : Algebra O.R S := StructureSheaf.stalkAlgebra O.R x
  have : IsLocalization.AtPrime S (RingHom.ker (O.origin : O.R →+* K)) := by
    change @IsLocalization O.R _ (RingHom.ker (O.origin : O.R →+* K)).primeCompl S _
      (StructureSheaf.stalkAlgebra O.R x)
    simpa only [kernelPoint_asIdeal] using!
      (StructureSheaf.IsLocalization.to_stalk O.R (kernelPoint O.origin))
  have : Smooth A.sch.hom := inferInstanceAs (Smooth A.toTC.toOver.hom)
  have : IrreducibleSpace A.sch.left := inferInstanceAs (IrreducibleSpace A.toTC.toScheme)
  have : IsRegularLocalRing S :=
    isRegularLocalRing_stalk_of_smooth (O.inclusion.left ≫ A.sch.hom) x
  have hc : IsClosed ({O.inclusion.left x} : Set A.sch.left) := by
    convert isClosed_image (O.toChart.point O.origin) using 2
    exact congrArg (fun y : PrimeSpectrum K ↦ O.inclusion.left ((specMap O.origin).left y))
      (Subsingleton.elim _ _)
  have h : (Module.finrank K (RingHom.ker (O.origin : O.R →+* K)).Cotangent : WithBot ℕ∞) =
      A.dim := by
    rw [finrank_at_augmentation O.origin S]
    change ringKrullDim ((spec K O.R).left.presheaf.stalk x) = topologicalKrullDim A.sch.left
    rw [← ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed A.sch.hom hc,
      ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion]
  simp [AbVar.dimNat, ← h]

/-- Lifts of a cotangent basis detect all derivations at the origin. This gives
coordinates for the logarithmic rank bound in draft §5. -/
theorem exists_tangent_coordinates {A : SAV.AbVar K}
    (O : OriginChart A) :
    ∃ a : Fin A.dimNat → O.R,
      ∀ {L : Type} [Field L] [Algebra K L] (z : O.R →ₗ[K] L),
        (∀ r s, z (r * s) = z r * O.atZero L s + O.atZero L r * z s) →
        (∀ i, z (a i) = 0) → z = 0 := by
  let I := RingHom.ker (O.origin : O.R →+* K)
  have : IsNoetherianRing O.R := Algebra.FiniteType.isNoetherianRing K O.R
  have : Module.Finite K I.Cotangent := TauCeti.AlgHom.finite_cotangent_ker O.origin
  let b := Module.finBasisOfFinrankEq K I.Cotangent O.finrank_cotangent_origin
  choose a ha using fun i ↦ I.toCotangent_surjective (b i)
  refine ⟨fun i ↦ a i, ?_⟩
  intro L _ _ z hz hzero
  let zI : I →ₗ[K] L := z.comp (I.restrictScalars K).subtype
  have hprod (x y : I) : zI (x * y) = 0 := by
    change z ((x : O.R) * (y : O.R)) = 0
    have hx : O.origin x = 0 := x.property
    have hy : O.origin y = 0 := y.property
    rw [hz]
    simp [OriginChart.atZero, hx, hy]
  let q := Ideal.Cotangent.lift zI hprod
  have hq : q = 0 := by
    apply b.ext
    intro i
    rw [← ha, LinearMap.zero_apply]
    exact hzero i
  have hI (x : I) : z x = 0 := by
    change zI x = 0
    rw [← Ideal.Cotangent.lift_toCotangent zI hprod, show Ideal.Cotangent.lift zI hprod = 0 from hq,
      LinearMap.zero_apply]
  have hone : z 1 = 0 := by
    have he : z 1 = z 1 + z 1 := by simpa only [mul_one, map_one, one_mul] using hz 1 1
    exact (add_left_cancel ((add_zero (z 1)).trans he)).symm
  have hconst (r : K) : z (algebraMap K O.R r) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, smul_zero]
  apply LinearMap.ext
  intro r
  let x : I := ⟨r - algebraMap K O.R (O.origin r), by simp [I]⟩
  have he := hI x
  change z (r - algebraMap K O.R (O.origin r)) = 0 at he
  rwa [map_sub, hconst, sub_zero] at he

end
end SectionConjecture.AV.OriginChart

namespace SectionConjecture

open AV Filter Topology
open scoped TensorProduct

noncomputable section

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

private def diagonalEmbed : K →ₗ[ℚ] ((K →+* ℂ_[p]) → ℂ_[p]) where
  toFun x σ := σ x
  map_add' x y := funext fun σ ↦ map_add σ x y
  map_smul' c x := by
    funext σ
    simp only [Pi.smul_apply, Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]

private abbrev diagonalSpace := (LinearMap.liftBaseChange ℚ_[p] (diagonalEmbed (K := K) p)).range

private theorem diagonalEmbed_mem (x : K) : diagonalEmbed p x ∈ diagonalSpace (K := K) p :=
  ⟨1 ⊗ₜ[ℚ] x, by rw [LinearMap.liftBaseChange_tmul, one_smul]⟩

private theorem finrank_diagonalSpace_le :
    Module.finrank ℚ_[p] (diagonalSpace (K := K) p) ≤ Module.finrank ℚ K := by
  have h := (LinearMap.liftBaseChange ℚ_[p] (diagonalEmbed (K := K) p)).finrank_range_le
  rwa [Module.finrank_baseChange] at h

omit [NumberField K] in
private theorem chart_point_descend {A : SAV.AbVar K} {L : Type} [Field L] [Algebra K L]
    (C : Chart A) (d : C.R →ₐ[K] L) {x : A.Point K}
    (hd : C.point d = A.map (Algebra.ofId K L) x) :
    ∃ c : C.R →ₐ[K] K, C.point c = x := by
  obtain ⟨c, hc⟩ := SAV.lift_spec_patch C.inclusion (Additive.toMul x) (by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) y default]
    change AV.image x ∈ _
    rw [← AV.image_map (Algebra.ofId K L) x, ← hd]
    exact ⟨_, rfl⟩)
  exact ⟨c, congrArg Additive.ofMul hc⟩

private theorem logTuple_mem_diagonalSpace {A : SAV.AbVar K} (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) (P : A.Point K) (r : O.R) :
    (fun σ ↦ (OriginChart.logTuple u P σ r : ℂ_[p])) ∈ diagonalSpace (K := K) p := by
  classical
  let σ₀ : K →+* ℂ_[p] := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ_[p]).toRingHom
  choose v hv hlim using fun σ ↦ (u σ).spec (A.map (Algebra.ofId K (EmbCp p σ)) P)
  let c (n : ℕ) : O.R →ₐ[K] K :=
    if h : ∃ a : O.R →ₐ[K] K, O.toChart.point a = n.factorial • P then h.choose else O.origin
  have hc : ∀ᶠ n in atTop, O.toChart.point (c n) = n.factorial • P := by
    filter_upwards [hv σ₀] with n hn
    have h : ∃ a : O.R →ₐ[K] K, O.toChart.point a = n.factorial • P :=
      chart_point_descend O.toChart (v σ₀ n) (by simpa only [map_nsmul] using hn)
    simpa only [c, dite_eq_left h] using h.choose_spec
  have htend : Tendsto (fun n : ℕ ↦ diagonalEmbed p ((c n r - O.origin r) / (n.factorial : K)))
      atTop (𝓝 fun σ ↦ (OriginChart.logTuple u P σ r : ℂ_[p])) := by
    apply tendsto_pi_nhds.mpr
    intro σ
    refine ((hlim σ r).2).congr' ?_
    filter_upwards [hc, hv σ] with n hn hm
    have hap : (Algebra.ofId K (EmbCp p σ)).comp (c n) = v σ n := by
      apply O.toChart.point_injective
      rw [← O.toChart.map_point, hn, map_nsmul, hm]
    have he : (v σ n r : ℂ_[p]) = σ (c n r) :=
      (DFunLike.congr_fun hap r).symm
    change (v σ n r - O.atZero (EmbCp p σ) r) / (n.factorial : EmbCp p σ) =
      σ ((c n r - O.origin r) / (n.factorial : K))
    rw [map_div₀, map_sub, map_natCast]
    exact congrArg (fun x : ℂ_[p] ↦ (x - σ (O.origin r)) / (n.factorial : ℂ_[p])) he
  exact (diagonalSpace (K := K) p).closed_of_finiteDimensional.mem_of_tendsto htend
    (Eventually.of_forall fun _ ↦ diagonalEmbed_mem p _)

private def evalLogCoordinate {A : SAV.AbVar K} (O : OriginChart A) (r : O.R) :
    (∀ σ : K →+* ℂ_[p], O.R → EmbCp p σ) →ₗ[ℚ_[p]] ((K →+* ℂ_[p]) → ℂ_[p]) where
  toFun z σ := z σ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem evalLogCoordinate_mem {A : SAV.AbVar K} (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ))
    (z : defectLogSpace p A O u) (r : O.R) : evalLogCoordinate p O r z ∈ diagonalSpace (K := K) p := by
  have hle : defectLogSpace p A O u ≤ (diagonalSpace (K := K) p).comap (evalLogCoordinate p O r) := by
    change (LinearMap.range (MordellWeil.extend p (OriginChart.logTuple u))) ≤ _
    rw [MordellWeil.range_extend]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨P, rfl⟩
    exact logTuple_mem_diagonalSpace p O u P r
  exact hle z.property

omit [NumberField K] in
private theorem logSpace_tangent {A : SAV.AbVar K} (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ))
    (v : defectLogSpace p A O u) (σ : K →+* ℂ_[p]) :
    ∃ z : O.R →ₗ[K] EmbCp p σ,
      (∀ r, z r = v.val σ r) ∧
      ∀ r s, z (r * s) = z r * O.atZero (EmbCp p σ) s + O.atZero (EmbCp p σ) r * z s := by
  let : IsTopologicalRing (EmbCp p σ) := inferInstanceAs (IsTopologicalRing ℂ_[p])
  obtain ⟨c, hc⟩ := (MordellWeil.mem_range_extend_iff p (OriginChart.logTuple u) v.val).mp
    v.property
  let z : O.R →ₗ[K] EmbCp p σ := ∑ x ∈ c.support,
    c x • ((u σ).spec (A.map (Algebra.ofId K (EmbCp p σ)) x)).linear
  refine ⟨z, ?_, ?_⟩
  · intro r
    rw [← hc]
    simp only [z, LinearMap.sum_apply, LinearMap.smul_apply, OriginChart.HasLog.linear_apply,
      Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
    rfl
  · intro r s
    have hprod (x : A.Point K) := ((u σ).spec (A.map (Algebra.ofId K (EmbCp p σ)) x)).mul r s
    simp only [z, LinearMap.sum_apply, LinearMap.smul_apply, OriginChart.HasLog.linear_apply,
      Finset.sum_mul, Finset.mul_sum]
    simp_rw [hprod, smul_add, Finset.sum_add_distrib]
    congr 1 <;> (apply Finset.sum_congr rfl; intro x _; simp only [Algebra.smul_def]; ring)

set_option maxHeartbeats 400000 in
/-- The nonnegativity in draft §5 follows by evaluating each log tuple at
coordinates detecting all tangent vectors at the origin. -/
theorem finrank_defectLogSpace_le (A : SAV.AbVar K) (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :
    Module.finrank ℚ_[p] (defectLogSpace p A O u) ≤ Module.finrank ℚ K * A.dimNat := by
  obtain ⟨a, ha⟩ := O.exists_tangent_coordinates
  let V := diagonalSpace (K := K) p
  let D := defectLogSpace p A O u
  let e : D →ₗ[ℚ_[p]] (Fin A.dimNat → V) := LinearMap.pi fun i ↦
    ((evalLogCoordinate p O (a i)).comp D.subtype).codRestrict V
      (fun z ↦ evalLogCoordinate_mem p O u z (a i))
  have he0 (z : D) (hz : e z = 0) : z = 0 := by
    apply Subtype.ext
    funext σ r
    obtain ⟨d, hd, hmul⟩ := logSpace_tangent p O u z σ
    have hd0 : d = 0 := ha d hmul fun i ↦ by
      rw [hd]
      exact congrArg (fun w : Fin A.dimNat → V ↦ (w i).val σ) hz
    rw [← hd, hd0]
    rfl
  have he : Function.Injective e := by
    intro x y hxy
    exact sub_eq_zero.mp (he0 (x - y) (by rw [map_sub, hxy, sub_self]))
  have hdim := LinearMap.finrank_le_finrank_of_injective he
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm A.dimNat] at hdim
  exact hdim.trans (Nat.mul_le_mul_right _ (finrank_diagonalSpace_le p))

end
end SectionConjecture
