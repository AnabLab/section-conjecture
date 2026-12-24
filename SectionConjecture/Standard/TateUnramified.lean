import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.PartI.HermiteMinkowski
import SectionConjecture.PartI.CyclotomicGalS
import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.AbelianVarieties.PrimeToPReduction
import SectionConjecture.Standard.AbelianModel
import SectionConjecture.LogBound.Extension.Models

/-!
# `T_pA` is unramified outside finitely many primes

For an abelian variety `A` over a number field `L`, the Galois action on `T_pA` factors through
`G_{L,S} = Gal(L_S/L)` for a finite set `S` of rational primes: every inertia group at a place
whose residue characteristic lies outside `S` acts trivially. This is what lets Poitou–Tate
duality over `G_{L,S}` (`Standard/PoitouTate.lean`) apply to `T_pA`.

## References

* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968),
  492–517, §1, Theorem 1 (the criterion of Néron–Ogg–Shafarevich).
* J. S. Milne, *Abelian Varieties*, course notes v2.0, Chapter IV, Theorem 3.5.
-/

noncomputable section

namespace SectionConjecture.Standard

/-- A finitely generated ℤ-subalgebra of a number field lies in every valuation
subring whose residue characteristic avoids a finite set. -/
theorem exists_finset_le_valuationSubring {L : Type*} [Field L] [NumberField L]
    (R : Subalgebra ℤ L) [Algebra.FiniteType ℤ R] :
    ∃ S : Finset ℕ, ∀ O : ValuationSubring L, ringChar (IsLocalRing.ResidueField O) ∉ S →
      ∀ x ∈ R, x ∈ O := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  have hdenom (x : R) : ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : L) * (x : L)) := by
    have hx : IsAlgebraic ℤ (x : L) := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x : L))
    obtain ⟨n, w, hn, hw⟩ := hx.exists_nsmul_eq (integralClosure ℤ L)
    refine ⟨n, hn, ?_⟩
    rw [← nsmul_eq_mul, hw]
    exact w.property
  choose n hn hint using hdenom
  refine ⟨s.biUnion fun x ↦ (n x).divisors, fun O hO x hx ↦ ?_⟩
  let y : R := ⟨x, hx⟩
  change R.val y ∈ O
  have hy : y ∈ Algebra.adjoin ℤ (s : Set R) := hs.symm ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (p := fun z _ ↦ R.val z ∈ O) ?_ ?_ ?_ ?_ hy
  · intro z hz
    have hne : IsLocalRing.residue O (n z : O) ≠ 0 := by
      intro hzero
      rw [map_natCast] at hzero
      exact hO (Finset.mem_biUnion.mpr
        ⟨z, hz, Nat.mem_divisors.mpr ⟨ringChar.dvd hzero, hn z⟩⟩)
    obtain ⟨u, hu⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
      ((hint z).tower_top (A := O))
    have hunit : algebraMap O L (↑u : O) = (n z : L) := by
      rw [hu, map_natCast]
    have hprod : algebraMap O L ((↑(u⁻¹) : O) * w) = (z : L) := by
      apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hn z))
      calc
        (n z : L) * algebraMap O L ((↑(u⁻¹) : O) * w) =
            algebraMap O L ((↑u : O) * ((↑(u⁻¹) : O) * w)) := by
          simp only [map_mul, hunit]
        _ = (n z : L) * (z : L) := by
          rw [← mul_assoc, Units.mul_inv, one_mul, hw]
    change (z : L) ∈ O
    rw [← hprod]
    exact ((↑(u⁻¹) : O) * w).property
  · intro a
    rw [AlgHom.commutes]
    exact intCast_mem O a
  · intro z w _ _ hz hw
    rw [map_add]
    exact O.add_mem _ _ hz hw
  · intro z w _ _ hz hw
    rw [map_mul]
    exact O.mul_mem _ _ hz hw

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open scoped MonObj CategoryTheory.Obj

/-- The pullback of a group object in the slice is Cartesian in the `AGp` presentation. -/
private def cart_fromCommOver_pullback {S T : Scheme.{0}} (u : S ⟶ T) (G : AGp T) :
    let X := (Over.pullback u).obj G.over
    let : IsSFT X.hom := (G.alg.baseChange u).sft
    AGp.Cart u (AGp.fromCommOver X) G := by
  dsimp only
  refine ⟨G.alg.cart u, ?_⟩
  intro R _ s t e x y
  subst t
  let X := (Over.pullback u).obj G.over
  let : IsSFT X.hom := (G.alg.baseChange u).sft
  let H := AGp.fromCommOver X
  let ψ (z : H.pt s) : Over.mk s.hom ⟶ X := (AGp.evalOverRaw X s).symm z
  let h := (Over.mapPullbackAdj u).homEquiv (Over.mk s.hom) G.over
  have he (z : H.pt s) :
      AGp.cartRaw H G (G.alg.cart u) rfl z = G.evalOver (u.pt s) (h.symm (ψ z)) := rfl
  have hadd : ψ (x + y) = ψ x * ψ y := by
    change Additive.toMul ((AGp.fromCommOverEquiv X s)
      ((AGp.fromCommOverEquiv X s).symm
        ((AGp.fromCommOverEquiv X s) x + (AGp.fromCommOverEquiv X s) y))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  change AGp.cartRaw H G (G.alg.cart u) rfl (x + y) = _
  rw [he, he, he, hadd]
  have hmul := adjunction_homEquiv_symm_mul (Over.mapPullbackAdj u)
    (Over.mk s.hom) G.over (ψ x) (ψ y)
  exact (congrArg (G.evalOver (u.pt s)) hmul).trans (G.evalOver_mul _ _)

private theorem isMonHom_asOver_fromCommOver {S : Scheme.{0}} (X Y : Over S)
    [IsSFT X.hom] [IsSFT Y.hom] [GrpObj X] [GrpObj Y] [IsCommMonObj X] [IsCommMonObj Y]
    (f : AGp.fromCommOver X ⟶ AGp.fromCommOver Y) :
    IsMonHom (M := X) (N := Y) f.asOver := by
  have h := (inferInstance : IsMonHom f.asOver)
  change @IsMonHom _ _ _ X Y (AGp.fromCommOver X).overGrp.toMonObj
    (AGp.fromCommOver Y).overGrp.toMonObj f.asOver at h
  rwa [AGp.overGrp_fromCommOver X, AGp.overGrp_fromCommOver Y] at h

/-- An integral model of an abelian variety gives good reduction at each valuation ring
containing its coefficient ring. -/
theorem hasGoodReduction_of_integral_abelian_model {k : Type} [Field k]
    (A : SAV.AbVar k) (R : Subalgebra ℤ k) (B : AGp (Sp R)) (hB : B.AbVar)
    (c : AGp.Cart (Sp.map R.val.toRingHom) (LogBound.Vertical.model A) B)
    (O : ValuationSubring k) (hRO : ∀ r : R, (r : k) ∈ O) : A.HasGoodReduction O := by
  let f : R →+* O := R.val.toRingHom.codRestrict O.toSubring hRO
  let u := Sp.map f
  let G := B.baseChange u
  let v := Sp.map (algebraMap O k)
  have huv : v ≫ u = Sp.map R.val.toRingHom := by
    rw [← Sp.map_comp]
    rfl
  have hG := hB.baseChange u
  let X := (Over.pullback v).obj G.over
  let : IsSFT X.hom := (G.alg.baseChange v).sft
  let d := ((cart_fromCommOver_pullback v G).comp (B.cart u)).cast huv
  let e := d.iso c
  have hg : IsMonHom (M := X) (N := A.sch) e.hom.asOver := by
    have : IsSFT A.sch.hom := AGp.isSFT_of_over_field A.sch
    exact isMonHom_asOver_fromCommOver X A.sch e.hom
  refine ⟨{
    sch := G.over
    proper := hG.projective.isProper
    smooth := hG.smooth
    geometricallyConnected := hG.geo
    generic := {
      hom := e.hom.asOver
      inv := e.inv.asOver
      hom_inv_id := calc
        e.hom.asOver ≫ e.inv.asOver = (e.hom ≫ e.inv).asOver :=
          (AGp.asOver_comp e.hom e.inv).symm
        _ = AGp.Hom.asOver (𝟙 (AGp.fromCommOver X)) := congrArg AGp.Hom.asOver e.hom_inv_id
        _ = 𝟙 _ := AGp.asOver_id
      inv_hom_id := calc
        e.inv.asOver ≫ e.hom.asOver = (e.inv ≫ e.hom).asOver :=
          (AGp.asOver_comp e.inv e.hom).symm
        _ = AGp.Hom.asOver (𝟙 (LogBound.Vertical.model A)) := congrArg AGp.Hom.asOver e.inv_hom_id
        _ = 𝟙 _ := AGp.asOver_id }
    isMonHom_generic := hg }⟩

end

section

open TauCeti SAV IsLocalRing
open scoped Pointwise

open PartI (ramKernel)

variable {L : Type} [Field L] (A : AbVar L) (Lb : Type) [Field Lb]
  [Algebra L Lb] [IsAlgClosure L Lb] (p : ℕ) [Fact p.Prime]

omit [IsAlgClosure L Lb] in
private theorem globalTateRep_eq_of_inertia_goodReduction (W : ValuationSubring Lb)
    (hpW : ringChar (ResidueField W) ≠ p)
    (hgood : A.HasGoodReduction (W.comap (algebraMap L Lb)))
    (τ : ValuationSubring.decompositionSubgroup L W) (hτ : τ ∈ ValuationSubring.inertiaSubgroup L W)
    (t : globalTateRep A Lb p) : (globalTateRep A Lb p).ρ τ.val t = t := by
  let O := W.comap (algebraMap L Lb)
  obtain ⟨𝒜⟩ := hgood
  have hpO : (p : ResidueField O) ≠ 0 := fun h ↦
    hpW ((ringChar_residueField_comap W).symm.trans
      (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h))
  have hunit : IsUnit (p : O) := (residue_ne_zero_iff_isUnit _).mp (by
    simpa only [map_natCast] using hpO)
  have hτW (x : Lb) : τ.val x ∈ W ↔ x ∈ W := by
    have hstab : τ.val • W = W := MulAction.mem_stabilizer_iff.mp τ.property
    simpa only [hstab, AlgEquiv.smul_def] using
      (ValuationSubring.smul_mem_pointwise_smul_iff (g := τ.val) (x := x) (S := W))
  have hI (x : Lb) (hx : x ∈ W) : W.valuation (τ.val x - x) < 1 := by
    let z : W := ⟨x, hx⟩
    change W.valuation ((τ • z - z : W) : Lb) < 1
    rw [← ValuationSubring.valuation_lt_one_iff, ← residue_eq_zero_iff, map_sub,
      sub_eq_zero, ResidueField.residue_smul]
    exact congrArg (fun f : ResidueField W ≃+* ResidueField W ↦ f (residue W z))
      (MonoidHom.mem_ker.mp hτ)
  have hredT := 𝒜.tateReduction_map_of_inertia rfl p τ.val hτW hI t
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  let x := (TateModule.proj n (t : TateModule p (A.Point Lb)) : A.Point Lb)
  change A.map τ.val.toAlgHom x = x
  have hx : p ^ n • x = 0 := AddSubgroup.torsionBy.nsmul_iff.mp
    (TateModule.proj n (t : TateModule p (A.Point Lb))).property
  have hred : 𝒜.reduction rfl (A.map τ.val.toAlgHom x) = 𝒜.reduction rfl x :=
    congrArg (fun z : 𝒜.SpecialTate (W := W) rfl p ↦ (TateModule.proj n z).val) hredT
  rw [← sub_eq_zero]
  refine 𝒜.eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero rfl (m := p ^ n) ?_ ?_ ?_
  · simpa only [Nat.cast_pow] using hunit.pow n
  · rw [smul_sub, ← map_nsmul, hx, map_zero, sub_self]
  · rw [map_sub, hred, sub_self]

private theorem isClosed_fixing_globalTateRep (t : globalTateRep A Lb p) :
    IsClosed {σ : Gal(Lb/L) | (globalTateRep A Lb p).ρ σ t = t} := by
  let x : TateModule p (A.Point Lb) := t
  let a (n : ℕ) : A.Point Lb := TateModule.proj n x
  have he : {σ : Gal(Lb/L) | (globalTateRep A Lb p).ρ σ t = t} =
      ⋂ n : ℕ, {σ : Gal(Lb/L) | A.map σ.toAlgHom (a n) = a n} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h n ↦ congrArg (fun z : TateModule p (A.Point Lb) ↦
      (TateModule.proj n z : A.Point Lb)) h, fun h ↦ TateModule.ext fun n ↦ Subtype.ext (h n)⟩
  rw [he]
  exact isClosed_iInter fun n ↦ (isLocallyConstant_map_apply (a n)).isClosed_fiber _

/-- If an abelian variety has good reduction away from a finite set of residue characteristics,
the `p`-adic Tate action kills the closed normal subgroup generated by inertia away from that
set and `p`. -/
theorem exists_finset_ramKernel_acts_trivially_globalTateRep_of_goodReduction
    (hgood : ∃ T : Finset ℕ, ∀ O : ValuationSubring L,
      ringChar (ResidueField O) ∉ T → A.HasGoodReduction O) :
    ∃ S : Finset ℕ, ∀ σ ∈ ramKernel L Lb (S : Set ℕ), ∀ t : globalTateRep A Lb p,
      (globalTateRep A Lb p).ρ σ t = t := by
  obtain ⟨T, hT⟩ := hgood
  let S := insert p T
  let f := (globalTateRep A Lb p).ρ.toMonoidHom
  have hmem {σ : Gal(Lb/L)} : σ ∈ f.ker ↔
      ∀ t : globalTateRep A Lb p, (globalTateRep A Lb p).ρ σ t = t := by
    rw [MonoidHom.mem_ker]
    refine ⟨fun h t ↦ congrArg (fun a ↦ a t) h, fun h ↦ ?_⟩
    exact ContinuousLinearMap.ext fun t ↦ h t
  have hclosed : IsClosed (f.ker : Set Gal(Lb/L)) := by
    have hset : (f.ker : Set Gal(Lb/L)) =
        ⋂ t : globalTateRep A Lb p, {σ | (globalTateRep A Lb p).ρ σ t = t} := by
      ext σ
      simpa only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq] using (hmem (σ := σ))
    rw [hset]
    exact isClosed_iInter (isClosed_fixing_globalTateRep A Lb p)
  have hle : ramKernel L Lb (S : Set ℕ) ≤ f.ker := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) hclosed
    rintro σ ⟨W, hW, τ, hτ, rfl⟩
    have hpW : ringChar (ResidueField W) ≠ p := fun h ↦
      hW (h ▸ Finset.mem_insert_self p T)
    have hgoodW : A.HasGoodReduction (W.comap (algebraMap L Lb)) := by
      apply hT
      rw [ringChar_residueField_comap]
      exact fun h ↦ hW (Finset.mem_insert_of_mem h)
    exact hmem.mpr (globalTateRep_eq_of_inertia_goodReduction A Lb p W hpW hgoodW τ hτ)
  exact ⟨S, fun σ hσ ↦ hmem.mp (hle hσ)⟩

end

open TauCeti SAV
open PartI (ramKernel)

variable {L : Type} [Field L] [NumberField L] (A : AbVar L) (Lb : Type) [Field Lb]
  [Algebra L Lb] [IsAlgClosure L Lb] (p : ℕ) [Fact p.Prime]

/-- **Standard result.** `T_pA` is unramified outside finitely many primes: for an abelian variety
`A` over a number field `L`, there is a finite set `S` of rational primes such that
`ramKernel L L̄ S`, the closed normal subgroup of `Gal(L̄/L)` generated by the inertia groups at
the places of residue characteristic outside `S`, acts trivially on `T_pA`.

Take `S` to consist of `p` and the residue characteristics of the finitely many places of bad
reduction of `A` (a model of `A` over `L` spreads out to an abelian scheme over `O_L[1/N]` for some
`N ≠ 0`). At a place `v` of good reduction with `v ∤ p`, the inertia group acts trivially on
`T_pA` by the criterion of Néron–Ogg–Shafarevich (J.-P. Serre and J. Tate, *Good reduction of
abelian varieties*, Ann. of Math. 88 (1968), §1, Theorem 1; J. S. Milne, *Abelian Varieties*,
IV.3.5). The elements acting trivially form a closed normal subgroup, which therefore contains
`ramKernel L L̄ S`. -/
theorem exists_finset_ramKernel_acts_trivially_globalTateRep :
    ∃ S : Finset ℕ, ∀ σ ∈ ramKernel L Lb (S : Set ℕ), ∀ t : globalTateRep A Lb p,
      (globalTateRep A Lb p).ρ σ t = t := by
  apply exists_finset_ramKernel_acts_trivially_globalTateRep_of_goodReduction A Lb p
  obtain ⟨R, hR, B, hB, ⟨c⟩⟩ := exists_integral_abelian_model (LogBound.Vertical.model_abVar A)
  obtain ⟨S, hS⟩ := exists_finset_le_valuationSubring R
  exact ⟨S, fun O hO ↦ hasGoodReduction_of_integral_abelian_model A R B hB c O
    (fun r ↦ hS O hO r r.2)⟩

end SectionConjecture.Standard
