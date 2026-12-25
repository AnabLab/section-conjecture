import SectionConjecture.Standard.PolarizationPairing
import SectionConjecture.Standard.CupCoboundary

/-!
# Kummer classes are isotropic for the Weil pairing of a polarization

Let `A` be an abelian variety over `K`, `M` a line bundle on `A` and `L ⊇ K` a field. For a point
`R` of `A` over `L̄` with `n R` rational over `L`, the cocycle `σ ↦ σ R - R` of `G_L` in `A[n]`
lifts to the theta group of `nM`: if `h` is a function with divisor
`n (t_R M - M) - (t_{nR} M - M)`, then `t_{-R}(σ h - h)` has divisor `n (t_{σR-R} M - M)`, and
these functions form a cocycle (`TranslationSystem.isFrame_kummer`, `kummer_frame_mul`). Comparing
the lifts for `R`, `R'` and `R + R'` shows that the cup product of the two Kummer cocycles for the
commutator pairing of `M` is the coboundary of a cochain with values in `L̄ˣ`
(`exists_unit_cochain`); so its class in the Brauer group of `L` is zero. This is the argument of
Yu. Zarhin, *Noncommutative cohomology and Mumford groups*, Math. Notes 15 (1974), 241–244; see
also B. Poonen and E. Rains, *Random maximal isotropic subspaces and Selmer groups*, J. Amer. Math.
Soc. 25 (2012), §4. It needs no duality.

Over a nonarchimedean local field of characteristic zero, these cochains at all levels `p^k` give
`cup_kummer_eq_zero`: the cup product of two Kummer classes in `H²(G_L, ℤ_p(1))` is zero.
-/

open TauCeti SAV AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (base base_map model model_abVar points points_map
  points_symm)

namespace SectionConjecture.Standard

noncomputable section

variable {K : Type} [Field K] {A : AbVar K} (M : (model A).alg.X.Line) {L : Type} [Field L]
  [Algebra K L]

/-- A point over `L̄` that is fixed by a set of automorphisms comes from a subfield fixed by them,
so the functions attached to it can be chosen to be fixed by them. -/
theorem exists_fixed_div [CharZero L] (n : ℕ) (R : A.Point (AlgebraicClosure L)) :
    ∃ h, (thetaSystem M (AlgebraicClosure L)).div h =
        n • ((thetaSystem M (AlgebraicClosure L)).td (points A _ R)
            (thetaSystem M (AlgebraicClosure L)).M - (thetaSystem M (AlgebraicClosure L)).M) -
          ((thetaSystem M (AlgebraicClosure L)).td (n • points A _ R)
            (thetaSystem M (AlgebraicClosure L)).M - (thetaSystem M (AlgebraicClosure L)).M) ∧
      ∀ σ : Field.absoluteGaloisGroup L, A.act (K := L) σ R = R →
        Theta.mapUnit (model A) (galHom K σ) h = h := by
  let H : Subgroup (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) :=
    { carrier := {σ | A.act (K := L) σ R = R}
      one_mem' := A.act_one (K := L) R
      mul_mem' {σ τ} hσ hτ := by
        change A.act (K := L) (σ * τ) R = R
        rw [show A.act (K := L) (σ * τ) R = _ from A.act_mul (K := L) σ τ R,
          show A.act (K := L) τ R = R from hτ, show A.act (K := L) σ R = R from hσ]
      inv_mem' {σ} hσ := by
        change A.act (K := L) σ⁻¹ R = R
        conv_lhs => rw [← show A.act (K := L) σ R = R from hσ]
        rw [← show A.act (K := L) (σ⁻¹ * σ) R = _ from A.act_mul (K := L) σ⁻¹ σ R,
          inv_mul_cancel]
        exact A.act_one (K := L) R }
  let F := IntermediateField.fixedField H
  let e : F →ₐ[K] AlgebraicClosure L := F.val.restrictScalars K
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : A.Point F, A.map e R₀ = R :=
    spec_descent_of_fixed (X := A.sch) e (fun σ : H ↦ galHom K (K := L) σ.1)
      (fun x hx ↦ ⟨⟨x, fun σ ↦ hx σ⟩, rfl⟩) R fun σ ↦ σ.2
  obtain ⟨h, hh⟩ := (thetaSystem M F).exists_div_nsmul n (points A F R₀)
  refine ⟨Theta.mapUnit (model A) e (-h), ?_, fun σ hσ ↦ ?_⟩
  · have h1 : (thetaSystem M (AlgebraicClosure L)).div (Theta.mapUnit (model A) e (-h)) =
        Theta.mapLine (model A) e ((thetaSystem M F).div (-h)) :=
      Scheme.Hom.principal_rawUnitMap (Theta.bcMap (model A) e) (-h).toMul
    have h2 (x) : Theta.mapLine (model A) e ((thetaSystem M F).td x (thetaSystem M F).M) =
        (thetaSystem M (AlgebraicClosure L)).td (Theta.ptMap (model A) e x)
          (thetaSystem M (AlgebraicClosure L)).M :=
      (Theta.mapLine_transLine e x _).trans (congrArg _ (Theta.mapLine_pullLine e M))
    have h3 : Theta.mapLine (model A) e (thetaSystem M F).M =
      (thetaSystem M (AlgebraicClosure L)).M := Theta.mapLine_pullLine e M
    have h4 : Theta.ptMap (model A) e (points A F R₀) = points A _ R := by
      rw [← hR₀, points_map]
    rw [h1, map_neg (thetaSystem M F).div, hh, map_neg, map_sub, map_sub, map_nsmul, map_sub, h2,
      h2, h3, map_nsmul, h4]
    abel
  · rw [← Theta.mapUnit_comp]
    congr 2
    exact AlgHom.ext fun x ↦ x.2 ⟨σ, hσ⟩

variable [CharZero L] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- **The cup product of two Kummer cocycles is a coboundary of units.** -/
theorem exists_unit_cochain (X Y : kummerTowers A L p) (k : ℕ) :
    ∃ c : Field.absoluteGaloisGroup L → Additive (AlgebraicClosure L)ˣ, IsLocallyConstant c ∧
      ∀ σ τ, pointWeil M (AlgebraicClosure L) (p ^ k) (kummerLevel X σ k)
          (A.act (K := L) σ (kummerLevel Y τ k)) =
        c σ + Theta.mapConst (galHom K σ) (c τ) - c (σ * τ) := by
  let S := thetaSystem M (AlgebraicClosure L)
  let R := (X : ℕ → A.Point (AlgebraicClosure L)) k
  let R' := (Y : ℕ → A.Point (AlgebraicClosure L)) k
  obtain ⟨h, hh, hf⟩ := exists_fixed_div M (p ^ k) R'
  obtain ⟨h', hh', hf'⟩ := exists_fixed_div M (p ^ k) R
  obtain ⟨h'', hh'', hf''⟩ := exists_fixed_div M (p ^ k) (R' + R)
  have hmul (σ τ : Field.absoluteGaloisGroup L) :
      galHom K (σ * τ) = (galHom K σ).comp (galHom K τ) := rfl
  have hfix (Z : kummerTowers A L p) (σ : Field.absoluteGaloisGroup L) :
      Theta.ptMap (model A) (galHom K σ) (p ^ k • points A _ ((Z : ℕ → A.Point _) k)) =
        p ^ k • points A _ ((Z : ℕ → A.Point _) k) := by
    rw [← map_nsmul, pow_smul_kummerTower, ← points_map]
    exact congrArg _ (Z.2.2 σ)
  obtain ⟨c, hc, hc'⟩ := TranslationSystem.exists_kummer_coboundary (S := S) (n := p ^ k)
    (fun σ : Field.absoluteGaloisGroup L ↦ Theta.ptMap (model A) (galHom K σ))
    (fun σ ↦ Theta.mapUnit (model A) (galHom K σ)) (fun σ ↦ Theta.mapLine (model A) (galHom K σ))
    (fun σ ↦ Theta.mapConst (galHom K σ))
    (fun σ τ a ↦ by rw [hmul, Theta.ptMap_comp])
    (fun σ τ f ↦ by rw [hmul, Theta.mapUnit_comp])
    (fun σ c ↦ Theta.rawUnitMap_constU (galHom K σ) c.toMul)
    (fun σ f ↦ Scheme.Hom.principal_rawUnitMap (Theta.bcMap (model A) (galHom K σ)) f.toMul)
    (fun σ ↦ Theta.mapUnit_transUnit (galHom K σ))
    (fun σ ↦ Theta.mapLine_transLine (galHom K σ))
    (fun σ ↦ Theta.mapLine_pullLine (galHom K σ) M)
    (R := points A _ R') (R' := points A _ R) (hfix Y) (hfix X) hh hh'
    (by rw [← map_add]; exact hh'')
  refine ⟨c, (IsLocallyConstant.iff_eventually_eq _).2 fun σ ↦ ?_, fun σ τ ↦ ?_⟩
  · have h1 : Filter.Tendsto (fun ρ : Field.absoluteGaloisGroup L ↦ σ⁻¹ * ρ) (nhds σ) (nhds 1) := by
      have := (continuous_const_mul σ⁻¹).tendsto σ
      rwa [inv_mul_cancel] at this
    filter_upwards [h1.eventually ((A.continuous_action (K := L) R).eventually_eq 1),
      h1.eventually ((A.continuous_action (K := L) R').eventually_eq 1)] with ρ hρ hρ'
    rw [show A.act (K := L) 1 R = R from A.act_one (K := L) R] at hρ
    rw [show A.act (K := L) 1 R' = R' from A.act_one (K := L) R'] at hρ'
    have e := hc' σ (σ⁻¹ * ρ) ((points_map A _ R').symm.trans (congrArg _ hρ'))
      ((points_map A _ R).symm.trans (congrArg _ hρ)) (hf _ hρ') (hf' _ hρ)
      (hf'' _ (by rw [map_add, hρ, hρ']))
    rwa [mul_inv_cancel_left] at e
  · rw [← hc σ τ, pointWeil]
    congr 1

/-- In characteristic zero the units of `L̄` are those of the separable closure. -/
def closureToSep (L : Type) [Field L] [CharZero L] :
    (AlgebraicClosure L)ˣ →* (SeparableClosure L)ˣ where
  toFun x := Units.mk0 ⟨(x : AlgebraicClosure L), mem_separableClosure_iff.mpr
    (Algebra.IsSeparable.isSeparable L _)⟩ fun h ↦ x.ne_zero (congrArg Subtype.val h)
  map_one' := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

/-- `closureToSep`, with values in the coefficients of the Brauer group. -/
def toUnitsRep (L : Type) [Field L] [CharZero L] :
    Additive (AlgebraicClosure L)ˣ →+ ClassFieldTheory.unitsRep L :=
  (closureToSep L).toAdditive

theorem toUnitsRep_mapConst (σ : Field.absoluteGaloisGroup L) (x : Additive (AlgebraicClosure L)ˣ) :
    toUnitsRep L (Theta.mapConst (galHom K σ) x) =
      (ClassFieldTheory.unitsRep L).ρ σ (toUnitsRep L x) := by
  apply Additive.toMul.injective
  refine Units.ext (Subtype.ext ?_)
  exact (coe_absoluteGaloisGroupRestrictEquiv_apply (K := L) σ
    ((closureToSep L x.toMul : (SeparableClosure L)ˣ) : SeparableClosure L)).symm

variable [CharZero K] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- **The local Kummer images are isotropic for the Weil pairing of a line bundle.** -/
theorem cup_kummer_eq_zero (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (he : ∀ x y, e.bil x y = tatePairing M (AlgebraicClosure L) p x y) (P Q : A.Point L) :
    e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  let X : kummerTowers A L p := ⟨_, divTower_mem P⟩
  let Y : kummerTowers A L p := ⟨_, divTower_mem Q⟩
  refine cup_cocycleClass_eq_zero_of_levels e (kummerCocycle X) (kummerCocycle Y) fun k ↦ ?_
  obtain ⟨c, hc, h⟩ := exists_unit_cochain M X Y k
  refine ⟨fun σ ↦ toUnitsRep L (c σ), (hc.comp _).continuous, fun σ τ ↦ ?_⟩
  rw [he]
  have h' := congrArg (toUnitsRep L) (h σ τ)
  rw [map_sub, map_add, toUnitsRep_mapConst] at h'
  refine Eq.trans ?_ (h'.trans (by abel))
  apply Additive.toMul.injective
  exact Units.ext (Subtype.ext rfl)

end

end SectionConjecture.Standard
