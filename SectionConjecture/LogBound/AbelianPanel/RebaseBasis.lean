import SectionConjecture.LogBound.AbelianPanel.Rebase
import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Retaining a prescribed Lie basis under descent

An initial Cartesian model gives coordinates for the finitely many
vectors to be retained. Adjoin their coefficients before choosing
the larger field. The lifted family is already a basis, so no
coefficients of an inverse change of basis are needed.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence AGp

namespace SectionConjecture.LogBound.AbelianPanel

variable {k L K ι : Type} [Field k] [Field L] [Field K] [Fintype ι]
    {A : AGp (Sp k)} {G : AGp (Sp K)} {u : Sp k ⟶ Sp L} {v : Sp L ⟶ Sp K}

theorem viaBase_liftLie (a : Cart (u ≫ v) A G) (x : G.ratLie) :
    (viaBase a).liftLie ((G.cart v).liftLie x) = a.liftLie x := by
  let b := (G.baseChange v).cart u
  dsimp only [viaBase]
  rw [Cart.cast_liftLie, Cart.comp_liftLie, Cart.ofIso_liftLie,
    ← Cart.comp_liftLie, ← a.iso_d_liftLie (b.comp (G.cart v)) x, hom_inv_d]

private theorem basis_of_preimages {H : AGp (Sp L)} (a : Cart u A H)
    (D : Basis ι k A.ratLie) (x : ι → H.ratLie)
    (hx : ∀ i, a.liftLie (x i) = D i) :
    ∃ d : Basis ι L H.ratLie, a.liftBasis d = D := by
  have lin : LinearIndependent L x := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c h i
    let φ := (u.pt (Sp.pt (.id k))).toRingHom
    have hz := congrArg a.liftLie h
    simp only [map_sum, LinearMap.map_smulₛₗ, hx, map_zero] at hz
    apply φ.injective
    rw [map_zero]
    exact Fintype.linearIndependent_iff.mp D.linearIndependent (fun j => φ (c j)) hz i
  have card : Fintype.card ι = finrank L H.ratLie := by
    rw [← finrank_eq_card_basis D, finrank_eq_card_basis (a.liftBasis (finBasis L H.ratLie)),
      Fintype.card_fin]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' x lin card, ?_⟩
  ext1 i
  rw [Cart.liftBasis_apply, coe_basisOfLinearIndependentOfCardEqFinrank', hx]

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ]

private theorem retain_scalars {I : Type} [Finite I] (c : I → k)
    (F : IntermediateField ℚ ℂ) [NumberField F] :
    ∃ F₁ : IntermediateField ℚ ℂ, NumberField F₁ ∧ F ≤ F₁ ∧
      ∀ (L : IntermediateField ℚ ℂ), F₁ ≤ L →
      ∀ (j : L →+* k), (algebraMap k ℂ).comp j = algebraMap L ℂ →
        ∀ i, ∃ x, j x = c i := by
  let S := Set.range fun i => algebraMap k ℂ (c i)
  let M := IntermediateField.adjoin ℚ S
  haveI : Finite S := Set.finite_range _
  haveI : FiniteDimensional ℚ M := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (c i)).algHom (IsScalarTower.toAlgHom ℚ k ℂ)).isIntegral
  refine ⟨F ⊔ M, NumberField.of_module_finite ℚ _, le_sup_left, ?_⟩
  intro L h j hj i
  have hi : algebraMap k ℂ (c i) ∈ M := IntermediateField.subset_adjoin ℚ S ⟨i, rfl⟩
  let x : L := ⟨_, (show M ≤ L from le_sup_right.trans h) hi⟩
  exact ⟨x, (algebraMap k ℂ).injective (RingHom.congr_fun hj x)⟩

set_option maxHeartbeats 400000 in
/-- The new lower bound applies to every later model, using the
same Cartesian arrow as the descended section in `rebase_retained`. -/
theorem rebase_basis_retained {F : IntermediateField ℚ ℂ} [NumberField F]
    {w : Sp k ⟶ Sp F} {Y : AGp (Sp F)} (a : Cart w A Y) (D : Basis ι k A.ratLie) :
    ∃ F₁ : IntermediateField ℚ ℂ, NumberField F₁ ∧ F ≤ F₁ ∧
      ∀ (L : IntermediateField ℚ ℂ), F₁ ≤ L →
      ∀ (j : L →+* k), (algebraMap k ℂ).comp j = algebraMap L ℂ →
      ∀ {v : Sp L ⟶ Sp F} (e : w = Sp.map j ≫ v),
      ∃ d : Basis ι L (Y.baseChange v).ratLie, (viaBase (a.cast e)).liftBasis d = D := by
  let B := finBasis F Y.ratLie
  let c := fun p : ι × Fin (finrank F Y.ratLie) => (a.liftBasis B).repr (D p.1) p.2
  obtain ⟨F₁, hF₁, hF, hit⟩ := retain_scalars c F
  refine ⟨F₁, hF₁, hF, ?_⟩
  intro L h j hj v e
  choose r hr using hit L h j hj
  have he : ((Sp.map j).pt (Sp.pt (.id k))).toRingHom = j := by
    simp only [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  refine basis_of_preimages (viaBase (a.cast e)) D
    (fun i => ∑ t, r (i, t) • (Y.cart v).liftLie (B t)) ?_
  intro i
  rw [map_sum]
  refine Eq.trans ?_ ((a.liftBasis B).sum_repr (D i))
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.map_smulₛₗ, viaBase_liftLie, Cart.cast_liftLie,
    RingHom.congr_fun he (r (i, t)), hr, Cart.liftBasis_apply] <;> rfl

end SectionConjecture.LogBound.AbelianPanel
