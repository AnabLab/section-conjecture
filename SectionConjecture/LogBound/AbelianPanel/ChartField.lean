import SectionConjecture.LogBound.AbelianPanel.OpenSection
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CommonSpread
import OAI.NumberTheory.Transcendence.Shared.QbarEmbedding

/-!
# Retaining a prescribed number field in the chart

For #2719 and #2721. Use the actual embedding of the ground field and
descend constants through the same model as the torus coordinates.
-/

set_option autoImplicit false
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open CategoryTheory AlgebraicGeometry AGp SAV MvPolynomial

namespace SectionConjecture.LogBound.AbelianPanel

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]
    (σ : k →+* ℂ)

private theorem constants_into (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ j : K →ₐ[ℚ] k, σ.comp j.toRingHom = algebraMap K ℂ := by
  let g := (qbarEmbeddingEquiv k σ).toRatAlgHom
  have hg := Algebra.IsAlgebraic.algHom_bijective₂ g (IsAlgClosed.lift : qbar →ₐ[ℚ] k)
  let e := AlgEquiv.ofBijective g hg.1
  let j := e.symm.toAlgHom.comp (inclQbar K)
  exact ⟨j, RingHom.ext fun y =>
    congrArg (fun a : qbar => (a : ℂ)) (e.apply_symm_apply (inclQbar K y))⟩

/-- A lower bound on the constants to give to the rational chart. -/
theorem retain_constants (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ F : IntermediateField ℚ k, FiniteDimensional ℚ F ∧ K ≤ F.map σ.toRatAlgHom := by
  obtain ⟨j, hj⟩ := constants_into σ K
  refine ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional, ?_⟩
  intro x hx
  let y : K := ⟨x, hx⟩
  refine ⟨j y, AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩, ?_⟩
  exact RingHom.congr_fun hj y

open Vertical TorusCharts

variable [Algebra k ℂ] {G : AbVar k} {n : ℕ} {V : Universal G n}
    (U : ScalarOpen V.family)
    {E : Type} [Field E] [Algebra k E] [Algebra (MvPolynomial (Fin n) U.C.R) E]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E]
    [Algebra E ℂ] [IsScalarTower k E ℂ]

local notation "R₀" => MvPolynomial (Fin n) U.C.R
local notation "B₀" => Localization.Away U.h

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
/-- The constants agree already in the coordinate ring since both
embeddings are read at the same generic mark. -/
private theorem chart_square {H : Hall} (j : H.E →+* k)
    (hj : (algebraMap k ℂ).comp j = algebraMap H.E ℂ)
    (f : H.A →+* B₀) {ι : B₀ →+* ℂ} (hi : Function.Injective ι)
    (hc : ι.comp (algebraMap k B₀) = algebraMap k ℂ)
    (s : H.Mark) (hs : H.eval s = ι.comp f) :
    f.comp (algebraMap H.E H.A) = (algebraMap k B₀).comp j := by
  ext x
  apply hi
  exact ((RingHom.congr_fun hs _).symm.trans ((H.loc s).commutes x)).trans
    (((RingHom.congr_fun hc (j x)).trans (RingHom.congr_fun hj x)).symm)

/-- The abelian data for the same mark and chart map as the torus data.
The field and finite list here can be passed directly to the chart builder.

One model `Y₂` over a number field `K₂` is fixed first, before the field and the list
(trperiod 1145–1155, trmark 95–107): the model on every chart is its base change, so its cart
from the model of `G` factors through a cart to `Y₂`, and likewise for the vector extension. -/
theorem model_on_desk (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap R₀ E))
    (hi : Function.Injective (U.toField hh hinj)) :
    ∃ (K₂ : IntermediateField ℚ ℂ) (_ : NumberField K₂) (u₂ : Sp k ⟶ Sp K₂)
      (Y₂ : AGp (Sp K₂)) (E₂ : Y₂.VecExt) (a₂ : Cart u₂ (model G) Y₂)
      (b₂ : Cart u₂ V.E.total E₂.total),
      u₂.pt (Vertical.base k ℂ) = Vertical.base K₂ ℂ ∧ Y₂.AbVar ∧
    ∃ F₀ : IntermediateField ℚ k, FiniteDimensional ℚ F₀ ∧ ∃ l : Finset B₀,
      ∀ {H : Hall}, F₀.map (algebraMap k ℂ).toRatAlgHom ≤ H.E →
      ∀ (f : H.A →+* B₀), Function.Injective f → (∀ x ∈ l, x ∈ Set.range f) →
      ∀ {F : IntermediateField ℚ ℂ} (D : Desk F) (τ : F →+* E) (p : Pass D H),
      (∀ a, τ (D.val (p.ψ a)) = U.toField hh hinj (f a)) →
      (∀ t, algebraMap E ℂ (τ t) = t.val) →
      ∃ (u : Sp k ⟶ Sp H.E) (Y : AGp (Sp H.E)) (B : Y.VecExt)
        (a : Cart u (model G) Y) (b : Cart u V.E.total B.total)
        (e : u.pt (Vertical.base k ℂ) = base H)
        (Z : B.total.pt (Sp.pt (algebraMap H.E H.A))),
        Y.AbVar ∧ B.Universal ∧ b.Comm a V.E.p B.p ∧
        atMark B.total Z (p.lift D.zero) = b.pt e (V.E.total.map (algebraMap E ℂ)
          (by simp [Vertical.base, IsScalarTower.algebraMap_eq k E ℂ]) (U.generic E)) ∧
        ∃ (h : K₂ ≤ H.E) (c : Cart (Sp.map (IntermediateField.inclusion h).toRingHom) Y Y₂)
          (cE : Cart (Sp.map (IntermediateField.inclusion h).toRingHom) B.total E₂.total),
          a.alg.hom ≫ c.alg.hom = a₂.alg.hom ∧ b.alg.hom ≫ cE.alg.hom = b₂.alg.hom := by
  obtain ⟨K, hK, u₂, Y₂, E₂, a₂, b₂, hu₂, hY₂, l, hl⟩ := U.open_model
  obtain ⟨F₀, hF, hf⟩ := retain_constants (algebraMap k ℂ) K
  refine ⟨K, hK, u₂, Y₂, E₂, a₂, b₂, hu₂, hY₂, F₀, hF, l, ?_⟩
  intro H hH f inj hit F D τ p val agree
  let s := p.lift D.zero
  have hs : H.eval s = ((algebraMap E ℂ).comp (U.toField hh hinj)).comp f := by
    unfold s
    rw [p.eval_lift, ← D.embed_comp]
    ext a
    simp only [RingHom.comp_apply]
    rw [← val, agree]
    rfl
  have : NumberField H.E := {}
  obtain ⟨j, hj⟩ := constants_into (algebraMap k ℂ) H.E
  have hc : ((algebraMap E ℂ).comp (U.toField hh hinj)).comp (algebraMap k B₀) =
      algebraMap k ℂ := by
    ext x
    simp only [RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k R₀ B₀, U.toField_algebraMap,
      ← IsScalarTower.algebraMap_apply k R₀ E, ← IsScalarTower.algebraMap_apply k E ℂ]
  have sq := chart_square U j.toRingHom hj f ((algebraMap E ℂ).injective.comp hi) hc s hs
  obtain ⟨Y, B, a, b, Z, hY, hB, comm, hz, c, cE, hc, hcE⟩ :=
    hl H.E (hf.trans hH) j.toRingHom hj f inj hit sq
  have e : (Sp.map j.toRingHom).pt (Vertical.base k ℂ) = base H := by
    rw [Sp.map_pt, Vertical.base, Sp.toRingHom_pt, hj]
  exact ⟨_, Y, B, a, b, e, Z, hY, hB, comm,
    openSection_atMark U b e f _ Z hz hh hinj s hs, hf.trans hH, c, cE, hc, hcE⟩

set_option maxHeartbeats 400000 in
/-- Choose the field and the chart functions so the prescribed Lie basis
descends through the very same Cartesian map as the section. -/
theorem model_on_desk_basis {ι : Type} [Fintype ι] (D₀ : Module.Basis ι k V.E.total.ratLie)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E))
    (hi : Function.Injective (U.toField hh hinj)) :
    ∃ F₀ : IntermediateField ℚ k, FiniteDimensional ℚ F₀ ∧ ∃ l : Finset (Localization.Away U.h),
      ∀ {H : Hall}, F₀.map (algebraMap k ℂ).toRatAlgHom ≤ H.E →
      ∀ (f : H.A →+* (Localization.Away U.h)), Function.Injective f → (∀ x ∈ l, x ∈ Set.range f) →
      ∀ {F : IntermediateField ℚ ℂ} (D : Desk F) (τ : F →+* E) (p : Pass D H),
      (∀ a, τ (D.val (p.ψ a)) = U.toField hh hinj (f a)) →
      (∀ t, algebraMap E ℂ (τ t) = t.val) →
      ∃ (u : Sp k ⟶ Sp H.E) (Y : AGp (Sp H.E)) (B : Y.VecExt)
        (a : Cart u (model G) Y) (b : Cart u V.E.total B.total)
        (e : u.pt (Vertical.base k ℂ) = base H)
        (Z : B.total.pt (Sp.pt (algebraMap H.E H.A))) (d : Module.Basis ι H.E B.total.ratLie),
        Y.AbVar ∧ B.Universal ∧ b.Comm a V.E.p B.p ∧ b.liftBasis d = D₀ ∧
        atMark B.total Z (p.lift D.zero) = b.pt e (V.E.total.map (algebraMap E ℂ)
          (by simp [Vertical.base, IsScalarTower.algebraMap_eq k E ℂ]) (U.generic E)) ∧
        ∃ h : (Sp.pt (algebraMap H.E H.A)).map f = u.pt (Vertical.base k (Localization.Away U.h)),
          B.total.map f h Z = b.pt rfl U.openSection := by
  obtain ⟨K, hK, l, hl⟩ := U.open_model_basis D₀
  obtain ⟨F₀, hF, hf⟩ := retain_constants (algebraMap k ℂ) K
  refine ⟨F₀, hF, l, ?_⟩
  intro H hH f inj hit F D τ p val agree
  let s := p.lift D.zero
  have hs : H.eval s = ((algebraMap E ℂ).comp (U.toField hh hinj)).comp f := by
    unfold s
    rw [p.eval_lift, ← D.embed_comp]
    ext a
    simp only [RingHom.comp_apply]
    rw [← val, agree]
    rfl
  have : NumberField H.E := {}
  obtain ⟨j, hj⟩ := constants_into (algebraMap k ℂ) H.E
  have hc : ((algebraMap E ℂ).comp (U.toField hh hinj)).comp (algebraMap k (Localization.Away U.h)) =
      algebraMap k ℂ := by
    ext x
    simp only [RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) U.C.R) (Localization.Away U.h), U.toField_algebraMap,
      ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin n) U.C.R) E, ← IsScalarTower.algebraMap_apply k E ℂ]
  have sq := chart_square U j.toRingHom hj f ((algebraMap E ℂ).injective.comp hi) hc s hs
  obtain ⟨Y, B, a, b, Z, d, hY, hB, comm, hd, hz⟩ :=
    hl H.E (hf.trans hH) j.toRingHom hj f inj hit sq
  have e : (Sp.map j.toRingHom).pt (Vertical.base k ℂ) = base H := by
    rw [Sp.map_pt, Vertical.base, Sp.toRingHom_pt, hj]
  exact ⟨_, Y, B, a, b, e, Z, d, hY, hB, comm, hd,
    openSection_atMark U b e f _ Z hz hh hinj s hs, _, hz⟩

end SectionConjecture.LogBound.AbelianPanel
