import SectionConjecture.PartI.SplitNear.SmoothLifting
import SectionConjecture.PartI.JetSchemes
import SectionConjecture.PartI.BoundedDifferent

/-!
# Lifting a congruence on the Abel image

Draft §4, `splitlocal.tex` l.229–247. A reduction in the Abel image over the integers
of `ℂ_p` descends to the corresponding quotient over a finite extension `L`. Lift
on the smooth curve and return to the generic fibre by properness. The two
identities for `C_N` express the condition on its coordinates in the Jacobian.
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LocalCover CpExt
open scoped CategoryTheory.MonObj

section Cover

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)
  {R : Type} [CommRing R] [Algebra k R] (N : ℕ)

/-- A point `x ∈ X(R)` whose Abel value is `N • v` lifts to a point `(x, v)` of `C_N(R)` whose
second coordinate is `v`. -/
theorem exists_jacCoord_eq_of_abelValue_eq (x : SAV.spec k R ⟶ X.baseChange k)
    (v : (ofTC 𝒥.J).Point R) (h : abelValue 𝒥 z x = N • v) :
    ∃ P : SAV.spec k R ⟶ cover 𝒥 z N, jacCoord 𝒥 z P = v := by
  obtain ⟨w, rfl⟩ : ∃ w : SAV.spec k R ⟶ (ofTC 𝒥.J).sch, Additive.ofMul w = v :=
    ⟨Additive.toMul v, rfl⟩
  change Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) =
    Additive.ofMul (w ^ N) at h
  have h₁ : x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom = w ^ N :=
    Additive.ofMul.injective h
  have h₂ : x ≫ abelEmbedding 𝒥 z = (w ≫ (jacSelfIso 𝒥).inv) ≫ mulMap 𝒥 k N := by
    rw [comp_mulMap', ← cancel_mono (jacSelfIso 𝒥).hom, pow_comp_jacSelfIso]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h₁
  obtain ⟨P, hP⟩ : ∃ P : SAV.spec k R ⟶ cover 𝒥 z N,
      P ≫ toJac 𝒥 z N = w ≫ (jacSelfIso 𝒥).inv :=
    ⟨CategoryTheory.Limits.pullback.lift x (w ≫ (jacSelfIso 𝒥).inv) h₂,
      CategoryTheory.Limits.pullback.lift_snd x (w ≫ (jacSelfIso 𝒥).inv) h₂⟩
  refine ⟨P, ?_⟩
  change Additive.ofMul (P ≫ toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom) = Additive.ofMul w
  rw [← Category.assoc, hP, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Cover

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- If the reduction of an `L`-point lies on the Abel image after extension to `ℂ_p`,
then it agrees with the reduction of an Abel image over `L` (draft §4, l.229–234). -/
theorem exists_congruent_abel_image (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (L : IntermediateField k ℂ_[p]) (hL : FiniteDimensional k L) (n : ℕ)
    (v : (ofTC 𝒥.J).Point L) (w : (ofTC 𝒥.J).Point ℂ_[p])
    (hw : ∃ x : SAV.spec k ℂ_[p] ⟶ X.baseChange k,
      Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom) = w)
    (h : 𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}) w =
      𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}) ((ofTC 𝒥.J).map L.val v)) :
    ∃ x : SAV.spec k L ⟶ X.baseChange k,
      𝒢.jac.reductionMod (comap_padicComplexInt p)
          (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)})
          ((ofTC 𝒥.J).map L.val (Additive.ofMul (x ≫ abelEmbedding 𝒥 z ≫ (jacSelfIso 𝒥).hom))) =
        𝒢.jac.reductionMod (comap_padicComplexInt p)
          (Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}) ((ofTC 𝒥.J).map L.val v) := by
  let I := Ideal.span {(p : intSubring p L) ^ (n + 1)}
  let J := Ideal.span {(p : PadicComplexInt p) ^ (n + 1)}
  let j := intSubringReduction p L n
  have hc : IsClosed (L : Set ℂ_[p]) := by
    let V : Submodule ℚ_[p] ℂ_[p] := L.toSubalgebra.toSubmodule.restrictScalars ℚ_[p]
    let : FiniteDimensional ℚ_[p] L := Module.Finite.trans (R := ℚ_[p]) (A := k) (M := L)
    let : FiniteDimensional ℚ_[p] V := inferInstanceAs (FiniteDimensional ℚ_[p] L)
    exact V.closed_of_finiteDimensional
  have hj : RingHom.ker j = I := ker_intSubringReduction p L n
  let : IsAdicComplete I (intSubring p L) := isAdicComplete_intSubring p L hc n
  let : IsLocalRing (PadicComplexInt p ⧸ J) :=
    isLocalRing_padicComplexInt_mod p (natCast_mem_maximalIdeal p) n
  let : Nontrivial (intSubring p L ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (hj ▸ RingHom.ker_ne_top j)
  let : IsLocalRing (intSubring p L ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let : IsClosedImmersion 𝒢.abel.left := GoodModels.isClosedImmersion_abel 𝒥 z hg 𝒢
  have hV : (intSubring p L).comap (algebraMap k L) =
      placeSubring p (algebraMap k ℂ_[p]) := rfl
  let e := (𝒢.jac.genericPoint (Ω := L))
  let a (u : (ofTC 𝒥.J).Point L) :=
    Additive.toMul ((𝒢.jac.integralPointEquiv hV).symm (e u))
  have hr (u : (ofTC 𝒥.J).Point L) :
      (Additive.toMul (𝒢.jac.reductionMod (comap_padicComplexInt p) J
        ((ofTC 𝒥.J).map L.val u))).left = Spec.map (CommRingCat.ofHom j) ≫ (a u).left :=
    𝒢.jac.reductionMod_map_extension hV (comap_padicComplexInt p) L.val
      (intSubringToPadicComplexInt p L) (fun _ ↦ rfl) J u
  obtain ⟨t, ht⟩ :=
    (exists_abelEmbedding_eq_iff_exists_integral_abel 𝒢 (comap_padicComplexInt p) w).mp hw
  have ht' : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ t.left) ≫ 𝒢.abel.left =
      Spec.map (CommRingCat.ofHom j) ≫ (a v).left := by
    rw [Category.assoc, ← Over.comp_left, ht, ← hr, ← h]
    rfl
  obtain ⟨t', ht'⟩ := exists_congr_of_smooth_closedImmersion
    (integralMap hV) j I hj 𝒢.abel (a v) _ ht'
  let v' := (𝒢.jac.integralPointEquiv hV) (Additive.ofMul (t' ≫ 𝒢.abel))
  obtain ⟨u', hu'⟩ := 𝒢.jac.bijective_genericPoint.surjective v'
  have hu : t' ≫ 𝒢.abel = a u' := by
    unfold a e
    rw [hu']
    exact congrArg Additive.toMul ((𝒢.jac.integralPointEquiv hV).symm_apply_apply
      (Additive.ofMul (t' ≫ 𝒢.abel))).symm
  obtain ⟨x, hx⟩ :=
    (exists_abelEmbedding_eq_iff_exists_integral_abel 𝒢 hV u').mpr ⟨t', hu⟩
  refine ⟨x, ?_⟩
  rw [hx]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [hr, hr, ← hu, Over.comp_left]
  exact ht'

end SectionConjecture.SplitLocal
