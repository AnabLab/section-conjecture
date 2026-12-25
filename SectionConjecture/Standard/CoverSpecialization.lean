import SectionConjecture.PartI.InertiaModel
import SectionConjecture.Standard.StrictInertia
import SectionConjecture.Standard.EtaleInertia

/-!
# Inputs for extending geometric covers to good models

Three standard results used to extend a pointed Galois `p`-cover of the geometric generic
fibre of a curve to its good model over the inertia ring (draft §5, `splitglobal.tex`
l.103–108):
* the Galois covers of `X_{K̄}` attached to open normal subgroups of the geometric
  fundamental group (A. Grothendieck, *SGA 1*, Exp. V, Prop. 8.2);
* the valuation ring of the inertia field is a strictly henselian local ring;
* specialization of finite étale torsors of order invertible on the base (*SGA 1*, Exp. X,
  Cor. 3.9).
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section GeometricCover

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The geometric generic point `Spec Ω → X_{K̄}` of the curve `X` induced by the generic
point `ηX` and the inclusion `K̄ ⊆ Ω`. -/
def geometricGenericPoint (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) :
    Spec (.of (Ω F)) ⟶ (X.baseChange (Kbar K F)).left :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap F (Ω F))) ≫ ηX.left)
    (Spec.map (CommRingCat.ofHom (algebraMap (Kbar K F) (Ω F)))) (by
      rw [Category.assoc, Over.w ηX]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq])

/-- **Standard result.** Galois covers of the geometric generic fibre attached to open normal
subgroups of the geometric fundamental group (needs further decomposition).

Let `X/K` be a smooth projective curve with function field `F` and generic point `ηX`, and let
`U` be an open normal subgroup of `Δ_X = (pi1Res K F).ker`. Then there is a connected Galois
finite étale cover `P → X_{K̄}` with group `Δ_X / U`, written as a torsor: the action map
`∐_{g} P → P ×_{X_{K̄}} P`, `x ↦ (g • x, x)` on the `g`-th summand, is an isomorphism. Moreover
`P` has a point over the geometric generic point whose stabilizer in the geometric part of
`Gal(Ω / F)` is the preimage of `U`.

Sources: A. Grothendieck, *SGA 1*, Exp. V, Prop. 8.2, and the Stacks Project,
Proposition 58.11.3 (Tag 0BQM): for the normal integral scheme `X_{K̄}` with function field
`F K̄`, `π₁(X_{K̄})` is the Galois group of the maximal extension of `F K̄` in `Ω` unramified over
`X_{K̄}`, which is `Δ_X` (all places of `F K̄ / K̄` are centred on the proper curve `X_{K̄}`). The
cover is the normalization of `X_{K̄}` in the fixed field `M` of the preimage of `U`, its group
is `Gal(M / F K̄) ≅ Δ_X / U`, and the point is induced by `M ⊆ Ω`. For Galois objects as
torsors see *SGA 1*, Exp. V, §2–§4, and the Stacks Project, Section 58.3 (Tag 0BMQ).

Searched this project, Mathlib, TauCeti, openai/math and `pi1`: `pi1` has the Galois category
of finite étale covers, but nothing relates it to the Galois-theoretic group `Pi1 K F`. -/
theorem exists_galoisCover_of_openNormalSubgroup [CharZero K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) (hflat : Flat ηX.left)
    (hmono : Mono ηX.left) (U : OpenNormalSubgroup (pi1Res K F).ker) :
    ∃ (P : Scheme.{0}) (r : P ⟶ (X.baseChange (Kbar K F)).left) (_ : IsFinite r) (_ : Etale r)
      (a : (pi1Res K F).ker ⧸ U.toSubgroup → (P ⟶ P)) (ha : ∀ g, a g ≫ r = r),
      a 1 = 𝟙 P ∧ (∀ g h, a (g * h) = a h ≫ a g) ∧
      IsIso (Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp]) :
        (∐ fun _ : (pi1Res K F).ker ⧸ U.toSubgroup ↦ P) ⟶ pullback r r) ∧
      ∃ z : Spec (.of (Ω F)) ⟶ P, z ≫ r = geometricGenericPoint X ηX ∧
        ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ (pi1Res K F).ker),
          galSpec σ ≫ z = z ↔ (⟨(σ : Pi1 K F), hσ⟩ : (pi1Res K F).ker) ∈ U.toSubgroup := by
  sorry

end GeometricCover

section InertiaField

variable (K : Type) {C : Type} [Field K] [Field C] [Algebra K C] (W : ValuationSubring C)

local notation "I" => Subgroup.map
  (Subgroup.subtype (_root_.ValuationSubring.decompositionSubgroup K W))
  (_root_.ValuationSubring.inertiaSubgroup K W)

/-- **Standard result.** The valuation ring of the inertia field is strictly henselian.

Let `C` be an algebraic closure of a field `K` of characteristic zero, `W` a valuation ring of
`C`, and `T = C^{I_W}` the inertia field of `W` over `K`. Then `W ∩ T` is a henselian local
ring with separably closed residue field: it is the strict henselization of `W ∩ K`. (When `W`
is trivial, `T = C` and `W ∩ T = C`.)

Sources: A. J. Engler and A. Prestel, *Valued Fields*, Springer 2005, Ch. 5, ramification
theory: the decomposition field of `W` is the henselization of `W ∩ K`, and the residue field
of the inertia field is the separable closure of the residue field of `W ∩ K`. For a discrete
valuation ring `W ∩ K` this is its strict henselization (J.-P. Serre, *Local Fields*, Ch. III,
§5).

Searched this project, Mathlib, TauCeti and openai/math: Mathlib has decomposition and inertia
subgroups of valuation subrings and henselian local rings, but not this. -/
theorem exists_henselianLocalRing_inertiaField [CharZero K] [IsAlgClosure K C] :
    ∃ _ : HenselianLocalRing ((IntermediateField.fixedField I).toSubalgebra.toSubring.comap
        W.subtype),
      IsSepClosed (IsLocalRing.ResidueField
        ((IntermediateField.fixedField I).toSubalgebra.toSubring.comap W.subtype)) := by
  let R := (IntermediateField.fixedField I).toSubalgebra.toSubring.comap W.subtype
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed K
  have hunit := Inertia.unit_of_intersection W (IntermediateField.fixedField I)
  have : IsLocalRing R := R.isLocalRing_of_unit hunit
  have : IsLocalHom R.subtype := ⟨fun x ↦ hunit x x.property⟩
  have : IsAlgClosed (IsLocalRing.ResidueField W) := (OAI.NumberTheory.Transcendence.Deep.aic_val W).residueField
  obtain ⟨hh, hs⟩ := Inertia.strict_of_lifts R (Inertia.lifts_inertia K W)
  exact ⟨hh, hs⟩

end InertiaField

section Specialization

/-- **Standard result.** Specialization of finite étale torsors of order invertible on the base
(needs further decomposition).

Let `A` be a henselian local ring with separably closed residue field, `L` an algebraically
closed field with a ring map `A → L`, and `𝒴 → Spec A` smooth and proper with geometrically
connected fibres. Let `T = 𝒴 ×_A L` be the geometric fibre, and `P → T` a finite étale torsor
under a finite group `G` whose order is invertible in `A`: the action map
`∐_{g} P → P ×_T P`, `x ↦ (g • x, x)` on the `g`-th summand, is an isomorphism. Then `P` is
the base change of a finite étale cover `Y → 𝒴`.

Sources: A. Grothendieck, *SGA 1*, Exp. X, Thm. 3.8 and Cor. 3.9, and the Stacks Project,
Theorem 58.30.3 in Section 58.30 (Tag 0BUQ): for the specialization from the image of
`Spec L` to the closed point, `π₁(T) → π₁(𝒴_{s̄})` is surjective and an isomorphism on maximal
prime-to-residue-characteristic quotients. The monodromy of `P` embeds into `G`, so it factors
through `π₁(𝒴_{s̄})`. Finite étale covers of `𝒴` and of its closed fibre agree since `A` is
henselian (*SGA 1*, Exp. X, Thm. 2.1; Stacks Project, Lemma 58.9.1, Tag 0A48), and enlarging
an algebraically closed field does not change finite étale covers of a proper scheme (Stacks
Project, Lemma 58.9.3, Tag 0A49).

Searched this project, Mathlib, TauCeti, openai/math and `pi1`: `pi1` has the Galois category
of finite étale covers, but not the specialization map. -/
theorem exists_finiteEtale_isPullback_of_torsor {A L : Type} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] [Field L] [IsAlgClosed L] (φ : A →+* L)
    {𝒴 T P : Scheme.{0}} (f : 𝒴 ⟶ Spec (.of A)) [IsProper f] [Smooth f]
    [GeometricallyConnected f] (i : T ⟶ 𝒴) (π : T ⟶ Spec (.of L))
    (hT : IsPullback i π f (Spec.map (CommRingCat.ofHom φ)))
    (G : Type) [Group G] [Finite G] (hG : IsUnit (Nat.card G : A))
    (r : P ⟶ T) [IsFinite r] [Etale r] (a : G → (P ⟶ P)) (ha : ∀ g, a g ≫ r = r)
    (ha₁ : a 1 = 𝟙 P) (ha₂ : ∀ g h, a (g * h) = a h ≫ a g)
    (hiso : IsIso (Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp]) :
      (∐ fun _ : G ↦ P) ⟶ pullback r r)) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ 𝒴) (_ : IsFinite q) (_ : Etale q) (j : P ⟶ Y),
      IsPullback j r q i := by
  sorry

end Specialization

end SectionConjecture.Standard
