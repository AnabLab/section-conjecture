import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.RegularLocalRing.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Regular
import TauCeti.RingTheory.RegularLocalRing.Basic
import SectionConjecture.Standard.AbelianSchemeSections.Chart
import SectionConjecture.Standard.AbelianSchemeSections.ClosedCenter
import SectionConjecture.Standard.AbelianSchemeSections.Graph

/-!
# Sections of abelian schemes over regular local rings
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture

universe u

namespace SectionExtension

/-- A point of a proper commutative group scheme over the fraction field of a regular
local surface extends to a section. For the application to abelian schemes see
`splitlocal.tex`, lines 272–277. We follow the blowups locally along each valuation
over the closed point. Its residue field is algebraic or ruled, so constancy of rational
curves makes the image of the center closed. The scheme-theoretic image of the generic
point is then finite over the base, and integral closedness gives the section. -/
theorem exists_section_of_dimension_two
    {R F : Type u} [CommRing R] [IsRegularLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] (hd : ringKrullDim R = 2)
    (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G]
    [IsProper G.hom]
    (x : Spec (.of F) ⟶ G.left) (hx : x ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R F))) :
    ∃ z : Spec (.of R) ⟶ G.left, z ≫ G.hom = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ z = x := by
  apply exists_extension_of_closed_centers G.hom x hx
  intro V i hi he w hw _
  exact closed_center_of_ruled G V i w hw (residue_extension hd V i he)

/-- A point over the fraction field of a regular local ring of dimension at most two
extends along a proper commutative group scheme.
The surface case is the extension used in the draft, `splitlocal.tex`, lines 272–277. -/
theorem exists_extension_of_dim_le_two {S : Scheme.{u}} (G : Over S)
    [GrpObj G] [IsCommMonObj G] [IsProper G.hom]
    {R F : Type u} [CommRing R] [IsRegularLocalRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (hd : ringKrullDim R ≤ 2) (i : Spec (.of R) ⟶ S) (x : Spec (.of F) ⟶ G.left)
    (hx : x ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ i) :
    ∃ z : Spec (.of R) ⟶ G.left, z ≫ G.hom = i ∧
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ z = x := by
  by_cases htwo : ringKrullDim R = 2
  · let B := (Over.pullback i).obj G
    let : GrpObj B := Functor.grpObjObj
    have : IsCommMonObj B := Functor.isCommMonObj_obj
    have : IsProper B.hom := inferInstanceAs (IsProper (pullback.snd G.hom i))
    let j := Spec.map (CommRingCat.ofHom (algebraMap R F))
    let y : Spec (.of F) ⟶ B.left := pullback.lift x j hx
    have hy : y ≫ B.hom = j := pullback.lift_snd _ _ _
    obtain ⟨z, hz, hzx⟩ := exists_section_of_dimension_two htwo B y hy
    refine ⟨z ≫ pullback.fst G.hom i, ?_, ?_⟩
    · rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (z ≫ B.hom) ≫ i = i
      rw [hz, Category.id_comp]
    · change j ≫ z ≫ pullback.fst G.hom i = x
      rw [← Category.assoc, hzx]
      exact pullback.lift_fst x j hx
  · have hle : ringKrullDim R ≤ 1 :=
      (ENat.WithBot.lt_add_one_iff (m := 1)).mp (lt_of_le_of_ne hd htwo)
    have : ValuationRing R := by
      rcases eq_or_lt_of_le hle with hone | hzero
      · have : IsDiscreteValuationRing R :=
          TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr hone
        infer_instance
      · have : Ring.KrullDimLE 0 R :=
          Ring.krullDimLE_iff.mpr ((ENat.WithBot.lt_add_one_iff (m := 0)).mp hzero)
        let : Field R := (Ring.KrullDimLE.isField_of_isDomain (R := R)).toField
        infer_instance
    have hproper : ValuativeCriterion G.hom := by
      have h : IsProper G.hom := inferInstance
      rw [IsProper.eq_valuativeCriterion] at h
      exact h.1.1.1
    let sq : ValuativeCommSq G.hom :=
      { R := R, K := F, i₁ := x, i₂ := i, commSq := ⟨hx⟩ }
    obtain ⟨z, hzx, hz⟩ := (hproper.existence sq).exists_lift
    exact ⟨z, hz, hzx⟩

local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)

variable {R : Type u} [CommRing R] {F : Type u} [Field F]

private theorem sp_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    sp[g] ≫ sp[f] = sp[g.comp f] :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

private theorem dominant_of_injective (f : R →+* F) (hf : Function.Injective f) :
    IsDominant sp[f] := by
  refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr ?_⟩
  rw [(RingHom.injective_iff_ker_eq_bot _).mp hf]
  exact bot_le

private theorem lift_to_field (P : Ideal R) [P.IsPrime]
    (g : R →+* F) (hg : RingHom.ker g ≤ P) :
    ∃ j : Localization.AtPrime P →+* F,
      j.comp (algebraMap R (Localization.AtPrime P)) = g := by
  have h (x : P.primeCompl) : IsUnit (g x) :=
    isUnit_iff_ne_zero.mpr fun e ↦ x.property (hg e)
  exact ⟨IsLocalization.lift h, RingHom.ext (IsLocalization.lift_eq h)⟩

private theorem map_between_localizations {P Q : Ideal R} [P.IsPrime] [Q.IsPrime] (hpq : P ≤ Q) :
    ∃ l : Localization.AtPrime Q →+* Localization.AtPrime P,
      l.comp (algebraMap R (Localization.AtPrime Q)) = algebraMap R (Localization.AtPrime P) := by
  have h : Q.primeCompl ≤ P.primeCompl.comap (RingHom.id R) :=
    fun _ hx he ↦ hx (hpq he)
  exact ⟨IsLocalization.map _ (RingHom.id R) h,
    RingHom.ext fun x ↦ IsLocalization.map_eq h x⟩

variable [IsDomain R] [Algebra R F] [IsFractionRing R F]

private theorem fraction_at_prime (P : Ideal R) [P.IsPrime]
    (j : Localization.AtPrime P →+* F)
    (hj : j.comp (algebraMap R (Localization.AtPrime P)) = algebraMap R F) :
    let := j.toAlgebra
    IsFractionRing (Localization.AtPrime P) F := by
  let := j.toAlgebra
  have : IsScalarTower R (Localization.AtPrime P) F :=
    IsScalarTower.of_algebraMap_eq' hj.symm
  exact IsFractionRing.isFractionRing_of_isLocalization P.primeCompl _ _
    P.primeCompl_le_nonZeroDivisors

variable {X : Scheme.{u}} [X.IsSeparated]

private theorem agree_at_prime {I Q : Ideal R} [I.IsPrime] [Q.IsPrime] (hi : I ≤ Q)
    (a : Localization.AtPrime I →+* F) (b : Localization.AtPrime Q →+* F)
    (ha : a.comp (algebraMap R (Localization.AtPrime I)) = algebraMap R F)
    (hb : b.comp (algebraMap R (Localization.AtPrime Q)) = algebraMap R F)
    (z : Spec (.of (Localization.AtPrime I)) ⟶ X)
    (w : Spec (.of (Localization.AtPrime Q)) ⟶ X)
    (h : sp[a] ≫ z = sp[b] ≫ w) :
    ∃ l : Localization.AtPrime Q →+* Localization.AtPrime I,
      l.comp (algebraMap R (Localization.AtPrime Q)) = algebraMap R (Localization.AtPrime I) ∧
        sp[l] ≫ w = z := by
  obtain ⟨l, hl⟩ := map_between_localizations hi
  refine ⟨l, hl, ?_⟩
  let := a.toAlgebra
  have : IsFractionRing (Localization.AtPrime I) F := fraction_at_prime I a ha
  have : IsDominant sp[a] :=
    dominant_of_injective a (IsFractionRing.injective (Localization.AtPrime I) F)
  have he : a.comp l = b := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    rw [RingHom.comp_assoc, hl, ha, hb]
  apply ext_of_isDominant sp[a]
  rw [← Category.assoc, sp_comp, he, h]

omit [IsDomain R] in
/-- Compare an extension over a localization with the one on the parameter divisor.
They agree on the generic point of the divisor, hence over its local ring. -/
private theorem mem_chart_of_parameter
    (I Q : Ideal R) [I.IsPrime] [Q.IsPrime] [IsLocalRing (R ⧸ I)] (hi : I ≤ Q)
    (K : Type u) [Field K] [Algebra (R ⧸ I) K] [IsFractionRing (R ⧸ I) K]
    (k : Localization.AtPrime Q →+* K)
    (hk : k.comp (algebraMap R (Localization.AtPrime Q)) =
      (algebraMap (R ⧸ I) K).comp (Ideal.Quotient.mk I))
    (w : Spec (.of (Localization.AtPrime Q)) ⟶ X)
    (v : Spec (.of (R ⧸ I)) ⟶ X)
    (h : sp[k] ≫ w = sp[algebraMap (R ⧸ I) K] ≫ v)
    (H : X.Opens) (hv : v (IsLocalRing.closedPoint (R ⧸ I)) ∈ H) :
    ∀ t, w t ∈ H := by
  let q := Ideal.Quotient.mk I
  let J := Q.map q
  have hq : RingHom.ker q ≤ Q := by rw [Ideal.mk_ker]; exact hi
  have : J.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hq
  have hJ : Q = J.comap q := by
    unfold J
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective]
    exact (sup_eq_left.mpr hq).symm
  let D := Localization.AtPrime J
  let f := Localization.localRingHom Q J q hJ
  have hf : f.comp (algebraMap R (Localization.AtPrime Q)) = (algebraMap (R ⧸ I) D).comp q :=
    RingHom.ext (Localization.localRingHom_to_map Q J q hJ)
  obtain ⟨j, hj⟩ := lift_to_field J (algebraMap (R ⧸ I) K) (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
    exact bot_le)
  have he : j.comp f = k := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc, hj, hk]
  let := j.toAlgebra
  have : IsFractionRing D K := fraction_at_prime J j hj
  have : IsDominant sp[j] := dominant_of_injective j (IsFractionRing.injective D K)
  have heq : sp[f] ≫ w = sp[algebraMap (R ⧸ I) D] ≫ v := by
    apply ext_of_isDominant sp[j]
    rw [← Category.assoc, ← Category.assoc, sp_comp, sp_comp, he, hj, h]
  have hall (u) : v u ∈ H :=
    (IsLocalRing.specializes_closedPoint u).mem_open (v ⁻¹ᵁ H).isOpen hv
  have hw : w (IsLocalRing.closedPoint (Localization.AtPrime Q)) ∈ H := by
    rw [← IsLocalRing.comap_closedPoint f]
    change (sp[f] ≫ w) (IsLocalRing.closedPoint D) ∈ H
    rw [heq]
    exact hall _
  exact fun t ↦ (IsLocalRing.specializes_closedPoint t).mem_open (w ⁻¹ᵁ H).isOpen hw

variable {S : Scheme.{u}} (G : Over S) [GrpObj G] [IsCommMonObj G] [IsProper G.hom]

/-- At every prime of height at most two we can extend the generic point, using
the surface case over the localization. -/
private theorem extend_at_prime {R F : Type u} [CommRing R] [IsRegularLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] (i : Spec (.of R) ⟶ S)
    (x : Spec (.of F) ⟶ G.left) (hx : x ≫ G.hom = sp[algebraMap R F] ≫ i)
    (P : Ideal R) [P.IsPrime] (hp : P.height ≤ 2) :
    ∃ (j : Localization.AtPrime P →+* F) (z : Spec (.of (Localization.AtPrime P)) ⟶ G.left),
      j.comp (algebraMap R (Localization.AtPrime P)) = algebraMap R F ∧
        z ≫ G.hom = sp[algebraMap R (Localization.AtPrime P)] ≫ i ∧ sp[j] ≫ z = x := by
  have : IsDomain R := IsRegularLocalRing.isDomain _
  obtain ⟨j, hj⟩ := lift_to_field P (algebraMap R F) (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
    exact bot_le)
  let := j.toAlgebra
  have : IsFractionRing (Localization.AtPrime P) F := fraction_at_prime P j hj
  obtain ⟨hreg, hd⟩ := localization_regular_dim P hp
  obtain ⟨z, hz, he⟩ := exists_extension_of_dim_le_two G hd
    (sp[algebraMap R (Localization.AtPrime P)] ≫ i) x (by
      change x ≫ G.hom = sp[j] ≫ _
      rw [← Category.assoc, sp_comp, hj, hx])
  exact ⟨j, z, hj, hz, he⟩

/-- Cut by a regular parameter. Over the quotient the section extends by induction,
so it lands in an affine neighbourhood of the image of the closed point.
Each height-one prime and the parameter lie under a common prime of height at most
two. Comparing the two extensions there puts every height-one value in the same
affine open, so Hartogs extension applies. -/
theorem exists_extension [S.IsSeparated] {R F : Type u}
    [CommRing R] [IsRegularLocalRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (i : Spec (.of R) ⟶ S) (x : Spec (.of F) ⟶ G.left)
    (hx : x ≫ G.hom = sp[algebraMap R F] ≫ i) :
    ∃ z : Spec (.of R) ⟶ G.left, z ≫ G.hom = i ∧ sp[algebraMap R F] ≫ z = x := by
  have : G.left.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from G.hom]
    infer_instance
  induction hn : IsLocalRing.embeddingDim R using Nat.strong_induction_on generalizing R F with
  | h n ih =>
  by_cases hd : ringKrullDim R ≤ 2
  · exact exists_extension_of_dim_le_two G hd i x hx
  obtain ⟨I, hI, hi, hreg, hlt, hmeet⟩ := exists_parameter R (lt_of_not_ge hd)
  obtain ⟨a, z, ha, hz, he⟩ := extend_at_prime G i x hx I (hi.trans (by decide))
  let K := FractionRing (R ⧸ I)
  let r := algebraMap (R ⧸ I) K
  let q := Ideal.Quotient.mk I
  obtain ⟨j, hj⟩ := lift_to_field I (r.comp q) (by
    intro t ht
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (IsFractionRing.injective (R ⧸ I) K)
    rw [map_zero]
    exact ht)
  have hemb : IsLocalRing.embeddingDim (R ⧸ I) < n := by
    rw [IsRegularLocalRing.dim_eq (R ⧸ I), IsRegularLocalRing.dim_eq R, hn] at hlt
    exact_mod_cast hlt
  have hbase : (sp[j] ≫ z) ≫ G.hom = sp[r] ≫ sp[q] ≫ i := by
    rw [Category.assoc, hz, ← Category.assoc, sp_comp, hj, ← Category.assoc, sp_comp]
  obtain ⟨v, _, hv⟩ := ih _ hemb (sp[q] ≫ i) (sp[j] ≫ z) hbase rfl
  obtain ⟨H, hH, hvH, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (v (IsLocalRing.closedPoint (R ⧸ I))))
  suffices ∃ z : Spec (.of R) ⟶ G.left, sp[algebraMap R F] ≫ z = x by
    obtain ⟨w, hw⟩ := this
    refine ⟨w, ?_, hw⟩
    have := dominant_of_injective (algebraMap R F) (IsFractionRing.injective R F)
    apply ext_of_isDominant sp[algebraMap R F]
    rw [← Category.assoc, hw, hx]
  apply exists_extension_in_affine x H hH
  intro P hP hp
  obtain ⟨Q, hQ, hq, hIQ, hPQ⟩ := hmeet P hP hp
  obtain ⟨b, w, hb, _, hw⟩ := extend_at_prime G i x hx Q hq
  obtain ⟨l, hl, hlz⟩ := agree_at_prime hIQ a b ha hb z w (he.trans hw.symm)
  have hall := mem_chart_of_parameter I Q hIQ K (j.comp l)
    (by rw [RingHom.comp_assoc, hl, hj]) w v
    (by rw [← sp_comp, Category.assoc, hlz, hv]) H hvH
  obtain ⟨c, hc⟩ := map_between_localizations hPQ
  obtain ⟨e, he'⟩ := lift_to_field P (algebraMap R F) (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
    exact bot_le)
  refine ⟨e, sp[c] ≫ w, he', ?_, ?_⟩
  · have hcomp : e.comp c = b := by
      apply IsLocalization.ringHom_ext Q.primeCompl
      rw [RingHom.comp_assoc, hc, he', hb]
    rw [← Category.assoc, sp_comp, hcomp, hw]
  · rintro _ ⟨t, rfl⟩
    exact hall _

end SectionExtension

/-- **Standard result.** For an abelian scheme over a regular local ring, every point
over the fraction field extends to a section.

T. Keller, *On the Tate-Shafarevich group of Abelian schemes over higher dimensional bases
over finite fields*, [arXiv 1410.5293](https://arxiv.org/pdf/1410.5293#page=8), Theorem 3.3, second assertion. Apply the isomorphism
of sheaves on the smooth site to the base itself. The base here is regular, noetherian,
integral and separated. The theorem imposes no restriction on the characteristic.

We reduce to regular local surfaces by induction on the dimension. The section over a
parameter divisor selects a single affine chart containing all height-one values. -/
theorem Standard.exists_section_of_abelianScheme_of_regularLocalRing
    {R F : Type u} [CommRing R] [IsRegularLocalRing R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G]
    [IsProper G.hom] [Smooth G.hom] [GeometricallyConnected G.hom]
    (x : Spec (.of F) ⟶ G.left) (hx : x ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R F))) :
    ∃ z : Spec (.of R) ⟶ G.left, z ≫ G.hom = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ z = x := by
  exact SectionExtension.exists_extension G (𝟙 _) x (by rw [Category.comp_id, hx])

end SectionConjecture
