import SectionConjecture.Standard.SturdyModel
import SectionConjecture.Standard.BranchPurity
import SectionConjecture.Standard.NormalModelReducedFibre
import SectionConjecture.Standard.NodeEtaleChart
import SectionConjecture.Standard.SmoothPointRegular
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.Integral
import OAI.NumberTheory.Transcendence.Deep.Primitive.ValEt
import StacksFrontier.RingTheory.GeometricallyNormal.TFAE
import TauCeti.RingTheory.RegularLocalRing.Node
import TauCeti.RingTheory.Smooth.Regular
import TemperedFundamentalGroups.SemistableReduction.Node

/-!
# Height-one centres on a regular inertia chart

For the local argument in #3707, step 1 (Pop–Stix, Corollary 10), we pass from the centre of
a valuation on a sturdy model to a regular local ring inside a finite extension of the function
field. At regular points we use the local ring itself. At singular points the input is
`exists_etale_node_chart_of_singular`, an étale chart at a node, from the local structure of
nodal families (`exists_etale_node_chart_of_node`). We construct a finite regular cover using
the power map of the node, lift the given valuation, and prove the dimension bound upstairs.
The height-one centres are classified by restriction to the coefficient field and the
special fibre.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped TensorProduct

namespace SectionConjecture.Standard.SturdyModel

/-- The valuation dominates the localization of an affine chart at its centre.
This is the initial chart in step 1 of the construction for #3707. -/
theorem exists_dominated_chart {K M : Type} [Field K] [Field M] [Algebra K M]
    {O : ValuationSubring K} (X : SturdyModel K M O) (w : ValuationSubring M)
    (hw : w.comap (algebraMap K M) = O) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra O S) (ι : Spec (.of S) ⟶ X.model.sch.left)
      (j : S →+* M) (p : Ideal S) (_ : p.IsPrime),
      X.model.Chart X.η S ι j ∧ (∀ s, j s ∈ w) ∧ (∀ s, j s ∈ w.nonunits ↔ s ∈ p) := by
  let _ : IsDiscreteValuationRing O := X.dvr
  obtain ⟨l, hl⟩ := X.model.exists_centre X.η hw
  obtain ⟨S, _, _, ι, j, p, chart, hp⟩ :=
    X.model.exists_chart X.η ⟨X.flat, X.mono⟩ (l (closedPoint w))
  obtain ⟨hj, hp'⟩ := chart.of_centre l hl hp
  exact ⟨S, inferInstance, inferInstance, ι, j, p.asIdeal, p.isPrime, chart, hj,
    fun s => w.mem_nonunits_iff.trans (hp' s)⟩

/-- At a regular centre, the localization of the affine chart gives the regular local subring
required in step 1 of #3707. The bottom intermediate field identifies with the given function
field. -/
theorem exists_regular_localization {M C S : Type} [Field M] [Field C] [Algebra M C] [CommRing S]
    (W : ValuationSubring C) (j : S →+* M) (hj : Function.Injective j)
    (hdiv : ∀ x : M, ∃ f g, j g ≠ 0 ∧ x = j f / j g) (p : Ideal S) [p.IsPrime]
    (hw : ∀ s, algebraMap M C (j s) ∈ W)
    (hp : ∀ s, algebraMap M C (j s) ∈ W.nonunits ↔ s ∈ p)
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) :
    ∃ (L : IntermediateField M C) (_ : FiniteDimensional M L) (B : Subring L)
      (_ : IsRegularLocalRing B) (_ : IsFractionRing B L) (_ : Algebra S B),
      IsLocalization.AtPrime B p ∧
        (∀ s : S, algebraMap L C (algebraMap S B s).val = algebraMap M C (j s)) ∧
        (∀ b : B, algebraMap L C b.val ∈ W) ∧
        (∀ b : B, algebraMap L C b.val ∈ W.nonunits ↔ b ∈ IsLocalRing.maximalIdeal B) := by
  let L : IntermediateField M C := ⊥
  let : Algebra S L := ((algebraMap M L).comp j).toAlgebra
  have : IsDomain S := hj.isDomain j
  have : FaithfulSMul S L :=
    (faithfulSMul_iff_algebraMap_injective S L).mpr ((algebraMap M L).injective.comp hj)
  have : IsFractionRing S L := by
    refine IsFractionRing.of_field S L fun x => ?_
    obtain ⟨y, rfl⟩ := (IntermediateField.botEquiv M C).symm.surjective x
    obtain ⟨f, g, -, rfl⟩ := hdiv y
    refine ⟨f, g, ?_⟩
    rw [IntermediateField.botEquiv_symm]
    exact map_div₀ (algebraMap M L) (j f) (j g)
  let A := Localization.subalgebra.ofField L p.primeCompl p.primeCompl_le_nonZeroDivisors
  let B : Subring L := A.toSubring
  let algebraSB : Algebra S B := inferInstanceAs (Algebra S A)
  have hB : IsLocalization.AtPrime B p := inferInstanceAs (IsLocalization.AtPrime A p)
  have hFrac : IsFractionRing B L := inferInstanceAs (IsFractionRing A L)
  have hRegular : IsRegularLocalRing B := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) B).toRingEquiv
  have hcomp (s : S) : algebraMap L C (algebraMap S B s).val = algebraMap M C (j s) :=
    (IsScalarTower.algebraMap_apply M L C (j s)).symm
  let g : S →+* W := ((algebraMap M C).comp j).codRestrict W.toSubring hw
  have hP : (maximalIdeal W).comap g = p := by
    ext s
    exact W.coe_mem_nonunits_iff.symm.trans (hp s)
  have hg (x : p.primeCompl) : IsUnit (g x) := by
    by_contra hn
    have hx : (x : S) ∈ (maximalIdeal W).comap g := (mem_maximalIdeal _).mpr hn
    exact x.property (hP ▸ hx)
  let u : B →+* W := IsLocalization.lift hg
  have hu : u.comp (algebraMap S B) = g := RingHom.ext (IsLocalization.lift_eq hg)
  have : IsLocalHom u := by
    apply ((local_hom_TFAE u).out 1 4).mpr
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p B, Ideal.map_le_iff_le_comap,
      Ideal.comap_comap, hu, hP]
  have hmap : W.subtype.comp u = (algebraMap L C).comp B.subtype := by
    apply IsLocalization.ringHom_ext p.primeCompl
    refine RingHom.ext fun s => ?_
    change ((u (algebraMap S B s) : W) : C) = algebraMap L C (algebraMap S B s).val
    have hs : u (algebraMap S B s) = g s := DFunLike.congr_fun hu s
    rw [hs, hcomp]
    rfl
  have he (b : B) : (u b : C) = algebraMap L C b.val := DFunLike.congr_fun hmap b
  refine ⟨L, inferInstance, B, hRegular, hFrac, algebraSB, hB,
    hcomp, ?_, ?_⟩
  · intro b
    rw [← he b]
    exact (u b).property
  · intro b
    rw [← he b, W.coe_mem_nonunits_iff]
    change b ∈ (maximalIdeal W).comap u ↔ _
    rw [maximalIdeal_comap]

/-- A height-one prime contracts away
from the generic point. For a localization it stays height one. In a quasi-finite
local chart of dimension at least two it contracts strictly below the centre. -/
theorem under_height_one {S B : Type} [CommRing S] [CommRing B] [IsDomain B]
    [IsLocalRing B] [Algebra S B] (p : Ideal S) [p.IsPrime]
    (hB : IsLocalization.AtPrime B p ∨
      (Algebra.QuasiFinite S B ∧ 1 < (maximalIdeal B).height))
    (P : Ideal B) [P.IsPrime] (hP : P.height = 1) :
    P.under S ≠ ⊥ ∧ P.under S ≤ (maximalIdeal B).under S ∧
      ((P.under S).height = 1 ∨ P.under S < (maximalIdeal B).under S) := by
  have hQ : Algebra.QuasiFinite S B := by
    rcases hB with hl | ⟨hq, _⟩
    · exact .of_isLocalization p.primeCompl
    · exact hq
  have hle : P ≤ maximalIdeal B := le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  have hle' : P.under S ≤ (maximalIdeal B).under S := Ideal.comap_mono hle
  refine ⟨?_, hle', ?_⟩
  · intro he
    have hu : (⊥ : Ideal B).under S = P.under S :=
      le_antisymm (Ideal.comap_mono bot_le) (he.le.trans bot_le)
    exact Ideal.ne_bot_of_height_eq_one hP
      (Algebra.QuasiFinite.eq_of_le_of_under_eq _ _ bot_le hu).symm
  · rcases hB with hl | ⟨_, hdim⟩
    · exact Or.inl ((IsLocalization.height_under p.primeCompl P).trans hP)
    · refine Or.inr (lt_of_le_of_ne hle' ?_)
      intro he
      have e := Algebra.QuasiFinite.eq_of_le_of_under_eq P (maximalIdeal B) hle he
      exact hdim.ne (hP.symm.trans (congrArg Ideal.height e))

/-- On an affine chart of the sturdy model,
a vertical height-one centre, or a vertical centre properly generalizing the chosen
centre, gives the valuation of a component through the chosen centre. -/
theorem mem_through_of_chart {K M S : Type} [Field K] [Field M] [Algebra K M]
    {O : ValuationSubring K} (X : SturdyModel K M O) [CommRing S] [Algebra O S]
    {ι : Spec (.of S) ⟶ X.model.sch.left} {j : S →+* M}
    (h : X.model.Chart X.η S ι j) (v w : ValuationSubring M)
    (hv : v.comap (algebraMap K M) = O) (hvj : ∀ s, j s ∈ v) (hwj : ∀ s, j s ∈ w)
    (q p : Ideal S) [q.IsPrime] [p.IsPrime]
    (hq : ∀ s, j s ∈ v.nonunits ↔ s ∈ q) (hp : ∀ s, j s ∈ w.nonunits ↔ s ∈ p)
    (hle : q ≤ p) (hgood : q.height = 1 ∨ q < p) : v ∈ X.through w := by
  have : IsDiscreteValuationRing O := X.dvr
  have : IsOpenImmersion ι := h.isOpenImmersion
  have centres (u : ValuationSubring M) (hu : ∀ s, j s ∈ u) (r : Ideal S) [r.IsPrime]
      (hr : ∀ s, j s ∈ u.nonunits ↔ s ∈ r) :
      ∃ l : Spec (.of u) ⟶ X.model.sch.left,
        Spec.map (CommRingCat.ofHom (algebraMap u M)) ≫ l = X.model.genericPoint X.η ∧
        l (closedPoint u) = ι (⟨r, inferInstance⟩ : PrimeSpectrum S) := by
    let a : S →+* u := j.codRestrict u.toSubring hu
    refine ⟨Spec.map (CommRingCat.ofHom a) ≫ ι, ?_, ?_⟩
    · rw [← Category.assoc, ← Spec.map_comp, ← h.comp_eq]
      rfl
    · change ι (PrimeSpectrum.comap a (closedPoint u)) = ι _
      congr 1
      refine PrimeSpectrum.ext (Ideal.ext fun s => ?_)
      change a s ∈ maximalIdeal u ↔ s ∈ r
      exact (ValuationSubring.coe_mem_nonunits_iff (a := a s)).symm.trans (hr s)
  obtain ⟨lv, hlv, hvpt⟩ := centres v hvj q hq
  obtain ⟨lw, hlw, hwpt⟩ := centres w hwj p hp
  let ξ : PrimeSpectrum S := ⟨q, inferInstance⟩
  let y : PrimeSpectrum S := ⟨p, inferInstance⟩
  have hbase : X.model.sch.hom.base (ι ξ) = closedPoint O := by
    rw [← hvpt]
    exact X.model.base_centre X.η hv hlv
  have hξ : X.model.IsComponentPoint (ι ξ) := by
    rcases hgood with hheight | hlt
    · have : IsDomain S := h.injective.isDomain j
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
      have hϖ₀ : algebraMap O S ϖ ≠ 0 := by
        intro he
        apply hϖ.ne_zero
        apply Subtype.ext
        change (ϖ : K) = 0
        apply (algebraMap K M).injective
        simpa only [h.apply_algebraMap, map_zero] using congrArg j he
      refine X.model.isComponentPoint_of_height_eq_one ι h.comp_hom
        hϖ.maximalIdeal_eq hϖ₀ ξ hheight ?_
      apply (h.base_eq_iff (p := ξ)).mp hbase
      rw [hϖ.maximalIdeal_eq]
      exact Ideal.mem_span_singleton_self ϖ
    · apply (X.model.isComponentPoint_iff_not_isClosed (ι ξ) hbase).mpr
      intro hclosed
      exact hlt.ne ((h.isMaximal (p := ξ) hclosed).eq_of_le
        (inferInstance : p.IsPrime).ne_top hle)
  have hc : X.model.IsComponentValuation X.η v (ι ξ) := by
    rw [← hvpt]
    exact X.model.isComponentValuation_of_centre X.η ⟨X.flat, X.mono⟩ hlv (by
      rw [hvpt]
      exact hξ)
  exact (X.mem_through).mpr ⟨(X.mem_comp v).mpr ⟨ι ξ, hc⟩,
    ι ξ, ι y, hc, ⟨lw, hlw, hwpt⟩, h.specializes_iff.mpr hle⟩

/-- A quasi-finite chart gives a finite extension of function fields.
Compatibility can be checked in the ambient field. -/
theorem finite_of_quasiFinite_chart {M C S : Type} [Field M] [Field C] [Algebra M C]
    [CommRing S] (j : S →+* M) (L : IntermediateField M C) (B : Subring L)
    [IsFractionRing B L] [Algebra S B] [Algebra.QuasiFinite S B]
    (hj : ∀ s : S, algebraMap L C (algebraMap S B s).val = algebraMap M C (j s)) :
    FiniteDimensional M L := by
  let _ : Algebra S M := j.toAlgebra
  let _ : Algebra S L := ((algebraMap B L).comp (algebraMap S B)).toAlgebra
  have : IsScalarTower S B L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower S M L := IsScalarTower.of_algebraMap_eq fun s => by
    apply (algebraMap L C).injective
    change algebraMap L C (algebraMap S B s).val =
      algebraMap L C (algebraMap M L (j s))
    rw [← IsScalarTower.algebraMap_apply M L C]
    exact hj s
  have : Algebra.QuasiFinite S L := Algebra.QuasiFinite.of_isLocalization (nonZeroDivisors B)
  have : Algebra.QuasiFinite M L := Algebra.QuasiFinite.of_restrictScalars S M L
  exact Module.Finite.of_quasiFinite

/-- Place an embedded chart in its fraction
field inside the given closure. The chart's copy of the base has quotients generating
the original function field, so the resulting field contains that function field. -/
theorem exists_subfield_of_chart {M C S R : Type} [Field M] [Field C] [Algebra M C]
    [CommRing S] [CommRing R] [Algebra S R]
    (j : S →+* M) (hdiv : ∀ x : M, ∃ f g, j g ≠ 0 ∧ x = j f / j g)
    (f : R →+* C) (hf : Function.Injective f)
    (hj : ∀ s, f (algebraMap S R s) = algebraMap M C (j s)) :
    ∃ (L : IntermediateField M C) (B : Subring L) (_ : IsFractionRing B L) (e : R ≃+* B),
      ∀ r : R, algebraMap L C (e r).val = f r := by
  let D := Subfield.closure (f.range : Set C)
  have hbase (x : M) : algebraMap M C x ∈ D := by
    obtain ⟨a, b, -, rfl⟩ := hdiv x
    rw [map_div₀, ← hj a, ← hj b]
    exact D.div_mem (Subfield.subset_closure ⟨_, rfl⟩)
      (Subfield.subset_closure ⟨_, rfl⟩)
  let L : IntermediateField M C := D.toIntermediateField hbase
  let g : R →+* L := f.codRestrict L.toSubring fun r => Subfield.subset_closure ⟨r, rfl⟩
  have hfrac : IsFractionRing g.range L := by
    have : FaithfulSMul g.range L :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    apply IsFractionRing.of_field
    intro x
    have hx : (x : C) ∈ Subfield.closure (f.range : Set C) := x.property
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.mp hx
    rw [Subring.closure_eq] at ha hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    refine ⟨g.rangeRestrict u, g.rangeRestrict v, ?_⟩
    exact Subtype.ext hab.symm
  let e : R ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h => hf (congrArg (fun z : g.range => (z.val : C)) h),
      g.rangeRestrict_surjective⟩
  exact ⟨L, g.range, hfrac, e, fun _ => rfl⟩

/-- A lift through a quasi-finite local domain is
automatically injective if it is injective on the original affine chart. -/
theorem injective_of_quasiFinite_lift {S R C : Type} [CommRing S] [CommRing R]
    [IsDomain R] [Field C] [Algebra S R] [Algebra.QuasiFinite S R] (f : R →+* C)
    (hf : Function.Injective (f.comp (algebraMap S R))) : Function.Injective f := by
  have := RingHom.ker_isPrime f
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  symm
  apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := S) _ _ bot_le
  refine le_antisymm (Ideal.comap_mono bot_le) ?_
  intro s hs
  have he : f (algebraMap S R s) = 0 := hs
  have hs0 : s = 0 := hf (he.trans (map_zero (f.comp (algebraMap S R))).symm)
  simp [hs0]

/-- Transport the local lift to its realization
as a subring of the function field of the cover. -/
theorem transport_local_chart {M C S R : Type} [Field M] [Field C] [Algebra M C]
    [CommRing S] [CommRing R] [IsRegularLocalRing R] [Algebra S R] [Algebra.QuasiFinite S R]
    (j : S →+* M) (W : ValuationSubring C) (u : R →+* W) [IsLocalHom u]
    (hu : ∀ s, (u (algebraMap S R s) : C) = algebraMap M C (j s))
    (hd : 1 < (maximalIdeal R).height) (L : IntermediateField M C) (B : Subring L)
    (e : R ≃+* B) (he : ∀ r : R, algebraMap L C (e r).val = (u r : C)) :
    ∃ (_ : IsRegularLocalRing B) (_ : Algebra S B), Algebra.QuasiFinite S B ∧
      1 < (maximalIdeal B).height ∧
      (∀ s : S, algebraMap L C (algebraMap S B s).val = algebraMap M C (j s)) ∧
      (∀ b : B, algebraMap L C b.val ∈ W) ∧
      (∀ b : B, algebraMap L C b.val ∈ W.nonunits ↔ b ∈ maximalIdeal B) := by
  have hB := IsRegularLocalRing.of_ringEquiv e
  let a := (e.toRingHom.comp (algebraMap S R)).toAlgebra
  let E : R ≃ₐ[S] B := { e with commutes' := fun _ => rfl }
  have hm : (maximalIdeal B).comap e = maximalIdeal R := by
    ext r
    simp [Ideal.mem_comap, mem_maximalIdeal]
  refine ⟨hB, a, (Algebra.QuasiFinite.iff_of_algEquiv E).mp inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [← RingEquiv.height_comap e, hm]
    exact hd
  · exact fun s => (he (algebraMap S R s)).trans (hu s)
  · intro b
    obtain ⟨r, rfl⟩ := e.surjective b
    rw [he]
    exact (u r).property
  · intro b
    obtain ⟨r, rfl⟩ := e.surjective b
    rw [he, W.coe_mem_nonunits_iff]
    change r ∈ (maximalIdeal W).comap u ↔ r ∈ (maximalIdeal B).comap e
    rw [maximalIdeal_comap, hm]

/-- An injective local map into a valuation ring of an
algebraically closed field extends to a local map on a finite local domain
algebra. Integrality ensures that the extension lands in the valuation ring
and that the inverse image of its maximal ideal is maximal. -/
theorem exists_local_finite_lift {C T R : Type} [Field C] [IsAlgClosed C]
    [CommRing T] [IsDomain T] [IsLocalRing T] [CommRing R] [IsDomain R] [IsLocalRing R]
    [Algebra T R] [Module.Finite T R] [FaithfulSMul T R]
    (W : ValuationSubring C) (t : T →+* W) (ht : Function.Injective t) [IsLocalHom t] :
    ∃ f : R →+* W, IsLocalHom f ∧ ∀ x : T, f (algebraMap T R x) = t x := by
  let : Algebra T C := (W.subtype.comp t).toAlgebra
  have : Module.IsTorsionFree T R :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective T R)
  have : Module.IsTorsionFree T C :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (Subtype.val_injective.comp ht)
  let g : R →ₐ[T] C := IsAlgClosed.lift
  have hcomm : (algebraMap W C).comp t = g.toRingHom.comp (algebraMap T R) :=
    RingHom.ext fun x => (g.commutes x).symm
  have hW : W.valuation.Integers W :=
    ⟨Subtype.val_injective, W.valuation_le_one,
      fun x hx => ⟨⟨x, W.mem_of_valuation_le_one x hx⟩, rfl⟩⟩
  have hmem (r : R) : g r ∈ W := by
    have hr := IsIntegral.map_of_comp_eq t g.toRingHom hcomm (IsIntegral.of_finite (R := T) r)
    exact W.mem_of_valuation_le_one _ (hW.isIntegral_iff_v_le_one.mp hr)
  let f : R →+* W := g.toRingHom.codRestrict W.toSubring hmem
  have he (x : T) : f (algebraMap T R x) = t x := Subtype.ext (g.commutes x)
  let P := (IsLocalRing.maximalIdeal W).comap f
  have hP : P.under T = IsLocalRing.maximalIdeal T := by
    change ((IsLocalRing.maximalIdeal W).comap f).comap (algebraMap T R) = _
    rw [Ideal.comap_comap, show f.comp (algebraMap T R) = t from RingHom.ext he,
      IsLocalRing.maximalIdeal_comap]
  have : P.IsPrime := inferInstanceAs ((IsLocalRing.maximalIdeal W).comap f).IsPrime
  have hm : P.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under P
      (hP.symm ▸ IsLocalRing.maximalIdeal.isMaximal T)
  exact ⟨f, ((IsLocalRing.local_hom_TFAE f).out 1 5).mpr (IsLocalRing.eq_maximalIdeal hm), he⟩

open OAI.NumberTheory.Transcendence in
/-- Lift the chosen point of an étale chart to the valuation ring.
`Deep.strictHenselian_val` gives the henselian ring and separably closed residue field.
`Scheme.exists_fac_of_etale_of_isSepClosed` chooses the prescribed residual point, which
`Hensel.exists_lift` lifts before localizing at its centre. -/
theorem exists_local_etale_lift {C S A : Type} [Field C] [IsAlgClosed C] [CommRing S] [CommRing A]
    [Algebra S A] [Algebra.Etale S A] (W : ValuationSubring C) (v : S →+* W)
    (q : Ideal A) [q.IsPrime] (hq : q.under S = (maximalIdeal W).comap v) :
    ∃ t : Localization.AtPrime q →+* W, IsLocalHom t ∧
      ∀ s : S, t (algebraMap S (Localization.AtPrime q) s) = v s := by
  have := Deep.strictHenselian_val W
  let f := Spec.map (CommRingCat.ofHom (algebraMap S A))
  have : Etale f := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  let g := Spec.map (CommRingCat.ofHom v)
  let i := Spec.map (CommRingCat.ofHom (residue W))
  let x : Spec (.of A) := ⟨q, inferInstance⟩
  have hi : i default = closedPoint W := spMap_field_closed (residue W) _
  have hx : f x = (i ≫ g) default := by
    change PrimeSpectrum.comap (algebraMap S A) x = g (i default)
    rw [hi]
    exact PrimeSpectrum.ext hq
  obtain ⟨r, hr, hrx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (i ≫ g) x hx
  obtain ⟨l, hl, hrl⟩ := Hensel.exists_lift f g r hr
  obtain ⟨b, rfl⟩ := Spec.map_surjective l
  have hb : b.hom.comp (algebraMap S A) = v := by
    change Spec.map b ≫ Spec.map (CommRingCat.ofHom (algebraMap S A)) = g at hl
    rw [← Spec.map_comp] at hl
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hl)
  have hq' : (maximalIdeal W).comap b.hom = q := by
    have e := congrArg (fun m => m default) hrl
    change Spec.map b (i default) = r default at e
    rw [hi, hrx] at e
    exact congrArg PrimeSpectrum.asIdeal e
  have hunit (a : q.primeCompl) : IsUnit (b.hom a) := by
    by_contra hn
    have ha : (a : A) ∈ (maximalIdeal W).comap b.hom := (mem_maximalIdeal _).mpr hn
    exact a.property (hq' ▸ ha)
  let t : Localization.AtPrime q →+* W := IsLocalization.lift hunit
  have ht : t.comp (algebraMap A (Localization.AtPrime q)) = b.hom :=
    RingHom.ext (IsLocalization.lift_eq hunit)
  refine ⟨t, ?_, fun s => ?_⟩
  · apply ((local_hom_TFAE t).out 1 4).mpr
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap,
      Ideal.comap_comap, ht, hq']
  · rw [IsScalarTower.algebraMap_apply S A (Localization.AtPrime q), IsLocalization.lift_eq hunit]
    exact DFunLike.congr_fun hb s

/-- Lift first to the specified
point of an étale neighbourhood, then to its finite local cover. The map
on the local ring of the neighbourhood is injective by quasi-finiteness. -/
theorem lift_to_finite_cover {S A C : Type} [CommRing S] [CommRing A] [Algebra S A]
    [Algebra.Etale S A] [Field C] [IsAlgClosed C]
    (W : ValuationSubring C) (v : S →+* W) (hv : Function.Injective v)
    (q : Ideal A) [q.IsPrime] (hq : q.under S = (maximalIdeal W).comap v)
    (R : Type) [CommRing R] [IsRegularLocalRing R] [Algebra (Localization.AtPrime q) R]
    [Module.Finite (Localization.AtPrime q) R] [FaithfulSMul (Localization.AtPrime q) R] :
    ∃ (_ : Algebra S R) (_ : Algebra.QuasiFinite S R) (u : R →+* W) (_ : IsLocalHom u),
      ∀ s, u (algebraMap S R s) = v s := by
  let T := Localization.AtPrime q
  have : IsDomain R := IsRegularLocalRing.isDomain R
  have : IsDomain T := (FaithfulSMul.algebraMap_injective T R).isDomain (algebraMap T R)
  have : Algebra.QuasiFinite S T := .of_isLocalization q.primeCompl
  obtain ⟨t, ht, he⟩ := exists_local_etale_lift W v q hq
  have hti : Function.Injective t := by
    have hu : Function.Injective ((W.subtype.comp t) : T →+* C) := by
      apply injective_of_quasiFinite_lift (S := S)
      rw [show (W.subtype.comp t).comp (algebraMap S T) = W.subtype.comp v from
        RingHom.ext fun s => congrArg W.subtype (he s)]
      exact Subtype.val_injective.comp hv
    exact fun _ _ h => hu (congrArg W.subtype h)
  obtain ⟨u, hlu, hu⟩ := exists_local_finite_lift (R := R) W t hti
  let a := ((algebraMap T R).comp (algebraMap S T)).toAlgebra
  have : IsScalarTower S T R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨a, Algebra.QuasiFinite.trans S T R, u, hlu, fun s => (hu _).trans (he s)⟩

variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {O : ValuationSubring K} {X : SturdyModel K M O}
  {S : Type} [CommRing S] [Algebra O S]
  {ι : Spec (.of S) ⟶ X.model.sch.left} {j : S →+* M}

/-- Restriction to the coefficient
field is trivial or is the given discrete valuation. A height-one centre
excludes the trivial valuation on the whole function field. -/
theorem restriction_of_chart (h : X.model.Chart X.η S ι j) (v : ValuationSubring M)
    (hv : ∀ s, j s ∈ v) (q : Ideal S) (hne : q ≠ ⊥)
    (hq : ∀ s, j s ∈ v.nonunits ↔ s ∈ q) :
    (v.comap (algebraMap K M) = ⊤ ∧ v ≠ ⊤) ∨ v.comap (algebraMap K M) = O := by
  let := X.dvr
  have hle : O ≤ v.comap (algebraMap K M) := by
    intro x hx
    rw [ValuationSubring.mem_comap, ← h.apply_algebraMap ⟨x, hx⟩]
    exact hv _
  rcases ValuationSubring.eq_self_or_eq_top_of_le hle with he | he
  · exact Or.inr he.symm
  refine Or.inl ⟨he, fun ht => hne (eq_bot_iff.mpr ?_)⟩
  intro s hs
  have hn := (hq s).mpr hs
  rw [ht, ValuationSubring.mem_nonunits_iff_or] at hn
  exact Ideal.mem_bot.mpr (h.injective ((hn.resolve_right
    (not_not.mpr (ValuationSubring.mem_top _))).trans (map_zero j).symm))

/-- On a regular localization or a
quasi-finite local cover of dimension at least two, the only height-one centres are
horizontal or lie on components through the original centre. -/
theorem inertia_chart_cases {C : Type} [Field C] [Algebra M C]
    (h : X.model.Chart X.η S ι j)
    (L : IntermediateField M C) (B : Subring L) [IsRegularLocalRing B] [Algebra S B]
    (p : Ideal S) [p.IsPrime]
    (hB : IsLocalization.AtPrime B p ∨
      (Algebra.QuasiFinite S B ∧ 1 < (maximalIdeal B).height))
    (hj : ∀ s : S, algebraMap L C (algebraMap S B s).val = algebraMap M C (j s))
    (W : ValuationSubring C) (hBW : ∀ b : B, algebraMap L C b.val ∈ W)
    (hw : ∀ b : B, algebraMap L C b.val ∈ W.nonunits ↔ b ∈ maximalIdeal B)
    (P : Ideal B) (hP : P.IsPrime) (ht : P.height = 1)
    (V : ValuationSubring C) (hBV : ∀ b : B, algebraMap L C b.val ∈ V)
    (hv : ∀ b : B, algebraMap L C b.val ∈ V.nonunits ↔ b ∈ P) :
    ((V.comap (algebraMap M C)).comap (algebraMap K M) = ⊤ ∧
      V.comap (algebraMap M C) ≠ ⊤) ∨
    V.comap (algebraMap M C) ∈ X.through (W.comap (algebraMap M C)) := by
  obtain ⟨hne, hle, hgood⟩ := under_height_one p hB P ht
  have hvj (s : S) : j s ∈ V.comap (algebraMap M C) := by
    rw [ValuationSubring.mem_comap, ← hj]
    exact hBV _
  have hq (s : S) :
      j s ∈ (V.comap (algebraMap M C)).nonunits ↔ s ∈ P.under S := by
    rw [FundamentalInequality.mem_nonunits_comap, ← hj, hv, Ideal.mem_under]
  apply (restriction_of_chart h _ hvj _ hne hq).imp_right
  intro hvO
  refine X.mem_through_of_chart h _ _ hvO hvj ?_ _ _ hq ?_ hle hgood
  · intro s
    rw [ValuationSubring.mem_comap, ← hj]
    exact hBW _
  · intro s
    rw [FundamentalInequality.mem_nonunits_comap, ← hj, hw, Ideal.mem_under]

/-- A singular centre of an affine chart is of codimension at least two.
The localizations of height at most one are Dedekind domains and hence regular. -/
theorem one_lt_height_of_singular {K M S : Type} [Field K] [Field M] [Algebra K M]
    {O : ValuationSubring K} {X : SturdyModel K M O} [CommRing S] [Algebra O S]
    {ι : Spec (.of S) ⟶ X.model.sch.left} {j : S →+* M}
    (h : X.model.Chart X.η S ι j) (p : Ideal S) [p.IsPrime]
    (hs : ¬ IsRegularLocalRing (Localization.AtPrime p)) : 1 < p.height := by
  by_contra hn
  have hle : p.height ≤ 1 := le_of_not_gt hn
  have := X.dvr
  have := h.finiteType
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing O S
  have : IsDomain S := h.injective.isDomain j
  have : IsIntegrallyClosed (Localization.AtPrime p) := h.isIntegrallyClosed p
  have hd : Ring.KrullDimLE 1 (Localization.AtPrime p) := by
    rw [Ring.krullDimLE_iff, IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact_mod_cast hle
  have : Ring.DimensionLEOne (Localization.AtPrime p) :=
    ⟨fun hI hP => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hd _ hI hP⟩
  have : IsDedekindDomain (Localization.AtPrime p) := {}
  exact hs (IsRegularLocalRing.of_isRegularRing_of_isLocalRing _)

/-- An étale chart followed by a finite injective extension
preserves the lower bound on local dimension at the chosen centre. -/
theorem one_lt_height_of_etale_finite {S A : Type} [CommRing S] [CommRing A]
    [Algebra S A] [Algebra.Etale S A] (q : Ideal A) [q.IsPrime]
    (h : 1 < (q.under S).height) (R : Type) [CommRing R] [IsRegularLocalRing R]
    [Algebra (Localization.AtPrime q) R] [Module.Finite (Localization.AtPrime q) R]
    [FaithfulSMul (Localization.AtPrime q) R] : 1 < (IsLocalRing.maximalIdeal R).height := by
  have hq : (q.under S).height ≤ q.height := by
    rw [PrimeSpectrum.height_eq_orderHeight (⟨q.under S, inferInstance⟩ : PrimeSpectrum S),
      Order.height_eq_iSup_last_eq]
    refine iSup₂_le fun chain hlast => ?_
    have : q.LiesOver chain.last.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hlast⟩
    obtain ⟨lifted, hlength, hlast', -⟩ := Ideal.exists_ltSeries_of_hasGoingDown chain q
    rw [← hlength, PrimeSpectrum.height_eq_orderHeight (⟨q, inferInstance⟩ : PrimeSpectrum A),
      ← hlast']
    exact Order.length_le_height_last
  have hdim : ringKrullDim (Localization.AtPrime q) ≤ ringKrullDim R := by
    rw [ringKrullDim, Order.krullDim]
    refine iSup_le fun chain => ?_
    obtain ⟨Q, hQ⟩ := Algebra.IsIntegral.comap_surjective (Localization.AtPrime q) R chain.head
    have : Q.asIdeal.LiesOver chain.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hQ).symm⟩
    obtain ⟨lifted, hlength, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp chain Q.asIdeal
    rw [← hlength]
    exact Order.LTSeries.length_le_krullDim lifted
  have hlocal : (1 : WithBot ℕ∞) < ringKrullDim (Localization.AtPrime q) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q]
    exact_mod_cast h.trans_le hq
  have hR := hlocal.trans_le hdim
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hR
  exact_mod_cast hR

/-- A centre of height greater than one on the special fibre is closed.
Otherwise it is a component point and its prime is
minimal over the principal ideal of the special fibre. -/
theorem isMaximal_of_one_lt_height (h : X.model.Chart X.η S ι j)
    (p : Ideal S) [p.IsPrime] (hp : p.under O = maximalIdeal O) (ht : 1 < p.height) :
    p.IsMaximal := by
  let := X.dvr
  have := h.finiteType
  have := h.isOpenImmersion
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing O S
  let y : PrimeSpectrum S := ⟨p, inferInstance⟩
  have hy : X.model.sch.hom.base (ι y) = closedPoint O := by
    refine (h.base_eq_iff (p := y)).mpr fun x hx => ?_
    exact (Ideal.mem_under O p).mp (hp.symm ▸ hx)
  apply h.isMaximal (p := y)
  by_contra hn
  have hc := (X.model.isComponentPoint_iff_not_isClosed (ι y) hy).mpr hn
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply ht.not_ge
  refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
    (Ideal.span {algebraMap O S π}) p ⟨⟨inferInstance, ?_⟩, ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem, ← Ideal.mem_under, hp, hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self π
  · intro q hq hle
    let x : PrimeSpectrum S := ⟨q, hq.1⟩
    have hx : X.model.sch.hom.base (ι x) = closedPoint O := by
      refine (h.base_eq_iff (p := x)).mpr ?_
      have hle' : maximalIdeal O ≤ q.under O := by
        rw [hπ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
        exact (Ideal.span_singleton_le_iff_mem _).mp hq.2
      exact fun _ ha => hle' ha
    have he := hc.2 (ι x) hx ((h.specializes_iff (p := x) (q := y)).mpr hle)
    exact (congrArg PrimeSpectrum.asIdeal (ι.isOpenEmbedding.injective he)).ge

/-- The power cover in step 1 of #3707 stays local upon base change to the local
ring of the node. Modulo the two upstairs coordinates, the base ring surjects
onto the quotient. Both coordinates belong to every maximal ideal. -/
theorem isLocalRing_tensor_of_pow {P T Q : Type} [CommRing P] [CommRing T] [CommRing Q]
    [Algebra P T] [Algebra P Q] [IsLocalRing T] [Module.Finite P Q]
    [FaithfulSMul T (T ⊗[P] Q)] (x y : P) (u v : Q) (n : ℕ)
    (hu : algebraMap P Q x = u ^ n) (hv : algebraMap P Q y = v ^ n)
    (hgen : Algebra.adjoin P {u, v} = ⊤)
    (hx : algebraMap P T x ∈ IsLocalRing.maximalIdeal T)
    (hy : algebraMap P T y ∈ IsLocalRing.maximalIdeal T) : IsLocalRing (T ⊗[P] Q) := by
  let B := T ⊗[P] Q
  let i : Q →ₐ[P] B := Algebra.TensorProduct.includeRight
  let J : Ideal B := Ideal.span (i '' ({u, v} : Set Q))
  have hcontract (M : Ideal B) [M.IsMaximal] : M.under T = IsLocalRing.maximalIdeal T :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
  have hJ (M : Ideal B) [M.IsMaximal] : J ≤ M := by
    have hmem {z : P} {w : Q} (hw : algebraMap P Q z = w ^ n)
        (hz : algebraMap P T z ∈ IsLocalRing.maximalIdeal T) : i w ∈ M := by
      apply Ideal.IsPrime.mem_of_pow_mem inferInstance n
      rw [← map_pow, ← hw, AlgHom.commutes, IsScalarTower.algebraMap_apply P T B]
      change algebraMap P T z ∈ M.under T
      rwa [hcontract M]
    apply Ideal.span_le.mpr
    rw [Set.image_pair, Set.pair_subset_iff]
    exact ⟨hmem hu hx, hmem hv hy⟩
  have hsurj : Function.Surjective (algebraMap T (B ⧸ J)) := by
    let π : B →ₐ[T] B ⧸ J := Ideal.Quotient.mkₐ T J
    have htop : Algebra.adjoin T (i '' ({u, v} : Set Q)) = ⊤ :=
      Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := T) _ hgen
    have htop' : Algebra.adjoin T (π '' (i '' ({u, v} : Set Q))) = ⊤ := by
      rw [Algebra.adjoin_image, htop, Algebra.map_top,
          (AlgHom.range_eq_top π).mpr Ideal.Quotient.mk_surjective]
    apply Algebra.surjective_algebraMap_iff.mpr
    rw [← htop', eq_bot_iff]
    apply Algebra.adjoin_le
    rintro _ ⟨z, hz, rfl⟩
    rw [show π z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hz)]
    exact zero_mem _
  have hmem_iff (M : Ideal B) [M.IsMaximal] {z : B} {t : T}
      (e : Ideal.Quotient.mk J z = algebraMap T (B ⧸ J) t) :
      z ∈ M ↔ t ∈ IsLocalRing.maximalIdeal T := by
    have hz : z - algebraMap T B t ∈ M :=
      hJ M ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp e)
    rw [← hcontract M]
    change z ∈ M ↔ algebraMap T B t ∈ M
    exact ⟨fun h => by simpa using M.sub_mem h hz, fun h => by simpa using M.add_mem hz h⟩
  have : Nontrivial B := (FaithfulSMul.algebraMap_injective T B).nontrivial
  obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun N hN => ?_⟩
  ext z
  obtain ⟨t, ht⟩ := hsurj (Ideal.Quotient.mk J z)
  exact (hmem_iff N ht.symm).trans (hmem_iff M ht.symm).symm

/-- The pullback of a localized étale chart to a regular affine scheme is regular.
This is the regularity step for the covering chart in #3707, step 1. -/
theorem isRegularRing_tensor_localization {P A Q : Type} [CommRing P] [CommRing A]
    [CommRing Q] [Algebra P A] [Algebra P Q] [Algebra.Etale P A] [IsRegularRing Q]
    (q : Ideal A) [q.IsPrime] : IsRegularRing (Localization.AtPrime q ⊗[P] Q) := by
  let T := Q ⊗[P] A
  have : IsRegularRing T := TauCeti.IsRegularRing.of_smooth (R := Q)
  let M : Submonoid T := q.primeCompl.map (Algebra.TensorProduct.includeRight (R := P) (A := Q))
  have : IsRegularRing (Localization M) := by
    have : IsNoetherianRing (Localization M) := IsLocalization.isNoetherianRing M _ inferInstance
    apply isRegularRing_iff.mpr
    intro r hr
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M r).toRingEquiv
  let e := IsLocalization.tensorProductEquivOfMapIncludeRight P Q q.primeCompl
    (Localization.AtPrime q) (Localization M)
  exact IsRegularRing.of_ringEquiv
    (e.toRingEquiv.symm.trans (Algebra.TensorProduct.comm P Q (Localization.AtPrime q)).toRingEquiv)

open SemistableReduction in
/-- Pull back the finite power map from the node of thickness one over the chosen point.
Even when the exponent is divisible by the residue characteristic, the fibre over the
origin has a unique point, so the cover of the local ring is itself local. -/
theorem exists_regular_cover_of_pow {D A : Type} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [CommRing A] {π : D} {n : ℕ}
    [Algebra (Node D (π ^ n)) A] [Algebra.Etale (Node D (π ^ n)) A]
    (hπ : Irreducible π) (hn : 0 < n) (q : Ideal A) [q.IsPrime]
    (hx : Node.u (π ^ n) ∈ q.under (Node D (π ^ n)))
    (hy : Node.v (π ^ n) ∈ q.under (Node D (π ^ n))) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsRegularLocalRing R)
      (_ : Algebra (Localization.AtPrime q) R),
      Module.Finite (Localization.AtPrime q) R ∧ FaithfulSMul (Localization.AtPrime q) R := by
  let P := Node D (π ^ n)
  let Q := Node D π
  let T := Localization.AtPrime q
  let : Algebra P Q := Node.kummerAlgebra π n
  have : Module.Finite P Q := Node.kummer_finite π hn
  have : Module.Flat P T := Module.Flat.trans P A T
  have : IsRegularRing Q := by
    have h := (TauCeti.NodeAlgebra.isRegularRing_pow_iff hπ 1).mpr le_rfl
    rw [pow_one] at h
    exact h
  let R := T ⊗[P] Q
  have hf : FaithfulSMul T R := by
    apply (faithfulSMul_iff_algebraMap_injective T R).mpr
    exact Algebra.TensorProduct.includeLeft_injective (S := T) (A := T)
      (R := P) (B := Q) (Node.kummer_injective hπ.ne_zero hn)
  have hc (z : P) (hz : z ∈ q.under P) : algebraMap P T z ∈ maximalIdeal T := by
    rw [IsScalarTower.algebraMap_apply P A T, IsLocalization.AtPrime.to_map_mem_maximal_iff T q]
    exact hz
  have : IsLocalRing R :=
    isLocalRing_tensor_of_pow (T := T) (Node.u (π ^ n)) (Node.v (π ^ n))
      (Node.u π) (Node.v π) n (Node.kummer_algebraMap_u π n)
      (Node.kummer_algebraMap_v π n) (Node.kummer_adjoin_eq_top π n) (hc _ hx) (hc _ hy)
  have : IsRegularRing R := isRegularRing_tensor_localization (P := P) (Q := Q) q
  exact ⟨R, inferInstance, IsRegularLocalRing.of_isRegularRing_of_isLocalRing R,
    inferInstance, inferInstance, hf⟩

open SemistableReduction in
/-- Step 1 of #3707. At the intersection of its two branches, the node with equation
`uv = 0` cannot have a domain as the local ring of an étale chart. -/
theorem node_parameter_ne_zero {D A : Type} [CommRing D] [IsDomain D] [CommRing A]
    {b : D} [Algebra (Node D b) A] [Algebra.Etale (Node D b) A]
    (q : Ideal A) [q.IsPrime] [IsDomain (Localization.AtPrime q)]
    (hx : Node.u b ∈ q.under (Node D b)) (hy : Node.v b ∈ q.under (Node D b)) : b ≠ 0 := by
  rintro rfl
  let P := Node D (0 : D)
  let p := q.under P
  let U := Localization.AtPrime p
  let T := Localization.AtPrime q
  let i : U →+* T := Localization.localRingHom p q (algebraMap P A) rfl
  let : Algebra U T := i.toAlgebra
  have : IsScalarTower P U T := IsScalarTower.of_algebraMap_eq (R := P) (S := U) (A := T)
    fun r => (IsScalarTower.algebraMap_apply P A T r).trans
      (Localization.localRingHom_to_map p q (algebraMap P A) rfl r).symm
  have : Module.Flat P T := Module.Flat.trans P A T
  have : Module.Flat U T := (Module.flat_iff_of_isLocalization U p.primeCompl T).mpr inferInstance
  have : IsLocalHom (algebraMap U T) :=
    Localization.isLocalHom_localRingHom p q (algebraMap P A) rfl
  have : Module.FaithfullyFlat U T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : FaithfulSMul U T := Module.FaithfullyFlat.faithfulSMul (A := U) (B := T)
  let o : P →ₐ[D] D := Node.lift 0 0 (by simp)
  have ho : Ideal.Quotient.mkₐ D p = (Algebra.ofId D (P ⧸ p)).comp o := by
    refine Node.algHom_ext (a := (0 : D)) (S := P ⧸ p)
      (f := Ideal.Quotient.mkₐ D p) (g := (Algebra.ofId D (P ⧸ p)).comp o) ?_ ?_
    · simpa [o] using (Ideal.Quotient.eq_zero_iff_mem.mpr hx :
        Ideal.Quotient.mk p (Node.u (0 : D)) = 0)
    · simpa [o] using (Ideal.Quotient.eq_zero_iff_mem.mpr hy :
        Ideal.Quotient.mk p (Node.v (0 : D)) = 0)
  let ε : Polynomial D →ₐ[D] D := Polynomial.aeval 0
  have hnonzero (z : P) (f : P →ₐ[D] Polynomial D) (hf : f z = Polynomial.X)
      (hfε : ε.comp f = o) : algebraMap P T z ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply P U T]
    intro hz
    have hz' := FaithfulSMul.algebraMap_injective U T (hz.trans (map_zero _).symm)
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl U z).mp hz'
    have h : f (s : P) * Polynomial.X = 0 := by
      simpa only [map_mul, hf, map_zero] using congrArg (fun y : P => f y) hs
    have hs0 : f (s : P) = 0 := (mul_eq_zero.mp h).resolve_right Polynomial.X_ne_zero
    have ho₀ : o s = 0 := by
      rw [← hfε, AlgHom.comp_apply, hs0, map_zero]
    apply s.property
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ D p s = 0
    rw [ho, AlgHom.comp_apply, ho₀]
    exact map_zero (Algebra.ofId D (P ⧸ p))
  let f : P →ₐ[D] Polynomial D := Node.lift Polynomial.X 0 (by simp)
  let g : P →ₐ[D] Polynomial D := Node.lift 0 Polynomial.X (by simp)
  have hf : ε.comp f = o := by
    refine Node.algHom_ext (a := (0 : D)) ?_ ?_ <;>
      simp only [AlgHom.comp_apply, f, o, Node.lift_u, Node.lift_v, ε,
        Polynomial.aeval_X, map_zero]
  have hg : ε.comp g = o := by
    refine Node.algHom_ext (a := (0 : D)) ?_ ?_ <;>
      simp only [AlgHom.comp_apply, g, o, Node.lift_u, Node.lift_v, ε,
        Polynomial.aeval_X, map_zero]
  have hx₀ := hnonzero (Node.u (0 : D)) f
    (Node.lift_u Polynomial.X 0 _) hf
  have hy₀ := hnonzero (Node.v (0 : D)) g
    (Node.lift_v 0 Polynomial.X _) hg
  have huv : Node.u (0 : D) * Node.v (0 : D) = (0 : P) :=
    (Node.u_mul_v (0 : D)).trans (map_zero (algebraMap D P))
  exact mul_ne_zero hx₀ hy₀ (by
    simpa only [map_mul, map_zero] using congrArg (fun z : P => algebraMap P T z) huv)

open SemistableReduction in
/-- The remaining geometric input to step 1 for #3707 (Pop–Stix, Corollary 10).
At a closed point of the special fibre where the total space is singular, give an étale
chart at the origin of a node. Allow a persistent node and a residue field extension.

Apply the local description of nodal curves over a DVR (Stacks Project, Tag 0CDD) to the
semistable model. The geometric special fibre has smooth points and ordinary nodes by the
completed local ring criterion. The tangent cone can be read from the maximal-ideal
filtration even though the completion isomorphisms are only ring isomorphisms.
A smooth point of the morphism would give a regular local ring over the DVR.
This needs further decomposition. -/
theorem exists_etale_node_chart_of_singular [CharZero K] (h : X.model.Chart X.η S ι j)
    (p : Ideal S) [p.IsMaximal] (hp : p.under O = maximalIdeal O)
    (hs : ¬ IsRegularLocalRing (Localization.AtPrime p)) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsDiscreteValuationRing D)
      (π b : D), Irreducible π ∧ (b = 0 ∨ ∃ n : ℕ, 0 < n ∧ b = π ^ n) ∧
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra S A) (_ : Algebra.Etale S A)
        (_ : Algebra (Node D b) A) (_ : Algebra.Etale (Node D b) A)
        (q : Ideal A) (_ : q.IsPrime), q.under S = p ∧
          Node.u b ∈ q.under (Node D b) ∧
          Node.v b ∈ q.under (Node D b) := by
  have := X.dvr
  have := h.finiteType
  have := h.isOpenImmersion
  have : Module.Flat O S := by
    have hf : Flat (Spec.map (CommRingCat.ofHom (algebraMap O S))) := h.comp_hom ▸ inferInstance
    exact RingHom.flat_algebraMap_iff.1 ((HasRingHomProperty.Spec_iff (P := @Flat)).1 hf)
  -- a rational point of the geometric special fibre over `p`
  let κ := AlgebraicClosure (ResidueField O)
  let : Algebra O κ := ((algebraMap (ResidueField O) κ).comp (residue O)).toAlgebra
  have hκ : RingHom.ker (algebraMap O κ) = maximalIdeal O := by
    rw [← ker_residue]
    ext x
    exact map_eq_zero (algebraMap (ResidueField O) κ)
  obtain ⟨𝔫, h𝔫, hrat, hover⟩ :=
    NodeMiddle.exists_isMaximal_over hκ p (Ideal.map_le_iff_le_comap.mpr hp.ge)
  obtain ⟨x, hx, ⟨e⟩⟩ :=
    NodeCompletion.exists_stalk_ringEquiv (κ := κ) X.model.sch.hom ι h.comp_hom 𝔫 hrat
  -- semistability: a smooth point would be regular, so the point is a node
  rcases X.semistable κ (algebraMap O κ) hκ x hx with hsm | hnd
  · exact absurd (isRegularLocalRing_of_smooth_point hκ p 𝔫 hrat hover
      ⟨_, _, inferInstance, ⟨e⟩, hsm⟩) hs
  · exact exists_etale_node_chart_of_node hκ p 𝔫 hrat hover ⟨_, _, inferInstance, ⟨e⟩, hnd⟩

/-- At a regular point use the local ring itself. At a
singular point lift the centre to the finite cover of an étale neighbourhood.
In either case pass to the actual subring of the given algebraic closure. -/
theorem exists_regular_over_chart [CharZero K] {C : Type} [Field C] [Algebra M C]
    [IsAlgClosure M C]
    (h : X.model.Chart X.η S ι j) (p : Ideal S) [p.IsPrime]
    (W : ValuationSubring C) (hW : (W.comap (algebraMap M C)).comap (algebraMap K M) = O)
    (hw : ∀ s, j s ∈ W.comap (algebraMap M C))
    (hp : ∀ s, j s ∈ (W.comap (algebraMap M C)).nonunits ↔ s ∈ p) :
    ∃ (L : IntermediateField M C) (_ : FiniteDimensional M L) (B : Subring L)
      (_ : IsRegularLocalRing B) (_ : IsFractionRing B L) (_ : Algebra S B),
      (IsLocalization.AtPrime B p ∨
        (Algebra.QuasiFinite S B ∧ 1 < (maximalIdeal B).height)) ∧
      (∀ s : S, algebraMap L C (algebraMap S B s).val = algebraMap M C (j s)) ∧
      (∀ b : B, algebraMap L C b.val ∈ W) ∧
      (∀ b : B, algebraMap L C b.val ∈ W.nonunits ↔ b ∈ maximalIdeal B) := by
  have hp' (s : S) : algebraMap M C (j s) ∈ W.nonunits ↔ s ∈ p :=
    FundamentalInequality.mem_nonunits_comap.symm.trans (hp s)
  by_cases hs : IsRegularLocalRing (Localization.AtPrime p)
  · obtain ⟨L, hd, B, hreg, hfrac, a, hl, hrest⟩ :=
      exists_regular_localization W j h.injective h.exists_div p hw hp' hs
    exact ⟨L, hd, B, hreg, hfrac, a, Or.inl hl, hrest⟩
  have hbase : p.under O = maximalIdeal O := by
    ext x
    rw [Ideal.mem_under, ← hp, h.apply_algebraMap,
      ← FundamentalInequality.mem_nonunits_comap, hW, ValuationSubring.coe_mem_nonunits_iff]
  have ht := one_lt_height_of_singular h p hs
  have : p.IsMaximal := isMaximal_of_one_lt_height h p hbase ht
  obtain ⟨D, _, _, _, π, b, hπ, hb, A, _, _, _, _, _, q, _, hq, hx, hy⟩ :=
    exists_etale_node_chart_of_singular h p hbase hs
  have : IsDomain S := h.injective.isDomain j
  have hnormal : IsNormalRing S := fun P _ ↦ ⟨inferInstance, h.isIntegrallyClosed P⟩
  have : IsDomain (Localization.AtPrime q) := (hnormal.of_etale (S := A) q).1
  obtain ⟨n, hn, rfl⟩ := hb.resolve_left (node_parameter_ne_zero q hx hy)
  obtain ⟨R, _, _, _, hfin, hfaith⟩ := exists_regular_cover_of_pow hπ hn q hx hy
  have hd := one_lt_height_of_etale_finite (S := S) q (by rw [hq]; exact ht) R
  let v : S →+* W := ((algebraMap M C).comp j).codRestrict W.toSubring hw
  have hv : Function.Injective v := fun _ _ he =>
    h.injective ((algebraMap M C).injective (congrArg Subtype.val he))
  have hqv : q.under S = (maximalIdeal W).comap v := by
    rw [hq]
    ext s
    exact (hp' s).symm.trans (W.coe_mem_nonunits_iff (a := v s))
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed M
  obtain ⟨_, _, u, _, hu⟩ := lift_to_finite_cover W v hv q hqv R
  have hu' (s : S) : (u (algebraMap S R s) : C) = algebraMap M C (j s) :=
    congrArg Subtype.val (hu s)
  have : IsDomain R := IsRegularLocalRing.isDomain R
  let f := W.subtype.comp u
  have hf : Function.Injective f := by
    apply injective_of_quasiFinite_lift (S := S)
    rw [show f.comp (algebraMap S R) = (algebraMap M C).comp j from RingHom.ext hu']
    exact (algebraMap M C).injective.comp h.injective
  obtain ⟨L, B, hfrac, e, he⟩ :=
    exists_subfield_of_chart j h.exists_div f hf hu'
  obtain ⟨hreg, a, hqf, hdim, hj, hBW, hloc⟩ :=
    transport_local_chart j W u hu' hd L B e he
  exact ⟨L, finite_of_quasiFinite_chart j L B hj, B, hreg, hfrac, a,
    Or.inr ⟨hqf, hdim⟩, hj, hBW, hloc⟩

end SectionConjecture.Standard.SturdyModel

namespace SectionConjecture.Standard

/-- Find a regular local chart dominated by W with no extra vertical divisors. -/
theorem SturdyModel.exists_regular_inertia_chart
    {K M C : Type} [Field K] [CharZero K] [Field M] [Algebra K M] [Field C]
    [Algebra M C] [IsAlgClosure M C] {O : ValuationSubring K}
    (X : SturdyModel K M O) (W : ValuationSubring C)
    (hW : (W.comap (algebraMap M C)).comap (algebraMap K M) = O) :
    ∃ (L : IntermediateField M C) (_ : FiniteDimensional M L) (B : Subring L)
      (_ : IsRegularLocalRing B)
      (_ : IsFractionRing B L),
      (∀ b : B, algebraMap L C b.val ∈ W) ∧
      (∀ b : B, algebraMap L C b.val ∈ W.nonunits ↔ b ∈ IsLocalRing.maximalIdeal B) ∧
      ∀ (P : Ideal B), P.IsPrime → P.height = 1 →
        ∀ V : ValuationSubring C, (∀ b : B, algebraMap L C b.val ∈ V) →
          (∀ b : B, algebraMap L C b.val ∈ V.nonunits ↔ b ∈ P) →
          ((V.comap (algebraMap M C)).comap (algebraMap K M) = ⊤ ∧
            V.comap (algebraMap M C) ≠ ⊤) ∨
          V.comap (algebraMap M C) ∈ X.through (W.comap (algebraMap M C)) := by
  obtain ⟨S, _, _, ι, j, p, _, h, hw, hp⟩ := X.exists_dominated_chart _ hW
  obtain ⟨L, hd, B, hreg, hfrac, a, hB, hj, hBW, hloc⟩ :=
    SturdyModel.exists_regular_over_chart h p W hW hw hp
  exact ⟨L, hd, B, hreg, hfrac, hBW, hloc,
    SturdyModel.inertia_chart_cases h L B p hB hj W hBW hloc⟩

end SectionConjecture.Standard
