import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.Standard.EndomorphismRing
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.Filtration
import OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothComponents

/-!
# Endomorphisms of an abelian variety act faithfully on its Tate modules

This proves `LogBound.FixedField.IntegralEndomorphisms`, the input
`ClassicalInputs.logarithm.integral` used for Proposition 11.1. The countable
model in `EndomorphismRing` gives finite generation. Descent along multiplication
and Krull intersection give faithfulness at every prime.
-/

namespace SectionConjecture.Standard

open SAV TauCeti CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open LogBound
open scoped MonObj CategoryTheory.Obj

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosed K]
  {A : AbVar F}

/-- Equality on geometric points detects maps out of a reduced variety.
Every closed point has residue field finite over the base, hence admits a lift to K. -/
private theorem hom_ext_geometric {X Y : Scheme} (s : X ⟶ Spec (.of F))
    [LocallyOfFiniteType s] [AlgebraicGeometry.IsReduced X]
    (t : Y ⟶ Spec (.of F)) [IsSeparated t] (u v : X ⟶ Y)
    (hu : u ≫ t = s) (hv : v ≫ t = s)
    (he : ∀ x : Spec (.of K) ⟶ X,
      x ≫ s = (spec F K).hom → x ≫ u = x ≫ v) : u = v := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  refine ext_of_fromSpecResidueField_eq u v t (closedPoints X)
    (dense_iff_closure_eq.mpr closure_closedPoints) ?_ (hu.trans hv.symm)
  intro x hx
  have hx' : IsClosed {x} := hx
  let a := Spec.preimage (X.fromSpecResidueField x ≫ s)
  let : Algebra F (X.residueField x) := a.hom.toAlgebra
  have hfin : IsFinite (X.fromSpecResidueField x ≫ s) := by
    rw [isClosed_singleton_iff_isClosedImmersion] at hx'
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  have hi : Algebra.IsIntegral F (X.residueField x) := by
    rw [Algebra.isIntegral_def]
    change a.hom.IsIntegral
    rw [← IsIntegralHom.SpecMap_iff]
    simp only [a, Spec.map_preimage]
    infer_instance
  let e : (X.residueField x) →ₐ[F] K := IsAlgClosed.lift
  let j := Spec.map (CommRingCat.ofHom e.toRingHom)
  have hj : j ≫ X.fromSpecResidueField x ≫ s = (spec F K).hom := by
    rw [← Spec.map_preimage (X.fromSpecResidueField x ≫ s), ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext e.comp_algebraMap)
  rw [← cancel_epi j, ← Category.assoc, ← Category.assoc]
  exact he _ (by rw [Category.assoc]; exact hj)

/-- A represented homomorphism killing the n-torsion descends along multiplication by n.
The kernel pair is smooth, so equality on geometric points suffices for descent. -/
private theorem desc_times {n : ℕ} (hn : 0 < n) {f : AddMonoid.End (A.Point K)}
    (g : A.sch ⟶ A.sch) (hg : ∀ x, Additive.toMul (f x) = Additive.toMul x ≫ g)
    (hf : ∀ x, n • x = 0 → f x = 0) :
    ∃ d : A.sch ⟶ A.sch, A.times n ≫ d = g := by
  let m := (A.times n).left
  have : Etale m := A.times_etale hn
  have : Surjective m := A.times_surj hn
  have : IsProper m := A.times_proper n
  have : Smooth A.sch.hom := AbVar.smooth A
  let a := pullback.fst m m
  let b := pullback.snd m m
  have hab : a ≫ m = b ≫ m := pullback.condition
  have hw : b ≫ A.sch.hom = a ≫ A.sch.hom := by
    have hm : m ≫ A.sch.hom = A.sch.hom := (A.times n).w
    rw [← hm, ← Category.assoc, ← Category.assoc, hab]
  have : AlgebraicGeometry.IsReduced (pullback m m) :=
    OAI.ArithmeticGeometry.Models.SpreadingOut.SmoothComponents.Construction.smooth_scheme_reduced
      (a ≫ A.sch.hom)
  have he : a ≫ g.left = b ≫ g.left := by
    refine hom_ext_geometric (K := K) (a ≫ A.sch.hom) A.sch.hom _ _
      (by rw [Category.assoc, g.w]) (by rw [Category.assoc, g.w, hw]) ?_
    intro x hx
    let u : A.Point K := Additive.ofMul (Over.homMk (x ≫ a) (by rw [Category.assoc, hx]))
    let v : A.Point K := Additive.ofMul (Over.homMk (x ≫ b) (by rw [Category.assoc, hw, hx]))
    have h : n • u = n • v := by
      apply Additive.toMul.injective
      change Additive.toMul u ^ n = Additive.toMul v ^ n
      rw [← A.comp_times, ← A.comp_times]
      apply Over.OverMorphism.ext
      change (x ≫ a) ≫ m = (x ≫ b) ≫ m
      rw [Category.assoc, Category.assoc, hab]
    have huv := hf (u - v) (by rw [smul_sub, h, sub_self])
    rw [map_sub, sub_eq_zero] at huv
    have h' := (hg u).symm.trans ((congrArg Additive.toMul huv).trans (hg v))
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg Over.Hom.left h'
  have hc : ∀ {Z : Scheme} (r s : Z ⟶ A.sch.left), r ≫ m = s ≫ m →
      r ≫ g.left = s ≫ g.left := by
    intro Z r s hrs
    simpa only [a, b, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
      congrArg (pullback.lift r s hrs ≫ ·) he
  let d := EffectiveEpi.desc m g.left hc
  have hd : m ≫ d = g.left := EffectiveEpi.fac m g.left hc
  refine ⟨Over.homMk d ?_, Over.OverMorphism.ext hd⟩
  rw [← cancel_epi m, ← Category.assoc, hd, g.w]
  exact (A.times n).w.symm

/-- Divisibility in the integral endomorphism ring, from killing a torsion level
in Proposition 11.1 (`prop:kummer2`). -/
private theorem mem_smul_of_kills {n : ℕ} (hn : 0 < n) (f : Projection.ring A K)
    (hf : ∀ x : A.Point K, n • x = 0 → f.val x = 0) :
    ∃ d : Projection.ring A K, n • d = f := by
  obtain ⟨g, hg⟩ := f.property
  obtain ⟨d, hd⟩ := desc_times (A := A) hn g hg hf
  let q : A.Point K → A.Point K := fun x => Additive.ofMul (Additive.toMul x ≫ d)
  have he (x : A.Point K) : q (n • x) = f.val x := by
    apply Additive.toMul.injective
    refine Eq.trans ?_ (hg x).symm
    rw [← hd, ← Category.assoc, A.comp_times]
    rfl
  have hs := PowAPI.surj A K hn
  let u : AddMonoid.End (A.Point K) := {
    toFun := q
    map_zero' := by simpa using he 0
    map_add' := by
      intro x y
      obtain ⟨x, rfl⟩ := hs x
      obtain ⟨y, rfl⟩ := hs y
      rw [← smul_add, he, he, he, map_add] }
  refine ⟨⟨u, d, fun _ => rfl⟩, Subtype.ext ?_⟩
  apply AddMonoidHom.ext
  intro x
  change n • u x = f.val x
  rw [← map_nsmul]
  exact he x

/-- An endomorphism vanishing on the Tate module kills each finite level
because multiplication is surjective on geometric points. -/
private theorem kills_torsion {ℓ : ℕ} [Fact ℓ.Prime] {f : AddMonoid.End (A.Point K)}
    (hf : TateModule.mapLinearMap (p := ℓ) f = 0)
    (n : ℕ) (x : A.Point K) (hx : (ℓ ^ n : ℕ) • x = 0) : f x = 0 := by
  obtain ⟨r, hr⟩ := AV.tate_card A K ℓ
  obtain ⟨t, ht⟩ := TateModule.proj_surjective
    (TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : ℓ.Prime).ne_zero hr) n
    ⟨x, AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
  rw [← show (TateModule.proj n t).val = x from congrArg Subtype.val ht]
  exact congrArg (fun z => (TateModule.proj n z).val) (DFunLike.congr_fun hf t)

/-- The integral endomorphisms have no nonzero additive torsion. -/
private theorem eq_zero_of_zsmul {f : Projection.ring A K} {z : ℤ}
    (hz : z ≠ 0) (h : z • f = 0) : f = 0 := by
  have hn := natAbs_nsmul_eq_zero.mpr h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y, rfl⟩ := PowAPI.surj A K (Int.natAbs_pos.mpr hz) x
  change f.val (z.natAbs • y) = 0
  rw [map_nsmul]
  exact congrArg (fun q : Projection.ring A K => q.val y) hn

/-- Faithfulness on the Tate module in Proposition 11.1 (`prop:kummer2`).
Killing all finite layers implies divisibility by all powers of ℓ in the
integral endomorphism ring. Krull intersection then gives vanishing. -/
theorem eq_zero_of_tate [Module.Finite ℤ (Projection.ring A K)] {ℓ : ℕ} [Fact ℓ.Prime]
    (f : AddMonoid.End (A.Point K)) (hf : AV.Represented f)
    (ht : TateModule.mapLinearMap (p := ℓ) f = 0) : f = 0 := by
  let I : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  let u : Projection.ring A K := ⟨f, hf⟩
  have hl : (ℓ : ℤ) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hall : u ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule ℤ (Projection.ring A K)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨v, hv⟩ := mem_smul_of_kills (pow_pos (Fact.out : ℓ.Prime).pos n) u
      (kills_torsion ht n)
    rw [← hv, ← natCast_zsmul, Nat.cast_pow]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hl n) Submodule.mem_top
  obtain ⟨z, hz⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I u).mp hall
  have hne : (z : ℤ) - 1 ≠ 0 := by
    intro h
    have hone : (1 : ℤ) ∈ I := (sub_eq_zero.mp h) ▸ z.property
    have hp : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using
      (Fact.out : ℓ.Prime))
    exact hp.not_isUnit (Ideal.span_singleton_eq_top.mp (I.eq_top_iff_one.mpr hone))
  have hu : u = 0 := eq_zero_of_zsmul hne (by rw [sub_smul, hz, one_smul, sub_self])
  exact congrArg Subtype.val hu

private theorem hom_ext_points (g h : A.sch ⟶ A.sch)
    (he : ∀ x : A.Point K, Additive.toMul x ≫ g = Additive.toMul x ≫ h) : g = h := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  apply Over.OverMorphism.ext
  refine hom_ext_geometric (K := K) A.sch.hom A.sch.hom _ _ g.w h.w ?_
  intro x hx
  exact congrArg Over.Hom.left (he (Additive.ofMul (Over.homMk x hx)))

/-- Finite generation for the represented endomorphisms in Proposition 11.1
(`prop:kummer2`). Their representing morphisms are uniquely determined by the
geometric points. Base change takes them injectively into the finite span of
geometric group endomorphisms. -/
theorem finite_endomorphisms (A : AbVar F) (K : Type) [Field K] [Algebra F K] [IsAlgClosed K] :
    Module.Finite ℤ (Projection.ring A K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let T := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F K)))
  let X := T.obj A.sch
  let : GrpObj X := inferInstanceAs (GrpObj (T.obj A.sch))
  have : IsCommMonObj X := inferInstanceAs (IsCommMonObj (T.obj A.sch))
  have : Smooth A.sch.hom := AbVar.smooth A
  have : Smooth X.hom := inferInstanceAs (Smooth (pullback.snd A.sch.hom (spec F K).hom))
  have : IsProper X.hom := inferInstanceAs (IsProper (pullback.snd A.sch.hom (spec F K).hom))
  have : GeometricallyConnected X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.sch.hom (spec F K).hom))
  obtain ⟨U, hU, hmem⟩ := IntegralEnd.exists_finite_span (K := K) X
  have := Module.Finite.of_fg hU
  choose r hr using fun f : Projection.ring A K => (show AV.Represented f.val from f.property)
  have hzero (f : Projection.ring A K) : (1 : A.sch ⟶ A.sch) ≫ r f = 1 := by
    apply hom_ext_points (K := K)
    intro x
    rw [← Category.assoc, MonObj.comp_one]
    exact (hr f 0).symm.trans (congrArg Additive.toMul (map_zero f.val))
  have hgrp (f : Projection.ring A K) : IsMonHom (T.map (r f)) := by
    apply OAI.AlgebraicGeometry.Picard.Homomorphisms.GroupRigidity.Construction.pointed_isMonHom
      X X
    have h := congrArg T.map (hzero f)
    rw [T.map_comp, T.map_one] at h
    simpa only [← Category.assoc, MonObj.comp_one, MonObj.one_eq_one] using
      congrArg (η[X] ≫ ·) h
  have hadd (f g : Projection.ring A K) : r (f + g) = r f * r g := by
    apply hom_ext_points (K := K)
    intro x
    rw [MonObj.comp_mul, ← hr, ← hr, ← hr]
    rfl
  let φ : Projection.ring A K →+ U := AddMonoidHom.mk'
    (fun f => ⟨_, hmem _ (hgrp f)⟩) (by
      intro f g
      apply Subtype.ext
      change Additive.ofMul (T.map (r (f + g))) = _
      rw [hadd, T.map_mul]
      rfl)
  apply Module.Finite.of_injective φ.toIntLinearMap
  intro f g h
  have ht : T.map (r f) = T.map (r g) := congrArg (fun u : U => u.val.toMul) h
  have : T.Faithful := by infer_instance
  have he := T.map_injective ht
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  exact (hr f x).trans ((congrArg (Additive.toMul x ≫ ·) he).trans (hr g x).symm)

/-- In characteristic zero, the endomorphisms of an abelian variety form a finitely
generated group and act faithfully on each Tate module (Milne, *Abelian Varieties*,
v1.1, Theorem 9.14, without the statement on cokernels). Used for Proposition 11.1
(`prop:kummer2`). -/
theorem integralEndomorphisms : LogBound.FixedField.IntegralEndomorphisms := by
  intro F K _ _ _ _ _ A
  have h := finite_endomorphisms A K
  exact ⟨h, fun _ _ f => eq_zero_of_tate f⟩

end SectionConjecture.Standard
