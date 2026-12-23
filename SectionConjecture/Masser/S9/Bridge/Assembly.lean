import SectionConjecture.Masser.S9.Bridge.Model
import SectionConjecture.Masser.S9.Bridge.Laws

/-!
# S9a, M6–M7: the embedded abelian variety

* The group law on complex points: `x + y` is `μ ∘ (x, y)` and `-x` is `ι ∘ x`
  (`val_add`, `val_neg`), so the addition and negation laws come from `exists_law` on
  `A ×_F A` (Segre family, closed by `isClosedImmersion_pair`) and on `A`.
* `φ : A(F̄) → A(ℂ)` along `F̄ → ℂ`; it is injective, its image is the set of points with
  algebraic coordinates (`Rep.exists_lift_iff` over `F̄`), heights agree
  (`Arith.projectiveHeight_map`), and the ratios at a `K`-point lie in the image of `K`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence
open SectionConjecture MvPolynomial MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace SectionConjecture.Masser.Bridge

/-! ## Generalities -/

section General

variable {σ : Type}

theorem ps_mk_eq_of_eq_smul {v w : σ → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) {c : ℂ}
    (h : v = c • w) : PS.mk v hv = PS.mk w hw := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hv (by rw [h, zero_smul])
  exact (PS.mk_eq_mk_iff hv hw).mpr ⟨Units.mk0 c hc, h.symm⟩

theorem isWeightedHomogeneous_map {τ M : Type} [AddCommMonoid M] {R S : Type} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) {w : τ → M} {P : MvPolynomial τ R} {m : M}
    (h : P.IsWeightedHomogeneous w m) : (map f P).IsWeightedHomogeneous w m := fun d hd =>
  h fun h0 => hd (by rw [coeff_map, h0, map_zero])

/-- Projective heights of proportional algebraic tuples agree. -/
theorem projectiveHeight_eq_of_smul {κ : Type} [Finite κ] {v w : κ → ℂ} (c : ℂˣ)
    (h : v = (c : ℂ) • w) (hv : ∀ i, IsAlgebraic ℚ (v i)) (hw : ∀ i, IsAlgebraic ℚ (w i)) :
    Arith.projectiveHeight v = Arith.projectiveHeight w := by
  refine le_antisymm ?_ ?_
  · rw [h]
    exact Standard.projectiveHeight_mul_le_of_isAlgebraic _ _ hw
  · have : w = fun i => (↑c⁻¹ : ℂ) * v i := by
      funext i
      rw [h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact Standard.projectiveHeight_mul_le_of_isAlgebraic _ _ hv

/-- Injectivity of base change of points along an injective map of fields. -/
theorem pt_map_injective {X : Scheme.{0}} {K K' : Type} [Field K] [Field K'] (g : K →+* K')
    {x x' : X.pt K} (h : x.map g = x'.map g) : x = x' := by
  have : IsLocalHom g := ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at ha⟩
  have hs : x'.support = x.support := by
    rw [← x.support_map g, h, x'.support_map g]
  refine Scheme.pt.eq_of_evalOs' x x' x.support rfl hs ?_
  have e1 := Scheme.pt.evalOs'_map x g x.support rfl (x.support_map g)
  have e2 := Scheme.pt.evalOs'_map x' g x.support hs (by rw [x'.support_map g, hs])
  have e3 : (x.map g).evalOs' x.support (x.support_map g) =
      (x'.map g).evalOs' x.support (by rw [x'.support_map g, hs]) := by
    congr 1
  ext a
  apply g.injective
  exact (RingHom.congr_fun e1 a).symm.trans ((RingHom.congr_fun e3 a).trans
    (RingHom.congr_fun e2 a))

end General

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

local notation "F̄" => algebraicClosure F ℂ_[p]

variable [FiniteDimensional ℚ F] {A : AbVar F} {σ : Type} {L : A.sch.left.Line}
  {s : σ → A.sch.left.Raw}

/-! ## Algebraicity -/

theorem isAlgebraic_φ₀ (a : F) : IsAlgebraic ℚ (φ₀ F a) :=
  (Algebra.IsAlgebraic.isAlgebraic a).algHom (φ₀ F).toRatAlgHom

theorem isAlgebraic_embed (a : F̄) : IsAlgebraic ℚ (embed F a) :=
  (Algebra.IsAlgebraic.isAlgebraic a).algHom (embed F).toRatAlgHom

theorem mem_range_embed {a : ℂ} (ha : IsAlgebraic ℚ a) : a ∈ (embed F).range := by
  have : IsAlgClosed F̄ := IsAlgClosure.isAlgClosed F
  have hi : IsIntegral ℚ a := ha.isIntegral
  set f := (minpoly ℚ a).map (algebraMap ℚ F̄)
  have hf0 : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hi)
  refine (IsAlgClosed.splits f).mem_range_of_isRoot hf0 ?_
  rw [Polynomial.map_map, Subsingleton.elim ((embed F).comp (algebraMap ℚ F̄)) (algebraMap ℚ ℂ),
    Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]

/-! ## The group law on complex points -/

/-- A complex point as a morphism over `F`. -/
def toOver (x : CPt A) : Over.mk (s₀ F).hom ⟶ A.sch :=
  (AGp.evalOverRaw A.sch (s₀ F)).symm x

theorem pv_add (x y : CPt A) :
    pv (x + y) = ⟨(lift (toOver x) (toOver y)).left ≫ (MonObj.mul : A.sch ⊗ A.sch ⟶ _).left⟩ :=
  rfl

theorem pv_neg (x : CPt A) : pv (-x) = (GrpObj.inv : A.sch ⟶ A.sch).left.pt (pv x) :=
  rfl

/-- Two complex points as a complex point of `A ×_F A`. -/
def pair (x y : CPt A) : (pullback A.sch.hom A.sch.hom).pt ℂ :=
  ⟨(lift (toOver x) (toOver y)).left⟩

theorem fst_pt_pair (x y : CPt A) :
    (pullback.fst A.sch.hom A.sch.hom).pt (pair x y) = pv x := by
  refine Scheme.pt.ext ?_
  change (lift (toOver x) (toOver y) ≫ fst A.sch A.sch).left = (pv x).hom
  rw [lift_fst]
  rfl

theorem snd_pt_pair (x y : CPt A) :
    (pullback.snd A.sch.hom A.sch.hom).pt (pair x y) = pv y := by
  refine Scheme.pt.ext ?_
  change (lift (toOver x) (toOver y) ≫ snd A.sch A.sch).left = (pv y).hom
  rw [lift_snd]
  rfl

theorem hom_pt_pair (x y : CPt A) :
    (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom).pt (pair x y) = s₀ F :=
  Scheme.pt.ext (Over.w (lift (toOver x) (toOver y)))

/-! ## The addition law -/

scoped instance : CompactSpace (pullback A.sch.hom A.sch.hom : Scheme.{0}) :=
  (quasiCompact_iff_compactSpace (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom)).mp
    inferInstance

scoped instance : QuasiSeparatedSpace (pullback A.sch.hom A.sch.hom : Scheme.{0}) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom)

scoped instance : CompactSpace A.sch.left :=
  (quasiCompact_iff_compactSpace A.sch.hom).mp inferInstance

scoped instance : QuasiSeparatedSpace A.sch.left :=
  quasiSeparatedSpace_of_quasiSeparated A.sch.hom

set_option backward.isDefEq.respectTransparency.types false in
theorem isClosedImmersion_prod_map_segre (S : Scheme.{0}) (σ τ : Type) [Finite σ] [Finite τ] :
    IsClosedImmersion (prod.map (𝟙 S) (PSpace.segre σ τ)) :=
  MorphismProperty.prod_map_mem (@IsClosedImmersion : MorphismProperty Scheme)
    (by infer_instance) (by infer_instance)

omit [FiniteDimensional ℚ F] in
/-- The Segre family of `L ⊠ L` on `A ×_F A`. -/
theorem generates_segre (hs : L.Generates s) :
    (((pullback.fst A.sch.hom A.sch.hom).lineMap L) *
      (pullback.snd A.sch.hom A.sch.hom).lineMap L).Generates
      (fun ij : σ × σ => (pullback.fst A.sch.hom A.sch.hom).rawMap (s ij.1) *
        (pullback.snd A.sch.hom A.sch.hom).rawMap (s ij.2)) :=
  (hs.pull _).mul (hs.pull _)

omit [FiniteDimensional ℚ F] in
theorem isClosedImmersion_segre [Finite σ] (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    IsClosedImmersion (prod.lift (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom)
      (generates_segre hs).hom) := by
  have hhom : (generates_segre hs).hom =
      prod.lift (pullback.fst A.sch.hom A.sch.hom ≫ hs.hom)
        (pullback.snd A.sch.hom A.sch.hom ≫ hs.hom) ≫ PSpace.segre σ σ := by
    rw [← LineBundle.Generates.pull_hom, ← LineBundle.Generates.pull_hom]
    exact ((generates_segre hs).hom_eq_iff _).mpr
      ((hs.pull _).hasCoords.segre (hs.pull _).hasCoords)
  have := isClosedImmersion_pair A.sch.hom hs.hom
  have := isClosedImmersion_prod_map_segre (Sp F) σ σ
  have e : prod.lift (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom) (generates_segre hs).hom =
      prod.lift (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom)
        (prod.lift (pullback.fst A.sch.hom A.sch.hom ≫ hs.hom)
          (pullback.snd A.sch.hom A.sch.hom ≫ hs.hom)) ≫
        prod.map (𝟙 _) (PSpace.segre σ σ) := by
    rw [hhom]
    apply prod.hom_ext
    · simp only [prod.lift_fst, Category.assoc, prod.map_fst, Category.comp_id]
    · simp only [prod.lift_snd, Category.assoc, prod.map_snd, prod.lift_snd_assoc]
  rw [e]
  infer_instance

theorem eval_pair_segre (x y : CPt A) (ij : σ × σ) :
    (pair x y).eval ((pullback.fst A.sch.hom A.sch.hom).rawMap (s ij.1) *
      (pullback.snd A.sch.hom A.sch.hom).rawMap (s ij.2)) =
      (pv x).eval (s ij.1) * (pv y).eval (s ij.2) := by
  rw [map_mul, ← Scheme.pt.eval_pt, ← Scheme.pt.eval_pt, fst_pt_pair, snd_pt_pair]

theorem exists_addLaw [Finite σ] (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    IsLocalLaw (fun a => IsAlgebraic ℚ a) (embedPt hs) (embedPt hs)
      fun x y => embedPt hs (x + y) := by
  have := isClosedImmersion_segre hs hi
  obtain ⟨J, _, d, G, hG, hlaw⟩ := exists_law (generates_segre hs)
    (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom)
    (hs.pull (MonObj.mul : A.sch ⊗ A.sch ⟶ A.sch).left)
  set E : J → σ → MvPolynomial (σ ⊕ σ) ℂ := fun j k => map (φ₀ F) (bind₁ seg (G j k))
  have hE : ∀ j k, (E j k).IsWeightedHomogeneous biw (d, d) := fun j k =>
    isWeightedHomogeneous_map _ (isWeightedHomogeneous_bind₁_seg (hG j k))
  have key : ∀ x y : CPt A, ∃ c : ℂ, c ≠ 0 ∧ ∀ j k,
      eval (Sum.elim (embedPt hs x).rep (embedPt hs y).rep) (E j k) =
        c * (pair x y).eval ((pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom).polyRaw
          (fun ij : σ × σ => (pullback.fst A.sch.hom A.sch.hom).rawMap (s ij.1) *
            (pullback.snd A.sch.hom A.sch.hom).rawMap (s ij.2)) (G j k)) := by
    intro x y
    obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (v := fun i => (pv x).eval (s i))
      (x := embedPt hs x) rfl
    obtain ⟨b, hb⟩ := PS.exists_rep_eq_smul (v := fun i => (pv y).eval (s i))
      (x := embedPt hs y) rfl
    refine ⟨(a : ℂ) ^ d * (b : ℂ) ^ d,
      mul_ne_zero (pow_ne_zero _ a.ne_zero) (pow_ne_zero _ b.ne_zero), fun j k => ?_⟩
    rw [ha, hb, Units.smul_def, Units.smul_def, eval_sumElim_smul (hE j k), eval_bind₁_seg,
      Scheme.pt.eval_polyRaw, hom_pt_pair, Sp.toRingHom_pt]
    congr 1
    congr 1
    funext ij
    exact (eval_pair_segre x y ij).symm
  have hsum : ∀ x y : CPt A, (fun k => (pair x y).eval
      ((MonObj.mul : A.sch ⊗ A.sch ⟶ A.sch).left.rawMap (s k))) =
      fun k => (pv (x + y)).eval (s k) := fun x y => by
    funext k
    rw [← Scheme.pt.eval_pt]
    rfl
  refine ⟨J, inferInstance, d, d, E, fun j k m => ?_, hE, fun x y => ?_, fun x y j h => ?_⟩
  · rw [coeff_map]
    exact isAlgebraic_φ₀ _
  · obtain ⟨c, hc, hk⟩ := key x y
    obtain ⟨j, hj⟩ := (hlaw (pair x y)).1
    refine ⟨j, fun h0 => hj (funext fun k => ?_)⟩
    have := congrFun h0 k
    rw [hk] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  · obtain ⟨c, hc, hk⟩ := key x y
    obtain ⟨α, hα⟩ := (hlaw (pair x y)).2 j
    rw [hsum] at hα
    refine ps_mk_eq_of_eq_smul h (coords_ne_zero hs (pv (x + y))) (c := c * α) ?_
    funext k
    have e := congrFun hα k
    simp only [Pi.smul_apply, smul_eq_mul] at e ⊢
    rw [hk, e, mul_assoc]

/-! ## The negation law -/

theorem exists_negLaw [Finite σ] (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    ∃ d, IsLocalMap (fun a => IsAlgebraic ℚ a) d (embedPt hs) (embedPt hs)
      fun x : CPt A => -x := by
  have := hi
  obtain ⟨J, _, d, G, hG, hlaw⟩ := exists_law hs A.sch.hom
    (hs.pull (GrpObj.inv : A.sch ⟶ A.sch).left)
  set E : J → σ → MvPolynomial σ ℂ := fun j k => map (φ₀ F) (G j k)
  have key : ∀ x : CPt A, ∃ c : ℂ, c ≠ 0 ∧ ∀ j k,
      eval (embedPt hs x).rep (E j k) = c * (pv x).eval (A.sch.hom.polyRaw s (G j k)) := by
    intro x
    obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (v := fun i => (pv x).eval (s i))
      (x := embedPt hs x) rfl
    refine ⟨(a : ℂ) ^ d, pow_ne_zero _ a.ne_zero, fun j k => ?_⟩
    rw [ha, Units.smul_def, eval_smul_of_isHomogeneous ((hG j k).map _), MvPolynomial.eval_map,
      Scheme.pt.eval_polyRaw, pv_property, Sp.toRingHom_pt]
    rfl
  have hneg : ∀ x : CPt A, (fun k => (pv x).eval
      ((GrpObj.inv : A.sch ⟶ A.sch).left.rawMap (s k))) = fun k => (pv (-x)).eval (s k) :=
    fun x => by
      funext k
      rw [← Scheme.pt.eval_pt, pv_neg]
  refine ⟨d, J, inferInstance, E, fun j k m => ?_, fun j k => (hG j k).map _, fun x => ?_,
    fun x j h => ?_⟩
  · rw [coeff_map]
    exact isAlgebraic_φ₀ _
  · obtain ⟨c, hc, hk⟩ := key x
    obtain ⟨j, hj⟩ := (hlaw (pv x)).1
    refine ⟨j, fun h0 => hj (funext fun k => ?_)⟩
    have := congrFun h0 k
    rw [hk] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  · obtain ⟨c, hc, hk⟩ := key x
    obtain ⟨α, hα⟩ := (hlaw (pv x)).2 j
    rw [hneg] at hα
    refine ps_mk_eq_of_eq_smul h (coords_ne_zero hs (pv (-x))) (c := c * α) ?_
    funext k
    have e := congrFun hα k
    simp only [Pi.smul_apply, smul_eq_mul] at e ⊢
    rw [hk, e, mul_assoc]

/-! ## Points over `F̄` -/

/-- `Spec ℂ → Spec F̄` over `F`. -/
noncomputable def baseOver : Over.mk (s₀ F).hom ⟶ spec F F̄ :=
  Over.homMk (Sp.map (embed F)) (by
    change Sp.map (embed F) ≫ Sp.map (algebraMap F F̄) = Sp.map (φ₀ F)
    rw [← Sp.map_comp])

/-- The map `A(F̄) → A(ℂ)`. -/
noncomputable def toC : A.Point F̄ →+ CPt A where
  toFun y := AGp.evalOverRaw A.sch (s₀ F) (baseOver ≫ Additive.toMul y)
  map_zero' := by
    change AGp.evalOverRaw A.sch (s₀ F) (baseOver ≫ 1) = AGp.evalOverRaw A.sch (s₀ F) 1
    rw [MonObj.comp_one]
  map_add' y z := by
    change AGp.evalOverRaw A.sch (s₀ F) (baseOver ≫ (Additive.toMul y * Additive.toMul z)) =
      AGp.evalOverRaw A.sch (s₀ F) ((baseOver ≫ Additive.toMul y) *
        (baseOver ≫ Additive.toMul z))
    rw [MonObj.comp_mul]

theorem pv_toC (y : A.Point F̄) : pv (toC y) = (AV.schemePt y).map (embed F) := rfl

theorem isLocalHom_embed : IsLocalHom (embed F) :=
  ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩

theorem eval_toC (y : A.Point F̄) (r : A.sch.left.Raw) :
    (pv (toC y)).eval r = embed F ((AV.schemePt y).eval r) := by
  have := isLocalHom_embed (F := F)
  rw [pv_toC]
  exact (AV.schemePt y).eval_map (embed F) r

theorem toC_injective : Function.Injective (toC (A := A)) := by
  intro y z h
  have h' : (AV.schemePt y).map (embed F) = (AV.schemePt z).map (embed F) := by
    rw [← pv_toC, ← pv_toC, h]
  have e := pt_map_injective (embed F) h'
  apply Additive.toMul.injective
  exact Over.OverMorphism.ext (congrArg Scheme.pt.hom e)

theorem coords_toC (y : A.Point F̄) :
    (fun i => (pv (toC y)).eval (s i)) = fun i => embed F ((AV.schemePt y).eval (s i)) := by
  funext i
  exact eval_toC y (s i)

theorem isAlgPt_embedPt_toC (hs : L.Generates s) (y : A.Point F̄) :
    PS.IsAlgPt (embedPt hs (toC y)) :=
  ⟨_, coords_ne_zero hs (pv (toC y)), fun i => by rw [eval_toC]; exact isAlgebraic_embed _,
    rfl⟩

theorem exists_toC_of_isAlgPt [Finite σ] (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) {P : CPt A}
    (hP : PS.IsAlgPt (embedPt hs P)) : ∃ y, toC y = P := by
  classical
  obtain ⟨v, hv, halg, hvP⟩ := hP
  choose v' hv' using fun i => mem_range_embed (F := F) (halg i)
  have hv'0 : v' ≠ 0 := fun h0 => hv (funext fun i => by rw [← hv' i, h0, Pi.zero_apply,
    map_zero, Pi.zero_apply])
  obtain ⟨i, hi'⟩ := Function.ne_iff.mp hv'0
  have hu : PSpace.Unimod v' := PSpace.unimod_of_isUnit (isUnit_iff_ne_zero.mpr hi')
  have hmem : embedPt hs P ∈ PS.zeroLocus (eqns hs) := by
    rw [← range_embedPt hs hi]
    exact ⟨P, rfl⟩
  obtain ⟨z, hz, hzy⟩ := (PSpace.Rep.exists_lift_iff A.sch.hom hs.hom
    (Sp.pt (algebraMap F F̄)) (PSpace.rep_ofVec _ hu)).mpr fun q hq => by
      apply (embed F).injective
      rw [Sp.toRingHom_pt, coe_eval₂Hom, eval₂_comp_left, map_zero]
      have hq' := hmem _ ⟨q, hq, rfl⟩
      obtain ⟨n, hn⟩ := hq.1
      rw [← hvP, PS.eval_rep_eq_zero_iff (hn.map _) rfl, MvPolynomial.eval_map] at hq'
      convert hq' using 2
      funext i
      exact hv' i
  let y : A.Point F̄ := Additive.ofMul (Over.homMk z.hom (congrArg Scheme.pt.hom hz) :
    spec F F̄ ⟶ A.sch)
  refine ⟨y, embedPt_injective hs hi ?_⟩
  have hz' := hs.hasCoords.rep z
  rw [hzy] at hz'
  obtain ⟨u, hu⟩ := (PSpace.rep_ofVec _ hu).exists_unit_smul hz'
  rw [← hvP]
  refine ps_mk_eq_of_eq_smul _ _ (c := embed F u) ?_
  funext i
  rw [eval_toC, Pi.smul_apply, smul_eq_mul, ← hv' i]
  change embed F (z.eval (s i)) = _
  rw [← congrFun hu i, Pi.smul_apply, Units.smul_def, smul_eq_mul, map_mul]

end SectionConjecture.Masser.Bridge

end
