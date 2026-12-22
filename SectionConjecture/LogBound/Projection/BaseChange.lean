import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.LogBound.Projection.FieldModel
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Base change of a projector to a larger number field

For Proposition 11.1 (`prop:kummer2`). Let `P` be a projector for `A` and `F'` a number
field in `ℂ_[p]` with `P.F ≤ F'` and `F'` inside the image of `k`. The base change of
`P.A` to `F'` gives a new projector, which keeps the descended endomorphisms and the
rational points of `P`. The number fields of this kind form a filtered system with
colimit `k`, so morphisms of finite presentation over `k` descend to one of them.
-/

open SAV CategoryTheory AlgebraicGeometry Limits
open scoped MonObj

namespace SectionConjecture.LogBound.Projection

noncomputable section

/-! ### Group objects under base change -/

section GrpObj

variable {S T : Scheme} (f : T ⟶ S) (X : Over S) [GrpObj X]

/-- Morphisms into the base change of `X` are morphisms into `X`. -/
def pullbackRepresentableBy :
    (((Over.map f).op ⋙ yonedaGrpObj X) ⋙ forget GrpCat).RepresentableBy
      ((Over.pullback f).obj X) where
  homEquiv := ((Over.mapPullbackAdj f).homEquiv _ _).symm
  homEquiv_comp g h := (Over.mapPullbackAdj f).homEquiv_naturality_left_symm g h

/-- The group law on the base change of a group object. -/
@[instance_reducible] def pullbackGrpObj : GrpObj ((Over.pullback f).obj X) :=
  GrpObj.ofRepresentableBy _ _ (pullbackRepresentableBy f X)

theorem pullbackGrpObj_mul {Y : Over T} (a b : Y ⟶ (Over.pullback f).obj X) :
    letI := pullbackGrpObj f X
    ((Over.mapPullbackAdj f).homEquiv _ _).symm (a * b) =
      ((Over.mapPullbackAdj f).homEquiv _ _).symm a *
        ((Over.mapPullbackAdj f).homEquiv _ _).symm b :=
  letI := pullbackGrpObj f X
  ((yonedaGrpObjIsoOfRepresentableBy _ _ (pullbackRepresentableBy f X)).hom.app
    (Opposite.op Y)).hom.map_mul a b

omit [GrpObj X] in
theorem pullback_homEquiv_symm_left {Y : Over T} (a : Y ⟶ (Over.pullback f).obj X) :
    (((Over.mapPullbackAdj f).homEquiv _ _).symm a).left = a.left ≫ pullback.fst _ _ := by
  simp [Adjunction.homEquiv_counit]

end GrpObj

attribute [local instance] pullbackGrpObj

theorem spec_map_comp_eq {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} {h : R →+* T} (e : g.comp f = h) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom h) := by
  rw [← Spec.map_comp, ← e]
  rfl

open AV Counterexample.Coordinates IntermediateField

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)] {A : AbVar k}

variable (k p) in
/-- The image of `k` in `ℂ_[p]`, as an intermediate field over `ℚ`. -/
def kRange : IntermediateField ℚ ℂ_[p] :=
  (algebraMap k ℂ_[p]).fieldRange.toIntermediateField fun x => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ x

/-- The number fields in `ℂ_[p]` containing `P.F` and contained in the image of `k`. -/
abbrev Stage (P : Projector A p) : Type :=
  {F : IntermediateField ℚ ℂ_[p] // P.F ≤ F ∧ FiniteDimensional ℚ F ∧ F ≤ kRange k p}

namespace Stage

variable {P : Projector A p} (i j : Stage P)

instance : FiniteDimensional ℚ i.1 := i.2.2.1

/-- The embedding of a stage into `k`, inverse to `k → ℂ_[p]`. -/
def incl : i.1 →+* k :=
  (algebraMap k ℂ_[p]).rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((algebraMap i.1 ℂ_[p]).codRestrict (algebraMap k ℂ_[p]).fieldRange fun x => i.2.2.2 x.2)

theorem algebraMap_incl (x : i.1) : algebraMap k ℂ_[p] (i.incl x) = x :=
  RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _

theorem incl_comp {i j : Stage P} (h : i.1 ≤ j.1) :
    j.incl.comp (inclusion h).toRingHom = i.incl :=
  RingHom.ext fun x => (algebraMap k ℂ_[p]).injective (by
    simp only [RingHom.comp_apply, algebraMap_incl]
    rfl)

theorem incl_comp_base : i.incl.comp (inclusion i.2.1).toRingHom = P.incl :=
  RingHom.ext fun x => (algebraMap k ℂ_[p]).injective (by
    simp only [RingHom.comp_apply, algebraMap_incl, P.compatible]
    rfl)

theorem algebraMap_comp_incl : (algebraMap k ℂ_[p]).comp i.incl = algebraMap i.1 ℂ_[p] :=
  RingHom.ext i.algebraMap_incl

/-- The map `Spec F' → Spec P.F`. -/
def base : Spec (.of i.1) ⟶ Spec (.of P.F) :=
  Spec.map (CommRingCat.ofHom (inclusion i.2.1).toRingHom)

/-- The base change of `P.A` to the stage. -/
abbrev abVar : AbVar i.1 where
  sch := (Over.pullback i.base).obj P.A.sch
  proper := by
    change IsProper (pullback.snd _ _)
    infer_instance
  integral := by
    change GeometricallyIntegral (pullback.snd _ _)
    infer_instance
  group := pullbackGrpObj i.base P.A.sch

theorem abVar_hom : i.abVar.sch.hom = pullback.snd P.A.sch.hom i.base := rfl

/-- `spec P.F ℂ_[p]` maps to `spec F' ℂ_[p]` over `P.F`. -/
def specHom : spec P.F ℂ_[p] ⟶ (Over.map i.base).obj (spec i.1 ℂ_[p]) :=
  Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    exact spec_map_comp_eq (RingHom.ext fun _ => rfl))

/-- Geometric points of the base change are geometric points of `P.A`. -/
def down : i.abVar.Point ℂ_[p] →+ P.A.Point ℂ_[p] :=
  AddMonoidHom.mk' (fun y => Additive.ofMul
    (i.specHom ≫ ((Over.mapPullbackAdj i.base).homEquiv _ _).symm (Additive.toMul y)))
    fun a b => by
      change i.specHom ≫ ((Over.mapPullbackAdj i.base).homEquiv _ _).symm
        (Additive.toMul a * Additive.toMul b) = _
      rw [pullbackGrpObj_mul, MonObj.comp_mul]
      rfl

theorem down_left (y : i.abVar.Point ℂ_[p]) :
    (Additive.toMul (i.down y)).left = (Additive.toMul y).left ≫ pullback.fst _ _ := by
  change (i.specHom ≫ _).left = _
  rw [Over.comp_left, pullback_homEquiv_symm_left]
  exact Category.id_comp _

theorem down_injective : Function.Injective i.down := by
  intro a b hab
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [← down_left, ← down_left, hab]
  · exact (Over.w (Additive.toMul a)).trans (Over.w (Additive.toMul b)).symm

/-- Lift a geometric point of `P.A` to the base change. -/
def up (z : P.A.Point ℂ_[p]) : i.abVar.Point ℂ_[p] :=
  Additive.ofMul (Over.homMk (pullback.lift (Additive.toMul z).left
    (Spec.map (CommRingCat.ofHom (algebraMap i.1 ℂ_[p])))
    (by
      rw [Over.w]
      exact (spec_map_comp_eq (f := (inclusion i.2.1).toRingHom)
        (g := algebraMap i.1 ℂ_[p]) (RingHom.ext fun _ => rfl)).symm))
    (pullback.lift_snd _ _ _) : spec i.1 ℂ_[p] ⟶ i.abVar.sch)

theorem down_up (z : P.A.Point ℂ_[p]) : i.down (i.up z) = z := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [down_left]
  exact pullback.lift_fst _ _ _

/-- The new geometric point map. -/
def point : A.Point ℂ_[p] →+ i.abVar.Point ℂ_[p] :=
  AddMonoidHom.mk' (fun x => i.up (P.point x)) fun x y => i.down_injective (by
    simp only [map_add, down_up])

theorem down_point (x : A.Point ℂ_[p]) : i.down (i.point x) = P.point x :=
  i.down_up _

/-- The new comparison morphism. -/
def morphism : A.sch.left ⟶ i.abVar.sch.left :=
  pullback.lift P.morphism (A.sch.hom ≫ Spec.map (CommRingCat.ofHom i.incl)) (by
    rw [P.over, Category.assoc, base, spec_map_comp_eq i.incl_comp_base])

theorem morphism_fst : i.morphism ≫ pullback.fst _ _ = P.morphism :=
  pullback.lift_fst _ _ _

theorem morphism_snd :
    i.morphism ≫ pullback.snd _ _ = A.sch.hom ≫ Spec.map (CommRingCat.ofHom i.incl) :=
  pullback.lift_snd _ _ _

/-- The base change of the projector `P` to the stage. -/
def projector : Projector A p where
  F := i.1
  A := i.abVar
  a := P.a
  dim := by
    let : Algebra P.F i.1 := (inclusion i.2.1).toRingHom.toAlgebra
    rw [← P.dim]
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field
      P.A.sch.hom
  incl := i.incl
  compatible := i.algebraMap_incl
  morphism := i.morphism
  «over» := i.morphism_snd
  point := i.point
  surj y := by
    obtain ⟨x, hx⟩ := P.surj (i.down y)
    exact ⟨x, i.down_injective (by rw [down_point, hx])⟩
  interp v := by
    apply pullback.hom_ext
    · rw [Category.assoc, morphism_fst, ← P.interp, ← down_point, down_left]
    · rw [Category.assoc, morphism_snd, ← Category.assoc, Over.w (Additive.toMul v)]
      refine (Over.w (Additive.toMul (i.point v))).trans ?_
      exact (spec_map_comp_eq i.algebraMap_comp_incl).symm

theorem projector_point : (i.projector).point = i.point := rfl

/-- The base change of a cartesian projector is cartesian. -/
theorem isPullback (h : IsPullback P.morphism A.sch.hom P.A.sch.hom
      (Spec.map (CommRingCat.ofHom P.incl))) :
    IsPullback i.morphism A.sch.hom i.abVar.sch.hom
      (Spec.map (CommRingCat.ofHom i.incl)) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := i.base) ?_ i.morphism_snd
    (IsPullback.of_hasPullback _ _)
  rw [morphism_fst, base, spec_map_comp_eq i.incl_comp_base]
  exact h

end Stage

/-- An additive map on geometric points of `B` given by composition with an endomorphism of
`B`, if it is compatible with a surjection from the points of `A`, lies in `ring B`. -/
theorem exists_ring_of_comp {F : Type} [Field F] [Algebra F ℂ_[p]] {B : AbVar F}
    (π : A.Point ℂ_[p] →+ B.Point ℂ_[p]) (hπ : Function.Surjective π)
    (f : A.Point ℂ_[p] →+ A.Point ℂ_[p]) (u : B.sch ⟶ B.sch)
    (hu : ∀ v, Additive.toMul (π v) ≫ u = Additive.toMul (π (f v))) :
    ∃ g : ring B ℂ_[p], ∀ v, g.val (π v) = π (f v) := by
  let G : B.Point ℂ_[p] → B.Point ℂ_[p] := fun y => Additive.ofMul (Additive.toMul y ≫ u)
  have hG (v : A.Point ℂ_[p]) : G (π v) = π (f v) := congrArg Additive.ofMul (hu v)
  have hadd (a b : B.Point ℂ_[p]) : G (a + b) = G a + G b := by
    obtain ⟨x, rfl⟩ := hπ a
    obtain ⟨y, rfl⟩ := hπ b
    rw [← map_add, hG, hG, hG, map_add, map_add]
  exact ⟨⟨AddMonoidHom.mk' G hadd, u, fun _ => rfl⟩, hG⟩

namespace Stage

variable {P : Projector A p} (i : Stage P)

/-- A descended endomorphism of `P.A` gives one of the base change. -/
theorem exists_matches (f : ring A ℂ_[p]) (g : ring P.A ℂ_[p])
    (hg : ∀ x, g.val (P.point x) = P.point (f.val x)) :
    ∃ g' : ring i.abVar ℂ_[p], ∀ x, g'.val (i.point x) = i.point (f.val x) := by
  obtain ⟨u, hu⟩ := g.property
  let u' : i.abVar.sch ⟶ i.abVar.sch := (Over.pullback i.base).map u
  have key (y : spec i.1 ℂ_[p] ⟶ i.abVar.sch) :
      i.down (Additive.ofMul (y ≫ u')) = g.val (i.down (Additive.ofMul y)) := by
    apply Additive.toMul.injective
    refine Eq.trans ?_ (hu _).symm
    apply Over.OverMorphism.ext
    refine (i.down_left _).trans (Eq.trans ?_ (congrArg (· ≫ u.left) (i.down_left _)).symm)
    simp [u']
    rw [pullback.lift_fst]
  refine exists_ring_of_comp i.point i.projector.surj f.val u' fun v => ?_
  apply Additive.ofMul.injective
  apply i.down_injective
  rw [key]
  exact (congrArg g.val (i.down_point v)).trans ((hg v).trans (i.down_point _).symm)

/-- A point of `P.A` over the stage gives a rational point of the base change. -/
theorem rational_of_hom (y : A.Point ℂ_[p]) (g : Spec (.of i.1) ⟶ P.A.sch.left)
    (hg : g ≫ P.A.sch.hom = i.base)
    (hy : Spec.map (CommRingCat.ofHom (algebraMap i.1 ℂ_[p])) ≫ g =
      (Additive.toMul (P.point y)).left) :
    ∃ z : i.abVar.Point i.1, i.abVar.map (Algebra.ofId i.1 ℂ_[p]) z = i.point y := by
  refine ⟨Additive.ofMul (Over.homMk (pullback.lift g
    (Spec.map (CommRingCat.ofHom (algebraMap i.1 i.1))) ?_) (pullback.lift_snd _ _ _) :
      spec i.1 i.1 ⟶ i.abVar.sch), ?_⟩
  · rw [hg, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact (Category.id_comp _).symm
  apply i.down_injective
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [down_left, down_point, ← hy]
  exact (Category.assoc _ _ _).trans (congrArg _ (pullback.lift_fst _ _ _))

/-- A rational point of `P.A` stays rational on the base change. -/
theorem rational (y : A.Point ℂ_[p])
    (hy : ∃ z : P.A.Point P.F, P.A.map (Algebra.ofId P.F ℂ_[p]) z = P.point y) :
    ∃ z : i.abVar.Point i.1, i.abVar.map (Algebra.ofId i.1 ℂ_[p]) z = i.point y := by
  obtain ⟨z, hz⟩ := hy
  refine i.rational_of_hom y (i.base ≫ (Additive.toMul z).left) ?_ ?_
  · rw [Category.assoc, Over.w (Additive.toMul z)]
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap P.F P.F)) = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  · rw [← hz, ← Category.assoc, base,
      spec_map_comp_eq (f := (inclusion i.2.1).toRingHom) (g := algebraMap i.1 ℂ_[p])
        (h := algebraMap P.F ℂ_[p]) (RingHom.ext fun _ => rfl)]
    rfl

end Stage

/-! ### `Spec k` as a limit over the stages -/

namespace Stage

variable (P : Projector A p)

theorem le_kRange : P.F ≤ kRange k p := fun x hx =>
  ⟨P.incl ⟨x, hx⟩, P.compatible ⟨x, hx⟩⟩

instance : Nonempty (Stage P) :=
  ⟨⟨P.F, le_rfl, inferInstance, le_kRange P⟩⟩

instance : IsDirected (Stage P) (· ≤ ·) :=
  ⟨fun i j => ⟨⟨i.1 ⊔ j.1, le_sup_of_le_left i.2.1, finiteDimensional_sup _ _,
    sup_le i.2.2.2 j.2.2.2⟩, le_sup_left (a := i.1), le_sup_right (a := i.1)⟩⟩

theorem exists_mem [CharZero k] [Algebra.IsAlgebraic ℚ k] (x : k) :
    ∃ (i : Stage P) (x' : i.1), i.incl x' = x := by
  have hx : IsIntegral ℚ (algebraMap k ℂ_[p] x) :=
    (Algebra.IsIntegral.isIntegral x).map (algebraMap k ℂ_[p]).toRatAlgHom
  have := adjoin.finiteDimensional hx
  refine ⟨⟨P.F ⊔ ℚ⟮algebraMap k ℂ_[p] x⟯, le_sup_left, finiteDimensional_sup _ _,
    sup_le (le_kRange P) (adjoin_simple_le_iff.mpr ⟨x, rfl⟩)⟩,
    ⟨algebraMap k ℂ_[p] x, le_sup_right (a := P.F) (mem_adjoin_simple_self ℚ _)⟩, ?_⟩
  exact (algebraMap k ℂ_[p]).injective (algebraMap_incl _ _)

theorem exists_mem₂ [CharZero k] [Algebra.IsAlgebraic ℚ k] (x y : k) :
    ∃ (i : Stage P) (x' y' : i.1), i.incl x' = x ∧ i.incl y' = y := by
  obtain ⟨i, x', rfl⟩ := exists_mem P x
  obtain ⟨j, y', rfl⟩ := exists_mem P y
  obtain ⟨l, hil, hjl⟩ := exists_ge_ge i j
  exact ⟨l, inclusion hil x', inclusion hjl y',
    RingHom.congr_fun (incl_comp hil) x', RingHom.congr_fun (incl_comp hjl) y'⟩

/-- The stages as a diagram of rings. -/
@[simps]
def ringDiagram : Stage P ⥤ CommRingCat where
  obj i := .of i.1
  map h := CommRingCat.ofHom (inclusion (leOfHom h)).toRingHom

/-- `k` under the stages. -/
def ringCocone : Cocone (ringDiagram P) :=
  Cocone.mk (.of k)
    { app i := CommRingCat.ofHom i.incl
      naturality _ _ h :=
        (congrArg CommRingCat.ofHom (incl_comp (leOfHom h))).trans (Category.comp_id _).symm }

/-- `k` is the union of the stages. -/
def ringIsColimit [CharZero k] [Algebra.IsAlgebraic ℚ k] : IsColimit (ringCocone P) := by
  choose st pre hpre using exists_mem P
  have hd (s : Cocone (ringDiagram P)) (i : Stage P) (x : i.1) :
      s.ι.app (st (i.incl x)) (pre (i.incl x)) = s.ι.app i x := by
    obtain ⟨l, hil, hjl⟩ := exists_ge_ge i (st (i.incl x))
    have e : inclusion hjl (pre (i.incl x)) = inclusion hil x :=
      (incl l).injective (a₁ := inclusion hjl _) (a₂ := inclusion hil x)
        ((RingHom.congr_fun (incl_comp hjl) _).trans
          ((hpre _).trans (RingHom.congr_fun (incl_comp hil) x).symm))
    rw [← s.w (homOfLE hil), ← s.w (homOfLE hjl)]
    exact congrArg (s.ι.app l) e
  refine
    { desc s := CommRingCat.ofHom
        { toFun x := s.ι.app (st x) (pre x)
          map_one' := ?_
          map_mul' x y := ?_
          map_zero' := ?_
          map_add' x y := ?_ }
      fac s i := ?_
      uniq s m hm := ?_ }
  · obtain ⟨i⟩ := (inferInstance : Nonempty (Stage P))
    rw [← map_one i.incl, hd]
    exact map_one (s.ι.app i).hom
  · obtain ⟨i, x, y, rfl, rfl⟩ := exists_mem₂ P x y
    rw [← map_mul i.incl, hd, hd, hd]
    exact map_mul (s.ι.app i).hom x y
  · obtain ⟨i⟩ := (inferInstance : Nonempty (Stage P))
    rw [← map_zero i.incl, hd]
    exact map_zero (s.ι.app i).hom
  · obtain ⟨i, x, y, rfl, rfl⟩ := exists_mem₂ P x y
    rw [← map_add i.incl, hd, hd, hd]
    exact map_add (s.ι.app i).hom x y
  · ext x
    exact hd s i x
  · ext x
    change m.hom x = s.ι.app (st x) (pre x)
    rw [← hm (st x)]
    exact congrArg m.hom (hpre x).symm

/-- The stages as a diagram of schemes. -/
abbrev specDiagram : (Stage P)ᵒᵖ ⥤ Scheme := (ringDiagram P).op ⋙ Scheme.Spec

/-- `Spec k` over the stages. -/
abbrev specCone : Cone (specDiagram P) := Scheme.Spec.mapCone (ringCocone P).op

/-- `Spec k` is the limit of the `Spec` of the stages. -/
def specIsLimit [CharZero k] [Algebra.IsAlgebraic ℚ k] : IsLimit (specCone P) :=
  isLimitOfPreserves Scheme.Spec (ringIsColimit P).op

/-- The structure maps of the stages to `Spec P.F`. -/
@[simps]
def baseTrans : specDiagram P ⟶ (Functor.const _).obj (Spec (.of P.F)) where
  app i := i.unop.base
  naturality _ _ _ :=
    (spec_map_comp_eq (RingHom.ext fun _ => rfl)).trans (Category.comp_id _).symm

instance {i j : (Stage P)ᵒᵖ} (h : i ⟶ j) : IsAffineHom ((specDiagram P).map h) := by
  dsimp
  infer_instance

instance (i : (Stage P)ᵒᵖ) : CompactSpace ((specDiagram P).obj i) := by
  dsimp
  infer_instance

instance (i : (Stage P)ᵒᵖ) : QuasiSeparatedSpace ((specDiagram P).obj i) := by
  dsimp
  infer_instance

/-- A `k`-point of `P.A` is defined over some stage (EGA IV 8.8.2 (i)). -/
theorem exists_point [CharZero k] [Algebra.IsAlgebraic ℚ k] (a : Spec (.of k) ⟶ P.A.sch.left)
    (ha : a ≫ P.A.sch.hom = Spec.map (CommRingCat.ofHom P.incl)) :
    ∃ (i : Stage P) (g : Spec (.of i.1) ⟶ P.A.sch.left),
      Spec.map (CommRingCat.ofHom i.incl) ≫ g = a ∧ g ≫ P.A.sch.hom = i.base := by
  obtain ⟨i, g, h₁, h₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (specDiagram P) (baseTrans P) P.A.sch.hom (specCone P) (specIsLimit P) a (by
      ext i
      exact (spec_map_comp_eq i.unop.incl_comp_base).trans ha.symm)
  exact ⟨i.unop, g, h₁, h₂⟩


/-! ### `A` as a limit of the base changes of `P.A` -/

/-- The base changes of `P.A` to the stages. -/
@[simps]
def schDiagram : (Stage P)ᵒᵖ ⥤ Scheme where
  obj i := pullback P.A.sch.hom i.unop.base
  map h := pullback.map _ _ _ _ (𝟙 _) ((specDiagram P).map h) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) ((baseTrans P).naturality h).symm
  map_id _ := by
    apply pullback.hom_ext
    · simp only [pullback.map, pullback.lift_fst, Category.comp_id, Category.id_comp]
    · simp only [pullback.map, pullback.lift_snd, Category.id_comp]
      exact (congrArg _ ((specDiagram P).map_id _)).trans (Category.comp_id _)
  map_comp _ _ := by
    apply pullback.hom_ext
    · simp only [pullback.map, pullback.lift_fst, Category.comp_id, Category.assoc]
    · simp only [pullback.map, pullback.lift_snd, Category.assoc, Functor.map_comp]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _))

theorem schDiagram_isPullback {i j : (Stage P)ᵒᵖ} (h : i ⟶ j) :
    IsPullback ((schDiagram P).map h) (pullback.snd _ _) (pullback.snd _ _)
      ((specDiagram P).map h) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := j.unop.base) ?_
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have e₁ : (schDiagram P).map h ≫ pullback.fst _ _ = pullback.fst P.A.sch.hom i.unop.base :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have e₂ : (specDiagram P).map h ≫ j.unop.base = i.unop.base :=
    ((baseTrans P).naturality h).trans (Category.comp_id _)
  exact (congrArg₂ (fun a b => IsPullback a (pullback.snd _ _) P.A.sch.hom b) e₁ e₂).mpr
    (IsPullback.of_hasPullback _ _)

instance {i j : (Stage P)ᵒᵖ} (h : i ⟶ j) : IsAffineHom ((schDiagram P).map h) :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (schDiagram_isPullback P h).flip
    (inferInstanceAs (IsAffineHom ((specDiagram P).map h)))

instance (i : (Stage P)ᵒᵖ) : CompactSpace ((schDiagram P).obj i) := by
  have : IsProper (pullback.snd P.A.sch.hom i.unop.base) := i.unop.abVar.proper
  have : QuasiCompact (pullback.snd P.A.sch.hom i.unop.base) :=
    instQuasiCompactOfUniversallyClosed _
  exact @QuasiCompact.compactSpace_of_compactSpace _ _ _ this _

instance (i : (Stage P)ᵒᵖ) : QuasiSeparatedSpace ((schDiagram P).obj i) := by
  have : IsProper (pullback.snd P.A.sch.hom i.unop.base) := i.unop.abVar.proper
  have : QuasiSeparated (pullback.snd P.A.sch.hom i.unop.base) :=
    IsSeparated.instQuasiSeparated _
  exact @quasiSeparatedSpace_of_quasiSeparated _ _ _ inferInstance this

/-- `A` over the base changes of `P.A`. -/
@[simps]
def schCone : Cone (schDiagram P) where
  pt := A.sch.left
  π :=
    { app i := i.unop.morphism
      naturality _ _ h := by
        refine (Category.id_comp _).trans (pullback.hom_ext ?_ ?_).symm
        · refine ((Category.assoc _ _ _).trans ?_).trans (morphism_fst _).symm
          exact (congrArg _ ((pullback.lift_fst _ _ _).trans (Category.comp_id _))).trans
            (morphism_fst _)
        · refine ((Category.assoc _ _ _).trans ?_).trans (morphism_snd _).symm
          refine (congrArg _ (pullback.lift_snd _ _ _)).trans ?_
          refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (morphism_snd _))).trans ?_
          exact (Category.assoc _ _ _).trans (congrArg _ ((specCone P).w h)) }

/-- The base changes of `P.A` map to the stages. -/
@[simps]
def schToSpec : schDiagram P ⟶ specDiagram P where
  app _ := pullback.snd _ _
  naturality _ _ _ := pullback.lift_snd _ _ _

/-- The base changes of `P.A` map to `Spec P.F`. -/
@[simps]
def schTrans : schDiagram P ⟶ (Functor.const _).obj (Spec (.of P.F)) where
  app _ := pullback.fst _ _ ≫ P.A.sch.hom
  naturality _ _ _ := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))).trans (Category.comp_id _).symm

/-- If `P` is cartesian, then `A` is the limit of the base changes of `P.A`. -/
def schIsLimit [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (h : IsPullback P.morphism A.sch.hom P.A.sch.hom (Spec.map (CommRingCat.ofHom P.incl))) :
    IsLimit (schCone P) :=
  haveI := IsCofiltered.isConnected (Stage P)ᵒᵖ
  isLimitOfIsPullbackOfIsConnected (schToSpec P) (schCone P) (specCone P)
    { hom := A.sch.hom
      w i := (i.unop.morphism_snd).symm }
    (fun i => i.unop.isPullback h) (specIsLimit P)

/-- A morphism from `A` to `P.A` is defined over some stage (EGA IV 8.8.2 (i)). -/
theorem exists_hom [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (h : IsPullback P.morphism A.sch.hom P.A.sch.hom (Spec.map (CommRingCat.ofHom P.incl)))
    (a : A.sch.left ⟶ P.A.sch.left)
    (ha : a ≫ P.A.sch.hom = A.sch.hom ≫ Spec.map (CommRingCat.ofHom P.incl)) :
    ∃ (i : Stage P) (g : pullback P.A.sch.hom i.base ⟶ P.A.sch.left),
      i.morphism ≫ g = a ∧ g ≫ P.A.sch.hom = pullback.fst _ _ ≫ P.A.sch.hom := by
  obtain ⟨i, g, h₁, h₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (schDiagram P) (schTrans P) P.A.sch.hom (schCone P) (schIsLimit P h) a (by
      ext i
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (morphism_fst _))).trans
        (P.over.trans ha.symm))
  exact ⟨i.unop, g, h₁, h₂⟩

/-- A geometric endomorphism of `A` descends to the base change of `P` to some stage. -/
theorem exists_stage_matches [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (h : IsPullback P.morphism A.sch.hom P.A.sch.hom (Spec.map (CommRingCat.ofHom P.incl)))
    (f : ring A ℂ_[p]) :
    ∃ (i : Stage P) (g : ring i.abVar ℂ_[p]), ∀ x, g.val (i.point x) = i.point (f.val x) := by
  obtain ⟨φ, hφ⟩ := f.property
  obtain ⟨i, g, h₁, h₂⟩ := exists_hom P h (φ.left ≫ P.morphism) (by
    rw [Category.assoc, P.over, ← Category.assoc, Over.w φ])
  let u : i.abVar.sch ⟶ i.abVar.sch :=
    Over.homMk (pullback.lift g (pullback.snd _ _) (h₂.trans pullback.condition))
      (pullback.lift_snd _ _ _)
  have hu : i.morphism ≫ u.left = φ.left ≫ i.morphism := by
    apply pullback.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg _ (pullback.lift_fst _ _ _))).trans ?_
      rw [h₁, Category.assoc, morphism_fst]
    · refine ((Category.assoc _ _ _).trans (congrArg _ (pullback.lift_snd _ _ _))).trans ?_
      rw [Category.assoc, morphism_snd, ← Category.assoc, Over.w φ]
  refine ⟨i, exists_ring_of_comp i.point i.projector.surj f.val u fun v => ?_⟩
  apply Over.OverMorphism.ext
  refine ((congrArg (· ≫ u.left) (i.projector.interp v)).trans ?_).trans
    (i.projector.interp (f.val v)).symm
  refine ((Category.assoc _ _ _).trans (congrArg _ hu)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (fun q => q.left ≫ i.morphism) (hφ v)).symm

/-- A `k`-point of `A` is rational on the base change of `P` to some stage. -/
theorem exists_stage_rational [CharZero k] [Algebra.IsAlgebraic ℚ k] (y : A.Point k) :
    ∃ (i : Stage P) (z : i.abVar.Point i.1),
      i.abVar.map (Algebra.ofId i.1 ℂ_[p]) z = i.point (A.map (Algebra.ofId k ℂ_[p]) y) := by
  obtain ⟨i, g, h₁, h₂⟩ := exists_point P ((Additive.toMul y).left ≫ P.morphism) (by
    rw [Category.assoc, P.over, ← Category.assoc, Over.w (Additive.toMul y)]
    change Spec.map (CommRingCat.ofHom (algebraMap k k)) ≫ _ = _
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact Category.id_comp _)
  refine ⟨i, i.rational_of_hom _ g h₂ ?_⟩
  rw [P.interp, ← spec_map_comp_eq i.algebraMap_comp_incl, Category.assoc, h₁]
  rfl

end Stage

end
end SectionConjecture.LogBound.Projection
