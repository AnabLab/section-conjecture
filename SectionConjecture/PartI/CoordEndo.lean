import SectionConjecture.PartI.LevelChart
import SectionConjecture.PartI.LevelDominance
import SectionConjecture.Foundations.JacobianPushforward
import SectionConjecture.AbelianVarieties.Subvariety.Projectors
import SectionConjecture.Foundations.AbelJacobiBaseChange

/-!
# Coordinatewise endomorphisms of `B = (Res_{E/ℚ} F)_{ℚ̄}`

Draft §7, layerfinite.tex l.101–110 (proof of Proposition 7.2). A family of deck transformations
fixing a point `y` of the cover space acts on `B = ∏_σ F^σ` by an affine map, coordinate by
coordinate, which fixes the image of `y`; its linear part keeps the differences of the closure of
that image. This file has the general parts of that argument:

* `AbelianVariety.endPointVia`: the map on `A(M)` of an endomorphism of `A_k`, for an algebra `M`
  over `k` through some `e : k → M`, and `endPointViaHom`, the same as a ring homomorphism; it is
  natural in `M` (`endPointVia_map`) and compatible with homomorphisms (`pointHom_endPointVia`);
* `PartI.exists_resEndo`: endomorphisms of the base changes `F_{Ē}`, transported to the
  coordinates `F^σ` along embeddings `Ē → ℚ̄` over `σ`, glue to one morphism of `B`;
* `PartI.levelDeckAlgHom`: `levelDeckMap` as a map of `ℚ̄`-algebras;
* `AV.map_mem_diffSubgroup_of_affine`: an affine map fixing a point keeps the differences of
  its closure.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace AbelianVariety

variable {K k : Type} [Field K] [Field k] [Algebra K k] {A : AbelianVariety K}

/-- `pointHom` of the identity element `1 : A ⟶ B` of the group of homomorphisms is `0`. -/
theorem pointHom_hom_one {B : AbelianVariety K} (R : Type) [CommRing R] [Algebra K R] :
    pointHom (1 : A ⟶ B) R = 0 := by
  ext P
  change Additive.toMul P ≫ Hom.toOverHom (1 : A ⟶ B) = 1
  rw [Hom.toOverHom_one]
  exact MonObj.comp_one (M := B.toOver) _

/-- `pointHom` turns the group law on homomorphisms into addition of point maps. -/
theorem pointHom_hom_mul {B : AbelianVariety K} (f g : A ⟶ B) (R : Type) [CommRing R]
    [Algebra K R] : pointHom (f * g) R = pointHom f R + pointHom g R := by
  ext P
  change Additive.toMul P ≫ Hom.toOverHom (f * g) =
    (Additive.toMul P ≫ Hom.toOverHom f) * (Additive.toMul P ≫ Hom.toOverHom g)
  rw [Hom.toOverHom_mul]
  exact MonObj.comp_mul (M := B.toOver) _ _ _

section Aux

variable {M : Type} [CommRing M] [Algebra K M] [Algebra k M] [IsScalarTower K k M]

/-- The map on `A(M)` of an endomorphism `β` of `A_k`, for a `k`-algebra `M`: the point map of
`β` transported along `A_k(M) ≃ A(M)` (`AV.baseChangePointEquiv`). -/
def endPointAux (β : AbelianVariety.End (A.baseChange k)) : (ofTC A).Point M →+ (ofTC A).Point M :=
  (AV.baseChangePointEquiv (k := k) (ofTC A) M).toAddMonoidHom.comp
    ((pointHom (End.toHom β) M).comp
      (AV.baseChangePointEquiv (k := k) (ofTC A) M).symm.toAddMonoidHom)

theorem endPointAux_apply (β : AbelianVariety.End (A.baseChange k)) (P : (ofTC A).Point M) :
    endPointAux β P = AV.baseChangePointEquiv (k := k) (ofTC A) M
      (pointHom (End.toHom β) M ((AV.baseChangePointEquiv (k := k) (ofTC A) M).symm P)) :=
  rfl

/-- `endPointAux` as a ring homomorphism. -/
def endPointAuxHom : AbelianVariety.End (A.baseChange k) →+* AddMonoid.End ((ofTC A).Point M) where
  toFun := endPointAux
  map_one' := by
    ext P
    change endPointAux 1 P = P
    rw [endPointAux_apply, End.toHom_one, pointHom_id]
    exact AddEquiv.apply_symm_apply _ P
  map_mul' x y := by
    ext P
    change endPointAux (x * y) P = endPointAux x (endPointAux y P)
    rw [endPointAux_apply, endPointAux_apply, endPointAux_apply, End.toHom_mul, pointHom_comp]
    erw [AddEquiv.symm_apply_apply]
    rfl
  map_zero' := by
    ext P
    change endPointAux 0 P = 0
    rw [endPointAux_apply, End.toHom_zero, pointHom_hom_one]
    exact map_zero _
  map_add' x y := by
    ext P
    change endPointAux (x + y) P = endPointAux x P + endPointAux y P
    rw [endPointAux_apply, endPointAux_apply, endPointAux_apply, End.toHom_add,
      pointHom_hom_mul]
    exact map_add _ _ _

end Aux

/-- **The map on `A(M)` of an endomorphism `β` of `A_k`**, for a `K`-algebra `M` made a
`k`-algebra through `e : k → M`: the point map of `β` (`pointHom`) transported along
`A_k(M) ≃ A(M)` (`AV.baseChangePointEquiv`). For `M = K̄ = k` and `e` the identity this is
`endPointHom`. -/
def endPointVia (β : AbelianVariety.End (A.baseChange k)) {M : Type} [CommRing M] [Algebra K M]
    (e : k →ₐ[K] M) : (ofTC A).Point M →+ (ofTC A).Point M :=
  letI := e.toRingHom.toAlgebra
  haveI : IsScalarTower K k M := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  endPointAux β

/-- `endPointVia` as a ring homomorphism from the endomorphisms of `A_k` to the additive
endomorphisms of `A(M)`. -/
def endPointViaHom {M : Type} [CommRing M] [Algebra K M] (e : k →ₐ[K] M) :
    AbelianVariety.End (A.baseChange k) →+* AddMonoid.End ((ofTC A).Point M) :=
  letI := e.toRingHom.toAlgebra
  haveI : IsScalarTower K k M := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  endPointAuxHom

theorem endPointViaHom_apply {M : Type} [CommRing M] [Algebra K M] (e : k →ₐ[K] M)
    (β : AbelianVariety.End (A.baseChange k)) : endPointViaHom e β = endPointVia β e :=
  rfl

/-- `A_k(M) ≃ A(M)` carries the point map of the base change `g_k` to that of `g`. -/
theorem baseChangePointEquiv_pointHom_baseChange {B : AbelianVariety K} (g : A ⟶ B) {M : Type}
    [CommRing M] [Algebra K M] [Algebra k M] [IsScalarTower K k M]
    (x : ((ofTC A).baseChange k).Point M) :
    AV.baseChangePointEquiv (k := k) (ofTC B) M (pointHom (Hom.baseChange g k) M x) =
      pointHom g M (AV.baseChangePointEquiv (k := k) (ofTC A) M x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  refine (AV.baseChangePointEquiv_left (k := k) (ofTC B) M _).trans ?_
  change ((Additive.toMul x).left ≫ (Hom.toOverHom (Hom.baseChange g k)).left) ≫ _ =
    (Additive.toMul (AV.baseChangePointEquiv (k := k) (ofTC A) M x)).left ≫
      (Hom.toOverHom g).left
  rw [AV.baseChangePointEquiv_left (k := k) (ofTC A) M x]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact toOverHom_baseChange_fst (L := k) g

/-- `endPointVia` is natural in the algebra: for `f : M → M'` over `K`, it commutes with the maps
of points when `k` acts on `M'` through `f ∘ e`. -/
theorem endPointVia_map (β : AbelianVariety.End (A.baseChange k)) {M M' : Type} [CommRing M]
    [Algebra K M] [CommRing M'] [Algebra K M'] (e : k →ₐ[K] M) (f : M →ₐ[K] M')
    (x : (ofTC A).Point M) :
    endPointVia β (f.comp e) ((ofTC A).map f x) = (ofTC A).map f (endPointVia β e x) := by
  let : Algebra k M := e.toRingHom.toAlgebra
  let : Algebra k M' := (f.comp e).toRingHom.toAlgebra
  have : IsScalarTower K k M := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  have : IsScalarTower K k M' :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((f.comp e).commutes x).symm
  let fk : M →ₐ[k] M' := { f with commutes' := fun _ ↦ rfl }
  change endPointAux (M := M') β ((ofTC A).map (fk.restrictScalars K) x) =
    (ofTC A).map (fk.restrictScalars K) (endPointAux (M := M) β x)
  obtain ⟨z, rfl⟩ := (AV.baseChangePointEquiv (k := k) (ofTC A) M).surjective x
  have h1 : (AV.baseChangePointEquiv (k := k) (ofTC A) M').symm
      ((ofTC A).map (fk.restrictScalars K) (AV.baseChangePointEquiv (k := k) (ofTC A) M z)) =
      ((ofTC A).baseChange k).map fk z := by
    rw [← AV.baseChangePointEquiv_map, AddEquiv.symm_apply_apply]
  have h2 : pointHom (End.toHom β) M' (((ofTC A).baseChange k).map fk z) =
      ((ofTC A).baseChange k).map fk (pointHom (End.toHom β) M z) :=
    pointHom_map (End.toHom β) fk z
  rw [endPointAux_apply, endPointAux_apply, AddEquiv.symm_apply_apply, h1, h2]
  exact AV.baseChangePointEquiv_map (ofTC A) M fk _

/-- A homomorphism `a : A → B` whose base change intertwines `β` and `β'` intertwines their
actions `endPointVia` on points. -/
theorem pointHom_endPointVia {B : AbelianVariety K} (a : A ⟶ B)
    (β : AbelianVariety.End (A.baseChange k)) (β' : AbelianVariety.End (B.baseChange k))
    (h : Hom.baseChange a k ≫ End.toHom β' = End.toHom β ≫ Hom.baseChange a k)
    {M : Type} [CommRing M] [Algebra K M] (e : k →ₐ[K] M) (x : (ofTC A).Point M) :
    pointHom a M (endPointVia β e x) = endPointVia β' e (pointHom a M x) := by
  let : Algebra k M := e.toRingHom.toAlgebra
  have : IsScalarTower K k M := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  change pointHom a M (endPointAux β x) = endPointAux β' (pointHom a M x)
  obtain ⟨z, rfl⟩ := (AV.baseChangePointEquiv (k := k) (ofTC A) M).surjective x
  have e1 := baseChangePointEquiv_pointHom_baseChange (k := k) a (pointHom (End.toHom β) M z)
  have e2 := baseChangePointEquiv_pointHom_baseChange (k := k) a z
  have e3 : (pointHom (Hom.baseChange a k) M).comp (pointHom (End.toHom β) M) =
      (pointHom (End.toHom β') M).comp (pointHom (Hom.baseChange a k) M) := by
    rw [← pointHom_comp, ← pointHom_comp, h]
  rw [endPointAux_apply, endPointAux_apply, AddEquiv.symm_apply_apply, ← e1, ← e2]
  congr 1
  erw [AddEquiv.symm_apply_apply]
  exact DFunLike.congr_fun e3 z

end AbelianVariety

namespace PartI

open SAV AV Weil

/-- The coordinate `σ` of a `ℚ̄`-point of `B` is its coordinate `σ` under `resPointEquiv`. -/
theorem resCoord_apply {L : Type} [Field L] [NumberField L] {Fb : AbVar L}
    (W : Restriction ℚ L Fb) (σ : L →ₐ[ℚ] AlgebraicClosure ℚ)
    (z : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ)) :
    resCoord W σ z = resPointEquiv W (AlgebraicClosure ℚ) z σ :=
  rfl

/-- **Coordinatewise endomorphisms of a Weil restriction glue** (layerfinite.tex l.101–110: the
linear part of the action of a deck family "acts on each coordinate separately"). Let
`B = (Res_{L/ℚ} A)_{ℚ̄}`, whose points over a `ℚ̄`-algebra `R` are `∏_σ A(Twist σ R)`
(`resPointEquiv`). Given for each embedding `σ : L → ℚ̄` an endomorphism `β σ` of `A_{L̄}` and an
embedding `e σ : L̄ → ℚ̄` over `σ`, there is a morphism `α` of `B` that acts on the coordinate `σ`
of the points over every `R` as `β σ`, with `L̄` acting on `Twist σ R` through `e σ`.

Proof: the maps `x ↦ (endPointVia (β σ) (e σ) (x σ))_σ` on `∏_σ A(Twist σ R)` are natural in `R`
(`endPointVia_map`, and `twistMap σ φ ∘ twistMap σ ι_R = twistMap σ ι_S` for `φ : R → S` over
`ℚ̄`), and so is `resPointEquiv` (`resPointEquiv_map`). So they come from a morphism of `B` over
`ℚ̄` (Yoneda on affine points, `AffinePoints.glue`, as in
`Weil.Restriction.exists_baseChange_iso_with_points`). Over a `ℚ̄`-algebra, the `ℚ`-algebra
structure compatible with `ℚ̄` is unique, so it does not matter which one the points use. -/
theorem exists_resEndo {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    (W : Restriction ℚ L (ofTC A))
    (e : ∀ σ : L →ₐ[ℚ] AlgebraicClosure ℚ,
      AlgebraicClosure L →ₐ[L] Twist σ (AlgebraicClosure ℚ))
    (β : (L →ₐ[ℚ] AlgebraicClosure ℚ) → AbelianVariety.End (A.baseChange (AlgebraicClosure L))) :
    ∃ α : (W.abVar.baseChange (AlgebraicClosure ℚ)).sch ⟶
        (W.abVar.baseChange (AlgebraicClosure ℚ)).sch,
      ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure ℚ) R] [Algebra ℚ R]
        [IsScalarTower ℚ (AlgebraicClosure ℚ) R]
        (x : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R) (σ : L →ₐ[ℚ] AlgebraicClosure ℚ),
        resPointEquiv W R (Additive.ofMul (Additive.toMul x ≫ α)) σ =
          AbelianVariety.endPointVia (β σ)
            ((twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) R)).comp (e σ))
            (resPointEquiv W R x σ) := by
  -- the coordinatewise map on the points over a `ℚ̄`-algebra `R`
  let g : ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure ℚ) R] [Algebra ℚ R]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) R],
      (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R →
        (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R :=
    fun R _ _ _ _ x ↦ (resPointEquiv W R).symm fun σ ↦ AbelianVariety.endPointVia (β σ)
      ((twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) R)).comp (e σ)) (resPointEquiv W R x σ)
  have hg (R : Type) [CommRing R] [Algebra (AlgebraicClosure ℚ) R] [Algebra ℚ R]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) R]
      (x : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R) (σ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
      resPointEquiv W R (g R x) σ = AbelianVariety.endPointVia (β σ)
        ((twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) R)).comp (e σ))
        (resPointEquiv W R x σ) := by
    simp only [g, AddEquiv.apply_symm_apply]
  -- over `ℚ̄`-algebras alone, through `ℚ ⊆ ℚ̄`
  let Φ : ∀ (R : Type) [CommRing R] [Algebra (AlgebraicClosure ℚ) R],
      (spec (AlgebraicClosure ℚ) R ⟶ (W.abVar.baseChange (AlgebraicClosure ℚ)).sch) →
        (spec (AlgebraicClosure ℚ) R ⟶ (W.abVar.baseChange (AlgebraicClosure ℚ)).sch) :=
    fun R _ _ p ↦
      letI : Algebra ℚ R := ((algebraMap (AlgebraicClosure ℚ) R).comp
        (algebraMap ℚ (AlgebraicClosure ℚ))).toAlgebra
      haveI : IsScalarTower ℚ (AlgebraicClosure ℚ) R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      Additive.toMul (g R (Additive.ofMul p))
  have hΦ : AffinePoints.IsNat Φ := by
    refine AffinePoints.isNat_of_specMap fun R S _ _ _ _ ψ p ↦ ?_
    let : Algebra ℚ R := ((algebraMap (AlgebraicClosure ℚ) R).comp
      (algebraMap ℚ (AlgebraicClosure ℚ))).toAlgebra
    have : IsScalarTower ℚ (AlgebraicClosure ℚ) R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra ℚ S := ((algebraMap (AlgebraicClosure ℚ) S).comp
      (algebraMap ℚ (AlgebraicClosure ℚ))).toAlgebra
    have : IsScalarTower ℚ (AlgebraicClosure ℚ) S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have key (x : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R) :
        g S ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ x) =
          (W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ (g R x) := by
      apply (resPointEquiv W S).injective
      funext σ
      have hc : (twistMap σ ψ).comp ((twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) R)).comp
          (e σ)) = (twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) S)).comp (e σ) :=
        AlgHom.ext fun c ↦ ψ.commutes (e σ c)
      rw [hg, resPointEquiv_map, resPointEquiv_map, hg, ← AbelianVariety.endPointVia_map, hc]
    exact congrArg Additive.toMul (key (Additive.ofMul p))
  refine ⟨AffinePoints.glue Φ hΦ, fun R _ _ instQ _ x σ ↦ ?_⟩
  obtain rfl : instQ = ((algebraMap (AlgebraicClosure ℚ) R).comp
      (algebraMap ℚ (AlgebraicClosure ℚ))).toAlgebra := Subsingleton.elim _ _
  rw [AffinePoints.comp_glue]
  let : Algebra ℚ R := ((algebraMap (AlgebraicClosure ℚ) R).comp
    (algebraMap ℚ (AlgebraicClosure ℚ))).toAlgebra
  exact hg R x σ

section LevelDeck

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] {E : IntermediateField ℚ K}

/-- `levelDeckMap` as a map of `ℚ̄`-algebras, `ℚ̄` acting through `j : ℚ̄ → K̄`
(`levelAlgebra`): deck transformations fix the constants. -/
def levelDeckAlgHom (j : AlgebraicClosure ℚ →+* Kbar K F) {U : Subgroup (Pi1 K F)}
    (s : Coord K F E → Bool) (g : Coord K F E → levelDeck K F U) :
    letI := levelAlgebra (E := E) j U s
    LevelChartRing K F E U s →ₐ[AlgebraicClosure ℚ] LevelChartRing K F E U s :=
  letI := levelAlgebra (E := E) j U s
  { (levelDeckMap s g).toRingHom with commutes' := fun r ↦ (levelDeckMap s g).commutes (j r) }

end LevelDeck

end PartI

namespace AV

open SAV

variable {k : Type} [Field k] {G : AbVar k}

/-- **Translations on points over any algebra** (used in layerfinite.tex l.101–110). On the points
over a `k`-algebra `R`, the translation `shift a` subtracts the image of `a` in `G(R)`. -/
theorem toMul_comp_shift {R : Type} [CommRing R] [Algebra k R] (a : G.Point k) (P : G.Point R) :
    Additive.toMul P ≫ shift a = Additive.toMul (P - G.map (Algebra.ofId k R) a) := by
  have hb : Additive.toMul P ≫ base G = specMap (Algebra.ofId k R) := by
    ext1
    change (Additive.toMul P).left ≫ G.sch.hom = _
    rw [Over.w]
    rfl
  rw [shift, GrpObj.comp_div, ← Category.assoc, hb, Category.comp_id]
  rfl

/-- **An affine map fixing a point keeps the differences of its closure** (layerfinite.tex
l.101–110). Let `Q` be a point of `G` over a `k`-algebra `R`, and `y` a point of `Spec R` fixed
by an endomorphism `θ` of `R`. Suppose `θ` acts on `Q` as an affine map: `θ(Q) - c = α ∘ Q` for
a `k`-point `c` and a morphism `α` of `G` acting on `G(k)` as the homomorphism `ε`. Then `ε` maps
the subgroup generated by the differences of the `k`-points of the closure `Z` of the image of
`y` into itself.

Proof: the morphism `α + c` of `G` maps the image of `y` to the image of `θ(y) = y`, so it maps
`Z` into `Z` by continuity. For `k`-points `z₁, z₂` of `Z`, the points `ε z_i + c` lie in `Z`, so
`ε (z₁ - z₂)` is a difference of points of `Z`; the generated subgroup follows by
`AddSubgroup.closure_induction`. -/
theorem map_mem_diffSubgroup_of_affine {R : Type} [CommRing R] [Algebra k R] (Q : G.Point R)
    (θ : R →ₐ[k] R) (y : PrimeSpectrum R) (hy : PrimeSpectrum.comap (θ : R →+* R) y = y)
    (α : G.sch ⟶ G.sch) (ε : G.Point k →+ G.Point k)
    (hε : ∀ z, Additive.toMul (ε z) = Additive.toMul z ≫ α) (c : G.Point k)
    (hθ : Additive.toMul (G.map θ Q - G.map (Algebra.ofId k R) c) = Additive.toMul Q ≫ α) :
    ∀ d ∈ diffSubgroup (closure {(Additive.toMul Q).left y}),
      ε d ∈ diffSubgroup (closure {(Additive.toMul Q).left y}) := by
  set Z := closure {(Additive.toMul Q).left y}
  -- the affine map `x ↦ α x + c`
  set f := α ≫ shift (-c)
  have hfz (z : G.Point k) : f.left (image z) = image (ε z + c) := by
    have h : α.left (image z) = image (ε z) := by
      change (Additive.toMul z ≫ α).left _ = (Additive.toMul (ε z)).left _
      rw [hε]
    change (shift (-c)).left (α.left (image z)) = _
    rw [h, shift_image, sub_neg_eq_add]
  have hfy : f.left ((Additive.toMul Q).left y) = (Additive.toMul Q).left y := by
    have h : Additive.toMul Q ≫ f = Additive.toMul (G.map θ Q) := by
      rw [← Category.assoc, ← hθ, toMul_comp_shift, map_neg, sub_neg_eq_add, sub_add_cancel]
    change (Additive.toMul Q ≫ f).left y = _
    rw [h]
    change (Additive.toMul Q).left ((specMap θ).left y) = _
    exact congrArg _ hy
  have hZ : Set.MapsTo f.left Z Z := by
    have h := Set.MapsTo.closure (s := {(Additive.toMul Q).left y}) (t := Z) (f := f.left)
      (by rintro _ rfl; rw [hfy]; exact subset_closure rfl) f.left.continuous
    rwa [closure_closure] at h
  have hle : diffSubgroup Z ≤ (diffSubgroup Z).comap ε := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨z₁, z₂, h₁, h₂, rfl⟩
    have e : ε (z₁ - z₂) = (ε z₁ + c) - (ε z₂ + c) := by rw [map_sub]; abel
    change ε (z₁ - z₂) ∈ diffSubgroup Z
    rw [e]
    refine sub_mem_diffSubgroup ?_ ?_
    · rw [← hfz]; exact hZ h₁
    · rw [← hfz]; exact hZ h₂
  exact fun d hd ↦ hle hd

end AV

end SectionConjecture
