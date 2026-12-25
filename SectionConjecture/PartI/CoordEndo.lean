import SectionConjecture.PartI.LevelChart
import SectionConjecture.Foundations.JacobianPushforward
import SectionConjecture.AbelianVarieties.Subvariety.Projectors

/-!
# Coordinatewise endomorphisms of `B = (Res_{E/ℚ} F)_{ℚ̄}`

Draft §7, layerfinite.tex l.101–110 (proof of Proposition 7.2). A family of deck transformations
fixing a point `y` of the cover space acts on `B = ∏_σ F^σ` by an affine map, coordinate by
coordinate, which fixes the image of `y`; its linear part keeps the differences of the closure of
that image. This file has the general parts of that argument:

* `AbelianVariety.endPointVia`: the map on `A(M)` of an endomorphism of `A_k`, for an algebra `M`
  over `k` through some `e : k → M`, and `endPointViaHom`, the same as a ring homomorphism;
  `endPointVia_map`: it is natural in `M`;
* `PartI.resPointEquiv_map`: `B(R) ≃ ∏_σ F^σ(R)` is natural in the `ℚ̄`-algebra `R`;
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

/-- **`endPointVia` is natural in the algebra** (used in layerfinite.tex l.101–110: the
coordinatewise maps commute with the maps of points). For `e : k → M` and a map `g : M → N` of
`K`-algebras, mapping a point along `g` and then applying `β` through `g ∘ e` is the same as
applying `β` through `e` and then mapping along `g`. -/
theorem endPointVia_map (β : AbelianVariety.End (A.baseChange k)) {M N : Type} [CommRing M]
    [Algebra K M] [CommRing N] [Algebra K N] (e : k →ₐ[K] M) (g : M →ₐ[K] N)
    (P : (ofTC A).Point M) :
    endPointVia β (g.comp e) ((ofTC A).map g P) = (ofTC A).map g (endPointVia β e P) := by
  let := e.toRingHom.toAlgebra
  have : IsScalarTower K k M := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  let := (g.comp e).toRingHom.toAlgebra
  have : IsScalarTower K k N :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((g.comp e).commutes x).symm
  let gk : M →ₐ[k] N := { g.toRingHom with commutes' := fun _ ↦ rfl }
  have hg : gk.restrictScalars K = g := AlgHom.ext fun _ ↦ rfl
  change endPointAux β ((ofTC A).map g P) = (ofTC A).map g (endPointAux β P)
  rw [endPointAux_apply, endPointAux_apply]
  have h1 : (AV.baseChangePointEquiv (k := k) (ofTC A) N).symm ((ofTC A).map g P) =
      ((ofTC A).baseChange k).map gk ((AV.baseChangePointEquiv (k := k) (ofTC A) M).symm P) := by
    apply (AV.baseChangePointEquiv (k := k) (ofTC A) N).injective
    rw [AddEquiv.apply_symm_apply, AV.baseChangePointEquiv_map, AddEquiv.apply_symm_apply, hg]
  have h2 (y : ((ofTC A).baseChange k).Point M) :
      pointHom (End.toHom β) N (((ofTC A).baseChange k).map gk y) =
        ((ofTC A).baseChange k).map gk (pointHom (End.toHom β) M y) := by
    change (SAV.specMap gk ≫ Additive.toMul y) ≫ Hom.toOverHom (End.toHom β) =
      SAV.specMap gk ≫ Additive.toMul y ≫ Hom.toOverHom (End.toHom β)
    exact Category.assoc _ _ _
  rw [h1, h2]
  exact (AV.baseChangePointEquiv_map (ofTC A) M gk _).trans
    (congrArg (fun f ↦ (ofTC A).map f _) hg)

end AbelianVariety

namespace PartI

open SAV AV Weil

/-- The coordinate `σ` of a `ℚ̄`-point of `B` is its coordinate `σ` under `resPointEquiv`. -/
theorem resCoord_apply {L : Type} [Field L] [NumberField L] {Fb : AbVar L}
    (W : Restriction ℚ L Fb) (σ : L →ₐ[ℚ] AlgebraicClosure ℚ)
    (z : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ)) :
    resCoord W σ z = resPointEquiv W (AlgebraicClosure ℚ) z σ :=
  rfl

/-- **`resPointEquiv` is natural in the `ℚ̄`-algebra** (used in layerfinite.tex l.101–110). For a
map `ψ : R → S` of `ℚ̄`-algebras, the coordinate `σ` of the image of a point of
`B = (Res_{L/ℚ} Fb)_{ℚ̄}` is the image of its coordinate `σ` under `twistMap σ ψ`. For `L` an
intermediate field `E` of `K/ℚ`, this is `MarkDescent.resPointEquiv_map` in `PartI/Main.lean`. -/
theorem resPointEquiv_map {L : Type} [Field L] [NumberField L] {Fb : AbVar L}
    (W : Restriction ℚ L Fb) {R S : Type} [CommRing R] [Algebra ℚ R]
    [Algebra (AlgebraicClosure ℚ) R] [IsScalarTower ℚ (AlgebraicClosure ℚ) R] [CommRing S]
    [Algebra ℚ S] [Algebra (AlgebraicClosure ℚ) S] [IsScalarTower ℚ (AlgebraicClosure ℚ) S]
    (ψ : R →ₐ[AlgebraicClosure ℚ] S) (x : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R)
    (σ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
    resPointEquiv W S ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ x) σ =
      Fb.map (twistMap σ ψ) (resPointEquiv W R x σ) := by
  change piRingPointEquiv Fb (fun σ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ Twist σ S)
        (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) S)
          (W.pointEquiv S (baseChangePointEquiv W.abVar S
            ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ x)))) σ =
      Fb.map (twistMap σ ψ)
        (piRingPointEquiv Fb (fun σ : L →ₐ[ℚ] AlgebraicClosure ℚ ↦ Twist σ R)
          (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) R)
            (W.pointEquiv R (baseChangePointEquiv W.abVar R x))) σ)
  rw [baseChangePointEquiv_map, Restriction.pointEquiv_map]
  have h1 : Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) S)
      (Fb.map (Algebra.TensorProduct.map (AlgHom.id L L) (ψ.restrictScalars ℚ))
        (W.pointEquiv R (baseChangePointEquiv W.abVar R x))) =
      Fb.map (piMap (K := L) (fun σ => Twist σ R) (fun σ => twistMap σ ψ))
        (Fb.mapEquiv (splitEquiv (k := ℚ) (Ω := AlgebraicClosure ℚ) R)
          (W.pointEquiv R (baseChangePointEquiv W.abVar R x))) := by
    change Fb.map _ (Fb.map _ _) = Fb.map _ (Fb.map _ _)
    rw [← Fb.map_comp, ← Fb.map_comp]
    refine congrArg (fun f => Fb.map f _) ?_
    apply AlgHom.ext
    intro t
    exact splitHom_map ψ t
  rw [h1, piRingPointEquiv_map]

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
  sorry

end AV

end SectionConjecture
