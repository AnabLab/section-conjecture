import SectionConjecture.Foundations.WeilRestriction
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.AbelianVarieties.Power
import SectionConjecture.AbelianVarieties.Subvariety.ProductDimension
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.BaseChange
import Mathlib.FieldTheory.PrimitiveElement
import SectionConjecture.Foundations.AffinePoints

/-!
# Finite products of abelian varieties and the product of the conjugates

Section 7 (layerfinite.tex l.3–6) writes `J^{(i)}` for the conjugates of `J_X` under the
embeddings of the number field `K`, and Proposition 7.2 (`prop:generate`, l.67–80) puts
`C_{I,n} = ∏_{i∈I} F_n^{(i)} ⊂ (Res_{K/ℚ} F_n)_{ℚ̄}`, the missing coordinates being zero.
This rests on `(Res_{K/ℚ} F)_{ℚ̄} ≅ ∏_σ F^σ`, which also underlies (`eq:big`, l.114–118).

* `prod_dim`: the binary product `SAV.AbVar.prod` (`AbelianVarieties/Product.lean`) has the sum
  of the dimensions.
* `SAV.AbVar.pi`: the product of a finite family of abelian varieties, with
  `piPointEquiv : (∏ᵢ Aᵢ)(L) ≃ ∏ᵢ Aᵢ(L)`, natural in `L`, and `pi_dim`.
* `baseChangePointEquiv`: `A_k(L) ≃ A(L)` for every `k`-algebra `L`.
* `SAV.AbVar.conj F σ`: the conjugate `F^σ = F ×_{E,σ} Ω` for an embedding `σ : E →ₐ[k] Ω`,
  and `SAV.AbVar.conjProd k F Ω = ∏_σ F^σ`, of dimension `[E : k] · dim F` when `Ω` is
  algebraically closed and `E/k` separable (`conjProd_dim_eq_finrank`).
* `piRingPointEquiv`: `A(∏ᵢ Rᵢ) ≃ ∏ᵢ A(Rᵢ)` for a finite product of rings.
* `splitEquiv`: `E ⊗_k L ≃ ∏_σ L` for an algebra `L` over an algebraically closed `Ω`, `E/k`
  finite separable (Dedekind's independence of characters).
* `Weil.Restriction.conjPointEquiv`: the points of (`eq:big`),
  `(Res_{E/k} F)_Ω(L) ≃ (∏_σ F^σ)(L)` for every `Ω`-algebra `L`, natural in `L`
  (`conjPointEquiv_map`).
* `Weil.Restriction.nonempty_baseChange_iso`: `(Res_{E/k} F)_Ω ≅ ∏_σ F^σ` as abelian varieties,
  from the points by `AffinePoints.iso`.
-/

open CategoryTheory AlgebraicGeometry Limits SAV MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety (trivial isTerminalTrivialToOver dim_trivial)
open scoped MonObj TensorProduct

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k]

/-! ### The dimension of a binary product -/

/-- The product of two abelian varieties has the sum of their dimensions (Prop 7.2,
layerfinite.tex l.67–80). -/
theorem prod_dim (A B : AbVar k) : (A.prod B).dim = A.dim + B.dim := by
  have : AlgebraicGeometry.IsIntegral A.sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton A.sch.hom
  have : AlgebraicGeometry.IsIntegral B.sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton B.sch.hom
  have : AlgebraicGeometry.IsIntegral (A.prod B).sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A.prod B).sch.hom
  obtain ⟨R, _, _, _, r, hr⟩ := Subvariety.has_chart A.sch
  obtain ⟨S, _, _, _, s, hs⟩ := Subvariety.has_chart B.sch
  have := SAV.finiteType_patch r
  have := SAV.finiteType_patch s
  have := Algebra.FiniteType.isNoetherianRing k R
  have hopen : IsOpenImmersion (r ⊗ₘ s).left := by
    rw [Over.tensorHom_left]
    exact IsOpenImmersion.pullbackMap hr hs r.w.symm s.w.symm
  have hspec : IsOpenImmersion (specProd k R S).left := by
    rw [specProd_left]
    infer_instance
  let j : spec k (TensorProduct k R S) ⟶ (A.prod B).sch := specProd k R S ≫ (r ⊗ₘ s)
  have : IsOpenImmersion j.left := IsOpenImmersion.comp (specProd k R S).left (r ⊗ₘ s).left
  change topologicalKrullDim (A.prod B).sch.left =
    topologicalKrullDim A.sch.left + topologicalKrullDim B.sch.left
  rw [Subvariety.chart_dimension j, Subvariety.chart_dimension r, Subvariety.chart_dimension s]
  exact TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType R S

/-! ### Finite products -/

/-- The trivial abelian variety, the empty product. -/
abbrev unit (k : Type) [Field k] : AbVar k := ofTC (trivial k)

theorem unit_dim : (unit k).dim = 0 := dim_trivial k

instance unit_point_subsingleton (L : Type) [CommRing L] [Algebra k L] :
    Subsingleton ((unit k).Point L) where
  allEq a b := congrArg Additive.ofMul ((isTerminalTrivialToOver k).hom_ext
    (Additive.toMul a) (Additive.toMul b))

/-- The product `A 0 × (A 1 × (⋯ × 1))` of a family indexed by `Fin n`. -/
def piFin : (n : ℕ) → (Fin n → AbVar k) → AbVar k
  | 0, _ => unit k
  | n + 1, A => (A 0).prod (piFin n fun i => A i.succ)
termination_by structural n => n

/-- Splitting off the first coordinate of a tuple. -/
private def consSplit {n : ℕ} (P : Fin (n + 1) → Type) [∀ i, AddCommGroup (P i)] :
    (∀ i, P i) ≃+ P 0 × ∀ i : Fin n, P i.succ where
  toEquiv := (Fin.consEquiv P).symm
  map_add' _ _ := rfl

/-- The points of `∏_{i<n} Aᵢ` are the tuples of points. -/
def piFinPointEquiv (L : Type) [CommRing L] [Algebra k L] :
    (n : ℕ) → (A : Fin n → AbVar k) → (piFin n A).Point L ≃+ ∀ i, (A i).Point L
  | 0, _ => {
      toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => @Subsingleton.elim _ (unit_point_subsingleton L) _ _
      right_inv := fun _ => funext fun i => i.elim0
      map_add' := fun _ _ => funext fun i => i.elim0 }
  | n + 1, A =>
    (prodEquiv (A 0) (piFin n fun i => A i.succ) L).trans
      (((AddEquiv.refl _).prodCongr (piFinPointEquiv L n fun i => A i.succ)).trans
        (consSplit fun i => (A i).Point L).symm)
termination_by structural n => n

theorem prodEquiv_map {A B : AbVar k} {L M : Type} [CommRing L] [Algebra k L] [CommRing M]
    [Algebra k M] (φ : L →ₐ[k] M) (x : (A.prod B).Point L) :
    prodEquiv A B M ((A.prod B).map φ x) =
      (A.map φ (prodEquiv A B L x).1, B.map φ (prodEquiv A B L x).2) := by
  obtain ⟨⟨y, z⟩, rfl⟩ := (prodEquiv A B L).symm.surjective x
  rw [prodEquiv_symm, map_prodPoint, prodEquiv_prodPoint, prodEquiv_prodPoint]

section

variable {L : Type} [CommRing L] [Algebra k L] {n : ℕ} (A : Fin (n + 1) → AbVar k)
  (x : ((A 0).prod (piFin n fun i => A i.succ)).Point L)

theorem piFinPointEquiv_zero :
    piFinPointEquiv L (n + 1) A x 0 = (prodEquiv (A 0) (piFin n fun i => A i.succ) L x).1 :=
  rfl

theorem piFinPointEquiv_succ (i : Fin n) :
    piFinPointEquiv L (n + 1) A x i.succ =
      piFinPointEquiv L n (fun i => A i.succ)
        (prodEquiv (A 0) (piFin n fun i => A i.succ) L x).2 i :=
  rfl

end

/-- The identification of the points of `∏_{i<n} Aᵢ` is natural in `L`. -/
theorem piFinPointEquiv_map {L M : Type} [CommRing L] [Algebra k L] [CommRing M] [Algebra k M]
    (φ : L →ₐ[k] M) :
    (n : ℕ) → (A : Fin n → AbVar k) → (x : (piFin n A).Point L) →
      piFinPointEquiv M n A ((piFin n A).map φ x) =
        fun i => (A i).map φ (piFinPointEquiv L n A x i)
  | 0, _, _ => funext fun i => i.elim0
  | n + 1, A, x => by
    change ((A 0).prod (piFin n fun i => A i.succ)).Point L at x
    change piFinPointEquiv M (n + 1) A (((A 0).prod (piFin n fun i => A i.succ)).map φ x) = _
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [piFinPointEquiv_zero, piFinPointEquiv_zero]
      exact congrArg Prod.fst (prodEquiv_map φ x)
    · rw [piFinPointEquiv_succ, piFinPointEquiv_succ]
      rw [prodEquiv_map, piFinPointEquiv_map φ n]

theorem piFin_dim : (n : ℕ) → (A : Fin n → AbVar k) → (piFin n A).dim = ∑ i, (A i).dim
  | 0, _ => by rw [Finset.univ_eq_empty, Finset.sum_empty]; exact unit_dim
  | n + 1, A => by
    rw [Fin.sum_univ_succ, ← piFin_dim n fun i => A i.succ]
    exact prod_dim _ _

variable {J : Type} [Fintype J]

/-- The product `∏ᵢ Aᵢ` of a finite family of abelian varieties over `k`, as an abelian variety
(Prop 7.2, layerfinite.tex l.67–80). -/
def _root_.SAV.AbVar.pi (A : J → AbVar k) : AbVar k :=
  piFin (Fintype.card J) fun i => A ((Fintype.equivFin J).symm i)

/-- Reindexing a tuple along `Fin (card J) ≃ J`. -/
private def reindex (P : J → Type) [∀ i, AddCommGroup (P i)] :
    (∀ i : Fin (Fintype.card J), P ((Fintype.equivFin J).symm i)) ≃+ ∀ i, P i :=
  AddEquiv.symm
    { toEquiv := (Equiv.piCongrLeft P (Fintype.equivFin J).symm).symm
      map_add' := fun _ _ => rfl }

private theorem reindex_apply (P : J → Type) [∀ i, AddCommGroup (P i)]
    (f : ∀ i : Fin (Fintype.card J), P ((Fintype.equivFin J).symm i)) (j : Fin (Fintype.card J)) :
    reindex P f ((Fintype.equivFin J).symm j) = f j :=
  Equiv.piCongrLeft_apply_apply P _ f j

/-- **Points of a finite product**: `(∏ᵢ Aᵢ)(L) ≃ ∏ᵢ Aᵢ(L)`, for every `k`-algebra `L`. -/
def piPointEquiv (A : J → AbVar k) (L : Type) [CommRing L] [Algebra k L] :
    (AbVar.pi A).Point L ≃+ ∀ i, (A i).Point L :=
  (piFinPointEquiv L _ _).trans (reindex fun i => (A i).Point L)

/-- The identification of the points of a product is natural in `L`. -/
theorem piPointEquiv_map (A : J → AbVar k) {L M : Type} [CommRing L] [Algebra k L] [CommRing M]
    [Algebra k M] (φ : L →ₐ[k] M) (x : (AbVar.pi A).Point L) (i : J) :
    piPointEquiv A M ((AbVar.pi A).map φ x) i = (A i).map φ (piPointEquiv A L x i) := by
  obtain ⟨j, rfl⟩ := (Fintype.equivFin J).symm.surjective i
  change reindex (J := J) (fun i => (A i).Point M)
      (piFinPointEquiv M _ _ ((piFin _ _).map φ x)) ((Fintype.equivFin J).symm j) =
    (A _).map φ (reindex (J := J) (fun i => (A i).Point L) (piFinPointEquiv L _ _ x)
      ((Fintype.equivFin J).symm j))
  rw [reindex_apply, reindex_apply]
  exact congrFun (piFinPointEquiv_map φ _ _ x) j

/-- A finite product has the sum of the dimensions. -/
theorem pi_dim (A : J → AbVar k) : (AbVar.pi A).dim = ∑ i, (A i).dim := by
  rw [AbVar.pi, piFin_dim]
  exact Fintype.sum_equiv (Fintype.equivFin J).symm _ _ fun _ => rfl

/-! ### Points of a base change over any algebra -/

section BaseChange

variable {K : Type} [Field K] [Algebra K k] (A : AbVar K)
  (L : Type) [CommRing L] [Algebra K L] [Algebra k L] [IsScalarTower K k L]

private def specTowerIso : spec K L ≅ (Over.map (spec K k).hom).obj (spec k L) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ ((spec k L).hom ≫ (spec K k).hom) = (spec K L).hom
    rw [Category.id_comp]
    exact (specMap (IsScalarTower.toAlgHom K k L)).w)

private def precomposeMulEquiv {S : Scheme.{0}} {U V Z : Over S} [GrpObj Z]
    (e : U ≅ V) : (V ⟶ Z) ≃* (U ⟶ Z) where
  toFun x := e.hom ≫ x
  invFun x := e.inv ≫ x
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := MonObj.comp_mul _ _ _

/-- **Points of a base change**: `A_k(L) ≃ A(L)` for every `k`-algebra `L` (§7, the conjugates
`J^{(i)}`, layerfinite.tex l.5). -/
def baseChangePointEquiv : (A.baseChange k).Point L ≃+ A.Point L :=
  ((TauCeti.GroupScheme.baseChangePointMulEquiv (spec K k).hom (Grp.mk A.sch)
    (spec k L)).trans (precomposeMulEquiv (specTowerIso (K := K) (k := k) (L := L)))).toAdditive

theorem baseChangePointEquiv_left (x : (A.baseChange k).Point L) :
    (Additive.toMul (baseChangePointEquiv A L x)).left =
      (Additive.toMul x).left ≫ pullback.fst A.sch.hom (spec K k).hom := by
  change 𝟙 (Spec (.of L)) ≫ ((Additive.toMul x).left ≫
    pullback.fst A.sch.hom (spec K k).hom) = _
  rw [Category.id_comp]

/-- The identification of the points of a base change is natural in `L`. -/
theorem baseChangePointEquiv_map {M : Type} [CommRing M] [Algebra K M] [Algebra k M]
    [IsScalarTower K k M] (φ : L →ₐ[k] M) (x : (A.baseChange k).Point L) :
    baseChangePointEquiv A M ((A.baseChange k).map φ x) =
      A.map (φ.restrictScalars K) (baseChangePointEquiv A L x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [baseChangePointEquiv_left]
  change ((specMap φ).left ≫ (Additive.toMul x).left) ≫ pullback.fst A.sch.hom (spec K k).hom =
    (specMap (φ.restrictScalars K)).left ≫ (Additive.toMul (baseChangePointEquiv A L x)).left
  rw [baseChangePointEquiv_left]
  exact Category.assoc _ _ _

end BaseChange

section BaseChangePoints

variable {K k L : Type} [Field K] [Field k] [Algebra K k] [Field L]
  [Algebra K L] [Algebra k L] [IsScalarTower K k L]

/-- The point equivalence for a base change recovers the original point. -/
theorem baseChangePointEquiv_toBaseChange (A : AbVar K) (y : A.Point L) :
    baseChangePointEquiv A L (toBaseChange (k := k) A y) = y := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [baseChangePointEquiv_left]
  exact toBaseChange_fst A y

end BaseChangePoints

/-! ### Conjugates and their product -/

section Conjugates

variable {E Ω : Type} [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]

/-- The conjugate `F^σ = F ×_{E,σ} Ω` of an abelian variety `F/E` under an embedding
`σ : E → Ω` over `k` (layerfinite.tex l.5, the `J^{(i)}`). -/
def _root_.SAV.AbVar.conj (F : AbVar E) (σ : E →ₐ[k] Ω) : AbVar Ω :=
  letI := σ.toRingHom.toAlgebra
  F.baseChange Ω

/-- A conjugate has the same dimension. -/
theorem conj_dim (F : AbVar E) (σ : E →ₐ[k] Ω) : (F.conj σ).dim = F.dim :=
  letI := σ.toRingHom.toAlgebra
  baseChange_dim F

/-- Points of a conjugate `F^σ` over an `Ω`-algebra `L` are the points of `F` over `L`, an
`E`-algebra through `σ`. -/
def conjPointEquiv (F : AbVar E) (σ : E →ₐ[k] Ω) (L : Type) [CommRing L] [Algebra Ω L] :
    letI := ((algebraMap Ω L).comp σ.toRingHom).toAlgebra
    (F.conj σ).Point L ≃+ F.Point L :=
  letI := σ.toRingHom.toAlgebra
  letI := ((algebraMap Ω L).comp σ.toRingHom).toAlgebra
  haveI : IsScalarTower E Ω L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  baseChangePointEquiv F L

variable (k) in
/-- The product `∏_σ F^σ` of the conjugates of `F/E` over the embeddings `σ : E →ₐ[k] Ω`
(Prop 7.2, `C_{I,n}` with `I` all embeddings, layerfinite.tex l.67–80). -/
def _root_.SAV.AbVar.conjProd (F : AbVar E) (Ω : Type) [Field Ω] [Algebra k Ω]
    [FiniteDimensional k E] : AbVar Ω :=
  AbVar.pi fun σ : E →ₐ[k] Ω => F.conj σ

variable [FiniteDimensional k E]

/-- Points of the product of the conjugates. -/
def conjProdPointEquiv (F : AbVar E) (L : Type) [CommRing L] [Algebra Ω L] :
    (F.conjProd k Ω).Point L ≃+ ∀ σ : E →ₐ[k] Ω, (F.conj σ).Point L :=
  piPointEquiv _ L

theorem conjProd_dim (F : AbVar E) :
    (F.conjProd k Ω).dim = Fintype.card (E →ₐ[k] Ω) • F.dim := by
  rw [AbVar.conjProd, pi_dim]
  simp only [conj_dim, Finset.sum_const, Finset.card_univ]

/-- Over an algebraically closed `Ω` and for separable `E/k`, the product of the conjugates
has dimension `[E : k] · dim F` (`eq:big`, layerfinite.tex l.114–118). -/
theorem conjProd_dim_eq_finrank [IsAlgClosed Ω] [Algebra.IsSeparable k E] (F : AbVar E) :
    (F.conjProd k Ω).dim = Module.finrank k E • F.dim := by
  rw [conjProd_dim, AlgHom.card]

end Conjugates

/-! ### Points over a finite product of rings -/

section PiRing

variable {K : Type} [Field K] (A : AbVar K) {I : Type} [Finite I] (R : I → Type)
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]

theorem specMap_left {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (f : S →ₐ[K] T) : (specMap f).left = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

omit [Finite I] in
private theorem eval_sigmaSpec (i : I) :
    Sigma.ι _ i ≫ sigmaSpec (fun i => CommRingCat.of (R i)) =
      (specMap (Pi.evalAlgHom K R i)).left :=
  ι_sigmaSpec _ i

private theorem pi_injective :
    Function.Injective (AddMonoidHom.pi fun i => A.map (Pi.evalAlgHom K R i)) := by
  intro x y h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [← cancel_epi (sigmaSpec fun i => CommRingCat.of (R i))]
  refine Sigma.hom_ext _ _ fun i => ?_
  have hi := congrArg (fun z => (Additive.toMul z).left) (congrFun h i)
  change ((specMap (Pi.evalAlgHom K R i)) ≫ Additive.toMul x).left =
    ((specMap (Pi.evalAlgHom K R i)) ≫ Additive.toMul y).left at hi
  rw [Over.comp_left, Over.comp_left, ← eval_sigmaSpec] at hi
  simpa only [Category.assoc] using hi

private theorem pi_surjective :
    Function.Surjective (AddMonoidHom.pi fun i => A.map (Pi.evalAlgHom K R i)) := by
  intro y
  let s := sigmaSpec fun i => CommRingCat.of (R i)
  let g : Spec (.of (∀ i, R i)) ⟶ A.sch.left :=
    inv s ≫ Sigma.desc fun i => (Additive.toMul (y i)).left
  have hg (i : I) : (specMap (Pi.evalAlgHom K R i)).left ≫ g = (Additive.toMul (y i)).left := by
    rw [← eval_sigmaSpec (K := K), Category.assoc]
    change Sigma.ι _ i ≫ s ≫ inv s ≫ _ = _
    rw [IsIso.hom_inv_id_assoc, Sigma.ι_comp_desc]
  have hw : g ≫ A.sch.hom = (spec K (∀ i, R i)).hom := by
    rw [← cancel_epi s]
    refine Sigma.hom_ext _ _ fun i => ?_
    change Sigma.ι _ i ≫ s ≫ g ≫ A.sch.hom = Sigma.ι _ i ≫ s ≫ (spec K (∀ i, R i)).hom
    have hs : Sigma.ι _ i ≫ s = (specMap (Pi.evalAlgHom K R i)).left := eval_sigmaSpec R i
    simp only [← Category.assoc]
    rw [hs, hg i]
    exact (Over.w (show spec K (R i) ⟶ A.sch from Additive.toMul (y i))).trans
      (Over.w (specMap (Pi.evalAlgHom K R i))).symm
  refine ⟨Additive.ofMul (Over.homMk g hw), funext fun i => ?_⟩
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  exact hg i

/-- **Points over a finite product of rings**: `A(∏ᵢ Rᵢ) ≃ ∏ᵢ A(Rᵢ)`, by the projections.
It splits `F(K ⊗_ℚ ℚ̄)` into the points of the conjugates (`eq:big`, layerfinite.tex
l.114–118). -/
def piRingPointEquiv : A.Point (∀ i, R i) ≃+ ∀ i, A.Point (R i) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun i => A.map (Pi.evalAlgHom K R i))
    ⟨pi_injective A R, pi_surjective A R⟩

theorem piRingPointEquiv_apply (x : A.Point (∀ i, R i)) (i : I) :
    piRingPointEquiv A R x i = A.map (Pi.evalAlgHom K R i) x := rfl

/-- The coordinatewise map `∏ᵢ Rᵢ → ∏ᵢ R'ᵢ`. -/
def piMap {R' : I → Type} [∀ i, CommRing (R' i)] [∀ i, Algebra K (R' i)]
    (f : ∀ i, R i →ₐ[K] R' i) : (∀ i, R i) →ₐ[K] ∀ i, R' i :=
  AlgHom.pi fun i => (f i).comp (Pi.evalAlgHom K R i)

/-- The splitting of points over a product of rings is natural. -/
theorem piRingPointEquiv_map {R' : I → Type} [∀ i, CommRing (R' i)] [∀ i, Algebra K (R' i)]
    (f : ∀ i, R i →ₐ[K] R' i) (x : A.Point (∀ i, R i)) (i : I) :
    piRingPointEquiv A R' (A.map (piMap R f) x) i = A.map (f i) (piRingPointEquiv A R x i) := by
  rw [piRingPointEquiv_apply, piRingPointEquiv_apply, ← A.map_comp, ← A.map_comp]
  rfl

end PiRing

/-! ### `E ⊗_k L` as a product of copies of `L` -/

section Split

variable {E Ω : Type} [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]

/-- An `Ω`-algebra `L`, made an `E`-algebra through the embedding `σ : E → Ω`. -/
def Twist (_σ : E →ₐ[k] Ω) (L : Type) : Type := L

variable (σ : E →ₐ[k] Ω) (L : Type) [CommRing L] [Algebra k L] [Algebra Ω L]
  [IsScalarTower k Ω L]

instance : CommRing (Twist σ L) := inferInstanceAs (CommRing L)

instance : Algebra Ω (Twist σ L) := inferInstanceAs (Algebra Ω L)

instance : Algebra k (Twist σ L) := inferInstanceAs (Algebra k L)

instance twistAlgebra : Algebra E (Twist σ L) := ((algebraMap Ω L).comp σ.toRingHom).toAlgebra

omit [Algebra k L] [IsScalarTower k Ω L] in
theorem twist_algebraMap (e : E) :
    algebraMap E (Twist σ L) e = (algebraMap Ω L (σ e) : L) := rfl

instance : IsScalarTower k E (Twist σ L) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k L c = algebraMap Ω L (σ (algebraMap k E c))
    rw [σ.commutes, ← IsScalarTower.algebraMap_apply]

/-- `σ` makes `Ω` an `E`-algebra. -/
abbrev conjAlgebra : Algebra E Ω := σ.toRingHom.toAlgebra

/-- Points of `F^σ` over `L` are points of `F` over `L`, through `σ`. -/
def conjTwistEquiv (F : AbVar E) : (F.conj σ).Point L ≃+ F.Point (Twist σ L) :=
  letI := conjAlgebra σ
  haveI : IsScalarTower E Ω (Twist σ L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  baseChangePointEquiv (k := Ω) (K := E) F (Twist σ L)

/-- `L → Twist σ L`, as a `k`-algebra map. -/
def toTwist : L →ₐ[k] Twist σ L where
  toRingHom := RingHom.id L
  commutes' _ := rfl

variable [FiniteDimensional k E]

/-- `e ⊗ l ↦ (σ(e) l)_σ`. -/
def splitHom : E ⊗[k] L →ₐ[E] ∀ σ : E →ₐ[k] Ω, Twist σ L :=
  Algebra.TensorProduct.lift (Algebra.ofId E _) (AlgHom.pi fun σ => toTwist σ L)
    fun _ _ => Commute.all _ _

omit [FiniteDimensional k E] in
theorem splitHom_tmul (e : E) (l : L) (σ : E →ₐ[k] Ω) :
    splitHom (k := k) L (e ⊗ₜ l) σ = (algebraMap Ω L (σ e) * l : L) :=
  rfl

theorem splitHom_bijective [IsAlgClosed Ω] [Algebra.IsSeparable k E] :
    Function.Bijective (splitHom (k := k) (E := E) (Ω := Ω) L) := by
  classical
  let J := E →ₐ[k] Ω
  have hcard : Fintype.card J = Module.finrank k E := AlgHom.card k E Ω
  let b : Module.Basis J k E :=
    (Module.finBasisOfFinrankEq k E hcard.symm).reindex (Fintype.equivFin J).symm
  let M : Matrix J J Ω := fun σ j => σ (b j)
  have hM : IsUnit M := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    have h := linearIndependent_toLinearMap k E Ω
    have := h.map' (b.constr Ω).symm.toLinearMap (b.constr Ω).symm.ker
    convert this using 1
    funext σ j
    simp [M, Module.Basis.constr_symm_apply, Matrix.row]
  let M' : Matrix J J L := M.map (algebraMap Ω L)
  have hM' : IsUnit M' := hM.map (algebraMap Ω L).mapMatrix
  obtain ⟨u, hu⟩ := hM'
  have hmul : Function.Bijective (fun c : J → L => Matrix.mulVec M' c) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun c => Matrix.mulVec (↑u⁻¹ : Matrix J J L) c,
      fun c => ?_, fun c => ?_⟩
    · simp only [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec]
    · simp only [Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]
  let T : (J → L) → E ⊗[k] L := fun c => ∑ j, b j ⊗ₜ c j
  have hT : Function.Bijective T := by
    have he : T = TensorProduct.comm k L E ∘ (Algebra.TensorProduct.basis L b).equivFun.symm := by
      funext c
      simp only [T, Function.comp_apply, Module.Basis.equivFun_symm_apply,
        Algebra.TensorProduct.basis_repr_symm_apply', map_sum, TensorProduct.comm_tmul]
    rw [he]
    exact (TensorProduct.comm k L E).bijective.comp
      (Algebra.TensorProduct.basis L b).equivFun.symm.bijective
  have hcomp : splitHom (k := k) (E := E) (Ω := Ω) L ∘ T = fun c => Matrix.mulVec M' c := by
    funext c σ
    simp only [T, Function.comp_apply, map_sum, Finset.sum_apply, splitHom_tmul]
    rfl
  exact (Function.Bijective.of_comp_iff _ hT).mp (hcomp ▸ hmul)

/-- **`E ⊗_k L ≃ ∏_σ L`** for an algebra `L` over an algebraically closed `Ω ⊇ k` and separable
`E/k` (`eq:big`, layerfinite.tex l.114–118). -/
def splitEquiv [IsAlgClosed Ω] [Algebra.IsSeparable k E] :
    E ⊗[k] L ≃ₐ[E] ∀ σ : E →ₐ[k] Ω, Twist σ L :=
  AlgEquiv.ofBijective (splitHom L) (splitHom_bijective L)

variable {L} {M : Type} [CommRing M] [Algebra k M] [Algebra Ω M] [IsScalarTower k Ω M]

/-- An `Ω`-algebra map `L → M` as an `E`-algebra map `Twist σ L → Twist σ M`. -/
def twistMap (φ : L →ₐ[Ω] M) : Twist σ L →ₐ[E] Twist σ M where
  toRingHom := φ.toRingHom
  commutes' e := φ.commutes (σ e)

omit [FiniteDimensional k E] in
/-- The splitting `E ⊗_k L ≃ ∏_σ L` is natural in `L`. -/
theorem splitHom_map (φ : L →ₐ[Ω] M) (t : E ⊗[k] L) :
    splitHom (Ω := Ω) M (Algebra.TensorProduct.map (AlgHom.id E E) (φ.restrictScalars k) t) =
      piMap (K := E) (fun σ => Twist σ L) (fun σ => twistMap σ φ) (splitHom L t) := by
  have h : (splitHom (Ω := Ω) M).comp
      (Algebra.TensorProduct.map (AlgHom.id E E) (φ.restrictScalars k)) =
      (piMap (K := E) (fun σ => Twist σ L) (fun σ => twistMap σ φ)).comp (splitHom L) := by
    apply Algebra.TensorProduct.ext'
    intro e l
    funext σ
    change splitHom (Ω := Ω) M (e ⊗ₜ φ l) σ = φ (splitHom (Ω := Ω) L (e ⊗ₜ l) σ)
    rw [splitHom_tmul, splitHom_tmul, map_mul, AlgHom.commutes]
  exact congrArg (fun g : E ⊗[k] L →ₐ[E] _ => g t) h

omit [FiniteDimensional k E] [Algebra k L] [IsScalarTower k Ω L] [Algebra k M]
  [IsScalarTower k Ω M] in
/-- The identification of points of a conjugate is natural. -/
theorem conjTwistEquiv_map (F : AbVar E) (φ : L →ₐ[Ω] M) (x : (F.conj σ).Point L) :
    conjTwistEquiv σ M F ((F.conj σ).map φ x) = F.map (twistMap σ φ) (conjTwistEquiv σ L F x) :=
  letI := conjAlgebra σ
  haveI h1 : IsScalarTower E Ω (Twist σ L) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI h2 : IsScalarTower E Ω (Twist σ M) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  @baseChangePointEquiv_map Ω _ E _ (conjAlgebra σ) F (Twist σ L) _ (twistAlgebra σ L) _
    h1 (Twist σ M) _ (twistAlgebra σ M) _ h2 φ x

omit [FiniteDimensional k E] [Algebra k L] [IsScalarTower k Ω L] [Algebra k M]
  [IsScalarTower k Ω M] in
/-- The inverse identification of points of a conjugate is natural. -/
theorem conjTwistEquiv_symm_map (F : AbVar E) (φ : L →ₐ[Ω] M) (y : F.Point (Twist σ L)) :
    (conjTwistEquiv σ M F).symm (F.map (twistMap σ φ) y) =
      (F.conj σ).map φ ((conjTwistEquiv σ L F).symm y) := by
  apply (conjTwistEquiv σ M F).injective
  rw [AddEquiv.apply_symm_apply, conjTwistEquiv_map, AddEquiv.apply_symm_apply]

end Split

end

end SectionConjecture.AV

namespace SectionConjecture.Weil.Restriction

open SectionConjecture.AV

variable {k E Ω : Type} [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]
  [FiniteDimensional k E] [Algebra.IsSeparable k E] {F : AbVar E}

/-- **Points of (`eq:big`)**: for every algebra `L` over an algebraically closed `Ω ⊇ k`,
`(Res_{E/k} F)(L) ≃ ∏_σ F^σ(L)`, through `F(E ⊗_k L) ≃ ∏_σ F(L)` (Prop 7.2, layerfinite.tex
l.67–80 and l.114–118). -/
noncomputable def conjPointEquiv [IsAlgClosed Ω] (W : Restriction k E F) (L : Type) [CommRing L]
    [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L] :
    (W.abVar.baseChange Ω).Point L ≃+ (F.conjProd k Ω).Point L :=
  (baseChangePointEquiv W.abVar L).trans <| (W.pointEquiv L).trans <|
    (F.mapEquiv (splitEquiv (k := k) (Ω := Ω) L)).trans <|
      (piRingPointEquiv F fun σ : E →ₐ[k] Ω => Twist σ L).trans <|
        (AddEquiv.piCongrRight fun σ => (conjTwistEquiv σ L F).symm).trans
          (conjProdPointEquiv F L).symm

omit [Algebra.IsSeparable k E] in
/-- The points of the product of the conjugates, natural in `L`. -/
theorem conjProdPointEquiv_symm_map {L M : Type} [CommRing L] [Algebra Ω L] [CommRing M]
    [Algebra Ω M] (φ : L →ₐ[Ω] M) (y : ∀ σ : E →ₐ[k] Ω, (F.conj σ).Point L) :
    (conjProdPointEquiv F M).symm (fun σ => (F.conj σ).map φ (y σ)) =
      (F.conjProd k Ω).map φ ((conjProdPointEquiv F L).symm y) := by
  apply (conjProdPointEquiv F M).injective
  rw [AddEquiv.apply_symm_apply]
  funext σ
  change _ = piPointEquiv _ M ((AbVar.pi _).map φ ((piPointEquiv _ L).symm y)) σ
  rw [piPointEquiv_map]
  rw [AddEquiv.apply_symm_apply]

/-- The points of (`eq:big`) are natural in the `Ω`-algebra `L`. -/
theorem conjPointEquiv_map [IsAlgClosed Ω] (W : Restriction k E F) {L M : Type} [CommRing L]
    [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L] [CommRing M] [Algebra k M] [Algebra Ω M]
    [IsScalarTower k Ω M] (φ : L →ₐ[Ω] M) (x : (W.abVar.baseChange Ω).Point L) :
    W.conjPointEquiv M ((W.abVar.baseChange Ω).map φ x) =
      (F.conjProd k Ω).map φ (W.conjPointEquiv L x) := by
  simp only [conjPointEquiv, AddEquiv.trans_apply]
  rw [baseChangePointEquiv_map, Restriction.pointEquiv_map]
  have h1 : F.mapEquiv (splitEquiv (k := k) (Ω := Ω) M)
      (F.map (Algebra.TensorProduct.map (AlgHom.id E E) (φ.restrictScalars k))
        (W.pointEquiv L (baseChangePointEquiv W.abVar L x))) =
      F.map (piMap (K := E) (fun σ => Twist σ L) (fun σ => twistMap σ φ))
        (F.mapEquiv (splitEquiv (k := k) (Ω := Ω) L)
          (W.pointEquiv L (baseChangePointEquiv W.abVar L x))) := by
    change F.map _ (F.map _ _) = F.map _ (F.map _ _)
    rw [← F.map_comp, ← F.map_comp]
    refine congrArg (fun f => F.map f _) ?_
    apply AlgHom.ext
    intro t
    exact splitHom_map φ t
  rw [h1, ← conjProdPointEquiv_symm_map]
  refine congrArg (conjProdPointEquiv F M).symm ?_
  funext σ
  rw [AddEquiv.piCongrRight_apply, AddEquiv.piCongrRight_apply, piRingPointEquiv_map,
    conjTwistEquiv_symm_map]

/-- `conjPointEquiv` on morphisms from affine schemes over `Spec Ω`. -/
noncomputable def pointsEquiv [IsAlgClosed Ω] (W : Restriction k E F) (L : Type) [CommRing L]
    [Algebra Ω L] :
    (spec Ω L ⟶ (W.abVar.baseChange Ω).sch) ≃ (spec Ω L ⟶ (F.conjProd k Ω).sch) :=
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  haveI : IsScalarTower k Ω L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  Additive.ofMul.trans ((W.conjPointEquiv L).toEquiv.trans Additive.toMul)

section Points

variable [IsAlgClosed Ω] (W : Restriction k E F) (L : Type) [CommRing L] [Algebra Ω L]


theorem pointsEquiv_mul (p q : spec Ω L ⟶ (W.abVar.baseChange Ω).sch) :
    pointsEquiv (Ω := Ω) W L (p * q) = pointsEquiv (Ω := Ω) W L p * pointsEquiv (Ω := Ω) W L q :=
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  haveI : IsScalarTower k Ω L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  congrArg Additive.toMul ((W.conjPointEquiv L).map_add (Additive.ofMul p) (Additive.ofMul q))


theorem pointsEquiv_symm_mul (p q : spec Ω L ⟶ (F.conjProd k Ω).sch) :
    (pointsEquiv (Ω := Ω) W L).symm (p * q) =
      (pointsEquiv (Ω := Ω) W L).symm p * (pointsEquiv (Ω := Ω) W L).symm q :=
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  haveI : IsScalarTower k Ω L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  congrArg Additive.toMul
    ((W.conjPointEquiv L).symm.map_add (Additive.ofMul p) (Additive.ofMul q))

theorem pointsEquiv_one : pointsEquiv (Ω := Ω) W L 1 = 1 :=
  (MonoidHom.mk' (pointsEquiv (Ω := Ω) W L) (pointsEquiv_mul W L)).map_one

theorem pointsEquiv_symm_one : (pointsEquiv (Ω := Ω) W L).symm 1 = 1 :=
  (MonoidHom.mk' (pointsEquiv (Ω := Ω) W L).symm (pointsEquiv_symm_mul W L)).map_one

end Points

theorem isNat_pointsEquiv [IsAlgClosed Ω] (W : Restriction k E F) :
    AffinePoints.IsNat fun L _ _ => pointsEquiv (Ω := Ω) W L :=
  AffinePoints.isNat_of_specMap fun L M _ _ _ _ f p =>
    letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
    haveI : IsScalarTower k Ω L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra k M := ((algebraMap Ω M).comp (algebraMap k Ω)).toAlgebra
    haveI : IsScalarTower k Ω M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    congrArg Additive.toMul (W.conjPointEquiv_map f (Additive.ofMul p))

/-- The product isomorphism for Weil restriction induces the conjugate comparison on
all affine points. -/
theorem exists_baseChange_iso_with_points [IsAlgClosed Ω] (W : Restriction k E F) :
    ∃ e : (W.abVar.baseChange Ω).toTC ≅ (F.conjProd k Ω).toTC,
      ∀ (L : Type) [CommRing L] [Algebra Ω L]
        (x : spec Ω L ⟶ (W.abVar.baseChange Ω).sch),
        x ≫ TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom e.hom = W.pointsEquiv L x := by
  let e := AffinePoints.iso (fun L _ _ => pointsEquiv (Ω := Ω) W L) (isNat_pointsEquiv (Ω := Ω) W)
  have hom1 := AffinePoints.one_comp (e := e.hom) fun L _ _ => by
    rw [AffinePoints.comp_iso_hom]
    exact pointsEquiv_one (Ω := Ω) W L
  have hom2 := AffinePoints.mul_comp (e := e.hom) fun L _ _ p q => by
    rw [AffinePoints.comp_iso_hom, AffinePoints.comp_iso_hom, AffinePoints.comp_iso_hom]
    exact pointsEquiv_mul (Ω := Ω) W L p q
  have inv1 := AffinePoints.one_comp (e := e.inv) fun L _ _ => by
    rw [AffinePoints.comp_iso_inv]
    exact pointsEquiv_symm_one (Ω := Ω) W L
  have inv2 := AffinePoints.mul_comp (e := e.inv) fun L _ _ p q => by
    rw [AffinePoints.comp_iso_inv, AffinePoints.comp_iso_inv, AffinePoints.comp_iso_inv]
    exact pointsEquiv_symm_mul (Ω := Ω) W L p q
  let f : (W.abVar.baseChange Ω).toTC.toOver ⟶ (F.conjProd k Ω).toTC.toOver := e.hom
  let g : (F.conjProd k Ω).toTC.toOver ⟶ (W.abVar.baseChange Ω).toTC.toOver := e.inv
  refine ⟨{
    hom := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.mk' f hom1 hom2
    inv := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.mk' g inv1 inv2
    hom_inv_id := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_injective (by
      rw [TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_comp,
        TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_mk' f hom1 hom2,
        TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_mk' g inv1 inv2,
        TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_id]
      exact e.hom_inv_id)
    inv_hom_id := TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_injective (by
      rw [TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_comp,
        TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_mk' f hom1 hom2,
        TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_mk' g inv1 inv2,
        TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_id]
      exact e.inv_hom_id) }, ?_⟩
  intro L _ _ x
  change x ≫ TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom
    (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.mk' f hom1 hom2) = _
  exact (congrArg (x ≫ ·)
    (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom_mk' f hom1 hom2)).trans
      (AffinePoints.comp_iso_hom _ _ L x)

/-- **(`eq:big`)**: over an algebraically closed field `Ω`, the Weil restriction
`Res_{E/k} F` becomes the product of the conjugates `∏_σ F^σ` (Prop 7.2 and (`eq:big`),
layerfinite.tex l.67–80 and l.114–118). -/
theorem nonempty_baseChange_iso [IsAlgClosed Ω] (W : Restriction k E F) :
    Nonempty ((W.abVar.baseChange Ω).toTC ≅ (F.conjProd k Ω).toTC) := by
  obtain ⟨e, _⟩ := W.exists_baseChange_iso_with_points (Ω := Ω)
  exact ⟨e⟩

/-- For a rational point, the component of the Weil-restriction comparison at an
embedding is base change of the corresponding point over the original extension field. -/
theorem conjPointEquiv_rational [IsAlgClosed Ω] (W : Restriction k E F)
    (x : W.abVar.Point k) (σ : E →ₐ[k] Ω) :
    conjProdPointEquiv F Ω
        (W.conjPointEquiv Ω (toBaseChange (k := Ω) W.abVar (W.abVar.map (Algebra.ofId k Ω) x))) σ =
      (conjTwistEquiv σ Ω F).symm
        (F.map (Algebra.ofId E (Twist σ Ω)) (W.rationalEquiv x)) := by
  simp only [conjPointEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    baseChangePointEquiv_toBaseChange,
    AddEquiv.piCongrRight_apply]
  rw [pointEquiv_map, piRingPointEquiv_apply]
  congr 1
  change F.map _ (F.map _ (F.map _ (W.pointEquiv k x))) =
    F.map _ (F.map _ (W.pointEquiv k x))
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp]
  apply congrArg (fun u ↦ F.map u (W.pointEquiv k x))
  apply Algebra.TensorProduct.ext'
  intro a c
  change splitHom (k := k) (Ω := Ω) Ω (a ⊗ₜ[k] algebraMap k Ω c) σ =
    algebraMap E (Twist σ Ω) (Algebra.TensorProduct.rid k E E (a ⊗ₜ[k] c))
  rw [splitHom_tmul, Algebra.TensorProduct.rid_tmul]
  change algebraMap Ω Ω (σ a) * algebraMap k Ω c = algebraMap Ω Ω (σ (c • a))
  rw [Algebra.smul_def, map_mul, σ.commutes]
  simp [mul_comm]

end SectionConjecture.Weil.Restriction
