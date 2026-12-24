import SectionConjecture.Foundations.WeilRestriction
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.AbelianVarieties.Power
import SectionConjecture.AbelianVarieties.Subvariety.ProductDimension
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.BaseChange
import Mathlib.FieldTheory.PrimitiveElement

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
* `Weil.Restriction.nonempty_baseChange_iso`: `(Res_{E/k} F)_Ω ≅ ∏_σ F^σ` (stated; open).
-/

open CategoryTheory AlgebraicGeometry Limits SAV MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety (trivial isTerminalTrivialToOver dim_trivial)
open scoped MonObj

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

end

end SectionConjecture.AV

namespace SectionConjecture.Weil.Restriction

open SectionConjecture.AV

variable {k E Ω : Type} [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]
  [FiniteDimensional k E] [Algebra.IsSeparable k E] {F : AbVar E}

/-- **(`eq:big`)**: over an algebraically closed field `Ω`, the Weil restriction
`Res_{E/k} F` becomes the product of the conjugates `∏_σ F^σ` (Prop 7.2 and (`eq:big`),
layerfinite.tex l.67–80 and l.114–118). -/
theorem nonempty_baseChange_iso [IsAlgClosed Ω] (W : Restriction k E F) :
    Nonempty ((W.abVar.baseChange Ω).toTC ≅ (F.conjProd k Ω).toTC) := by
  sorry

end SectionConjecture.Weil.Restriction
