import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.Standard.WeilPairing
import SectionConjecture.PartI.NormalizedAbel

/-!
# The Abel images of a cofinite set of points generate the Jacobian

Draft §7, Proposition 7.2 (layerfinite.tex l.94–99) uses that the Abel image of a dense open part
of a curve generates its Jacobian. For a curve `X/K` with Jacobian `J`, an algebraically closed
field `k/K` and the function field `L = Frac(k ⊗_K K(X))` of `X_k`, the places of `L` are the points
of `X(k)` (`ConstantExtension.tensorCentre`). Here:

* `AbelKummer.abelSum_mem_of_forall_mem`: an Abel sum lies in a subgroup containing the values at
  the places of the support;
* `zsmul_surjective_of_isAlgClosed`: multiplication by a nonzero integer is onto on the points of
  an abelian variety with values in an algebraically closed field;
* `JacobianData.closure_abelValue_sub_eq_top`: for every finite set `S` of places, the differences
  `α(R) - α(R')` of Abel–Jacobi values at places outside `S` generate `J(k)`. Every point of `J(k)`
  is the Abel sum of a degree-zero divisor (`JacobianData.abel_jacobi`), which may be moved off `S`
  in its class (`WeilPairing.exists_cls_eq`) without changing the sum, since principal divisors
  have sum zero.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory SAV AbelKummer ConstantExtension
open scoped TensorProduct

namespace AbelKummer

variable {k F : Type} [Field k] [Field F] [Algebra k F] {A : Type*} [AddCommGroup A]

/-- An Abel sum lies in every subgroup that contains the values at the places of the support of
the divisor. -/
theorem abelSum_mem_of_forall_mem (α : TauCeti.Place k F → A) (H : AddSubgroup A)
    (D : TauCeti.Divisor k F) (h : ∀ R ∈ D.support, α R ∈ H) : abelSum α D ∈ H := by
  rw [abelSum, Finsupp.liftAddHom_apply, Finsupp.sum]
  exact AddSubgroup.sum_mem _ fun R hR ↦
    (zmultiplesHom_apply A (α R) (D R)).symm ▸ AddSubgroup.zsmul_mem _ (h R hR) _

end AbelKummer

variable {K : Type} [Field K]

/-- Multiplication by a nonzero integer is onto on the points of an abelian variety over `K` with
values in an algebraically closed field `k ⊇ K`: the `k`-points of `J` are those of its base change
`J_k` (`baseChangeAbVarPointEquiv`), where it is `SAV.AbVar.nsmul_surjective_of_isAlgClosed`. -/
theorem zsmul_surjective_of_isAlgClosed {k : Type} [Field k] [Algebra K k] [IsAlgClosed k]
    (J : TauCeti.AlgebraicGeometry.AbelianVariety K) {n : ℤ} (hn : n ≠ 0) :
    Function.Surjective (fun x : (ofTC J).Point k ↦ n • x) := by
  intro x
  let i := baseChangeAbVarPointEquiv (E := k) (L := k) J
  obtain ⟨y, hy⟩ := (ofTC (J.baseChange k)).nsmul_surjective_of_isAlgClosed
    (Int.natAbs_ne_zero.mpr hn) (i x)
  have hy' : n.natAbs • i.symm y = x := by
    apply i.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    exact hy
  rcases Int.natAbs_eq n with h | h
  · refine ⟨i.symm y, ?_⟩
    change n • i.symm y = x
    rw [h, natCast_zsmul]
    exact hy'
  · refine ⟨-i.symm y, ?_⟩
    change n • -i.symm y = x
    rw [h, neg_smul, smul_neg, neg_neg, natCast_zsmul]
    exact hy'

/-- **The Abel images of a cofinite set of points generate the Jacobian** (Proposition 7.2,
layerfinite.tex l.94–99, "the Abel image of `C_n` generates"; J. S. Milne, *Jacobian varieties*,
in *Arithmetic Geometry*, Springer, 1986, Theorem 1.1 and §5). Let `𝒥` be a Jacobian of a curve
`X/K` with generic point `η`, `k/K` algebraically closed, `L = Frac(k ⊗_K K(X))`, and `α(R)` the
value of the Abel–Jacobi map `𝒥.abelJacobi k y₀` at the centre of the place `R` of `L`. For every
finite set `S` of places, the differences `α(R) - α(R')` with `R, R' ∉ S` generate `J(k)`.

Proof: every `a ∈ J(k)` is the Abel sum of a degree-zero divisor `D₀` (`JacobianData.abel_jacobi`).
Its class has a representative `D` with support off `S` (`WeilPairing.exists_cls_eq`); `D₀ - D` is
principal, so `D` has the same sum. Fix a place `R₀ ∉ S`. As `D` has degree zero and every place
has degree one, the sum of `D` is minus the sum of `R ↦ α(R₀) - α(R)` over `D`
(`abelSum_sub_map`), which lies in the subgroup. -/
theorem JacobianData.closure_abelValue_sub_eq_top {E k L : Type} [Field E] [Algebra K E] [Field k]
    [Algebra K k] [IsAlgClosed k] [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]
    [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] {X : SmoothProjCurve K}
    (𝒥 : JacobianData K X) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (hL : TauCeti.IsFunctionField k L) (y₀ : X.Point k)
    (S : Finset (TauCeti.Place k L)) :
    AddSubgroup.closure {v | ∃ R R' : TauCeti.Place k L, R ∉ S ∧ R' ∉ S ∧
      v = abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k y₀) (AlgHom.id K k) (tensorCentre η hL R) -
        abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k y₀) (AlgHom.id K k) (tensorCentre η hL R')} =
      ⊤ := by
  set α := fun R : TauCeti.Place k L ↦
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k y₀) (AlgHom.id K k) (tensorCentre η hL R) with hα
  obtain ⟨h₁, -, h₃⟩ := 𝒥.abel_jacobi η hflat hmono hL y₀
  have : Infinite (TauCeti.Place k L) := TauCeti.Place.infinite hL
  obtain ⟨R₀, hR₀⟩ := Infinite.exists_notMem_finset S
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨D₀, hD₀, rfl⟩ := h₃ a
  obtain ⟨D, hD, hcls, hdisj⟩ := WeilPairing.exists_cls_eq (WeilPairing.cls hL D₀ hD₀) S
  obtain ⟨f, hf⟩ := (WeilPairing.cls_eq_cls_iff hD hD₀).mp hcls
  have hsum : abelSum α D = abelSum α D₀ := by
    have h := h₁ f
    rw [hf, map_sub, sub_eq_zero] at h
    exact h.symm
  change abelSum α D₀ ∈ _
  rw [← hsum]
  have hdeg := WeilPairing.degree_place hL
  have hneg := abelSum_sub_map hdeg (α R₀) (AddMonoidHom.id _) α D
  rw [hD, zero_smul, zero_sub, AddMonoidHom.id_apply] at hneg
  rw [← neg_neg (abelSum α D), ← hneg]
  refine neg_mem (abelSum_mem_of_forall_mem _ _ D fun R hR ↦ AddSubgroup.subset_closure ?_)
  exact ⟨R₀, R, hR₀, Finset.disjoint_left.mp hdisj hR, rfl⟩

end SectionConjecture
