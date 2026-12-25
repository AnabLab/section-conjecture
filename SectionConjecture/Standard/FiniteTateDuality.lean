import SectionConjecture.PartI.LocalTower
import SectionConjecture.Standard.TateModuleH2
import SectionConjecture.Standard.FiniteLocalDuality
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Finite local Tate duality and the exponent of local cohomology

* One integer kills the rational `p`-primary torsion of an abelian variety over a local field
  (`exists_nsmul_eq_zero_local_torsion`), by separation of local points by finite quotients.
* **Duality against the Cartier dual**
  (`nonempty_continuousCohomology_two_addEquiv_equivariantHom`): for a finite discrete
  `G_L`-module `M` killed by `n`, `H²(G_L, M)` is the character group of the `G_L`-equivariant
  homomorphisms `M → μ_n`. This is finite local duality
  (`nonempty_continuousCohomology_two_addEquiv`) for the evaluation pairing with TauCeti's internal
  hom `Hom(M, μ_n)`, so no dual abelian variety is needed for `M = A[p^n]`.

`Standard/TateDuality.lean` combines these with a Tate form of `A` to bound `H²(G_L, A[p^n])`
uniformly in `n` (`LocalTate.exists_nsmul_eq_zero_and_card_le_H2_levelZ`).
-/

open TauCeti SAV ContCohomology

namespace SectionConjecture.Standard

/-- If finite quotients separate points and the kernel of multiplication by `p` is finite,
one integer kills the entire `p`-primary torsion subgroup. -/
theorem exists_nsmul_eq_zero_of_finite_kernel {M : Type*} [AddCommGroup M] (p : ℕ)
    [Finite {x : M // p • x = 0}]
    (hM : ∀ x : M, (∀ m : ℕ, 0 < m → ∃ y : M, m • y = x) → x = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ (n : ℕ) (x : M), p ^ n • x = 0 → m • x = 0 := by
  classical
  let T := {x : M // p • x = 0}
  let : Fintype T := Fintype.ofFinite _
  have aux (t : T) : ∃ m : ℕ, 0 < m ∧ ∀ y : M, m • y = t.val → t.val = 0 := by
    by_cases h : t.val = 0
    · exact ⟨1, Nat.one_pos, fun _ _ ↦ h⟩
    have := mt (hM t.val) h
    push Not at this
    obtain ⟨m, hm, hy⟩ := this
    exact ⟨m, hm, fun y e ↦ (hy y e).elim⟩
  choose d hd he using aux
  let m := ∏ t : T, d t
  have kill (x : M) (h : p • (m • x) = 0) : m • x = 0 := by
    let t : T := ⟨m • x, h⟩
    obtain ⟨c, hc⟩ : d t ∣ m := Finset.dvd_prod_of_mem d (Finset.mem_univ t)
    apply he t (c • x)
    rw [← mul_nsmul', ← hc]
  refine ⟨m, (Finset.prod_pos fun i _ ↦ hd i).ne', ?_⟩
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [pow_zero, one_smul] at hx
    rw [hx, smul_zero]
  | succ n ih =>
    intro x hx
    rw [pow_succ, mul_nsmul'] at hx
    apply kill
    rw [smul_comm]
    exact ih _ hx

/-- The rational `p`-primary torsion of an abelian variety over a local field has bounded
exponent (the local torsion assertion used in draft §6). -/
theorem exists_nsmul_eq_zero_local_torsion {k : Type} [Field k] [CharZero k] (A : AbVar k)
    (L : Type) [Field L] [Algebra k L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (p : ℕ) [Fact p.Prime] :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ (n : ℕ) (x : A.Point L), p ^ n • x = 0 → m • x = 0 := by
  have : Finite {x : A.Point L // p • x = 0} :=
    (PowAPI.finite A L (Fact.out : p.Prime).pos).to_subtype
  exact exists_nsmul_eq_zero_of_finite_kernel p
    (AV.Local.eq_zero_of_forall_nsmul_nonarchimedean_local_field (G := A))

/-! ### Duality against the Cartier dual -/

section CartierDual

attribute [local instance] TopRep.distribMulAction

variable {L : Type} [Field L]

/-- `μ_n(L̄)` is a smooth discrete `G_L`-module: `σ ↦ σ ζ` is locally constant on `G_L`. -/
theorem isSmoothDiscrete_muRep (n : ℕ) : IsSmoothDiscrete ℤ (muRep L n) where
  discreteTopology := inferInstanceAs (DiscreteTopology (MuCoeff L n))
  stabilizer_isOpen ζ := by
    let v : MuCoeff L n → AlgebraicClosure L := fun z ↦
      (((Additive.toMul z : rootsOfUnity n (AlgebraicClosure L)) : (AlgebraicClosure L)ˣ) :
        AlgebraicClosure L)
    have hv : Function.Injective v := fun z z' h ↦
      Additive.toMul.injective (Subtype.ext (Units.ext h))
    have hc : IsLocallyConstant fun σ : Field.absoluteGaloisGroup L ↦ (muRep L n).ρ σ ζ :=
      IsLocallyConstant.desc _ v ((IsLocallyConstant.iff_eventually_eq _).2 fun τ ↦
        eventually_apply_eq τ (v ζ)) hv
    exact hc.isOpen_fiber ζ

/-- `μ_n(L̄)` is cyclic of order `n` when `n ≠ 0` in `L`. -/
theorem nonempty_muCoeff_addEquiv_zmod (n : ℕ) [NeZero (n : L)] :
    Nonempty (MuCoeff L n ≃+ ZMod n) := by
  have : NeZero (n : AlgebraicClosure L) := ⟨by
    rw [← map_natCast (algebraMap L (AlgebraicClosure L))]
    exact (map_ne_zero _).2 (NeZero.ne _)⟩
  have hcard : Nat.card (MuCoeff L n) = Nat.card (ZMod n) := by
    have : NeZero n := ⟨fun h ↦ NeZero.ne (n : L) (by rw [h, Nat.cast_zero])⟩
    rw [Nat.card_zmod]
    exact HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure L) n
  have : IsAddCyclic (MuCoeff L n) := isAddCyclic_additive_iff.2 inferInstance
  exact ⟨addEquivOfAddCyclicCardEq hcard⟩

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]

/-- The `G_L`-equivariant homomorphisms `X → μ_n`, the `G_L`-invariants of the Cartier dual
`Hom(X, μ_n)` of `X`. -/
def equivariantHom (X : TopRep.{0} ℤ (Field.absoluteGaloisGroup L)) (n : ℕ) :
    AddSubgroup (X.V →+ (muRep L n).V) where
  carrier := {φ | ∀ g x, φ (X.ρ g x) = (muRep L n).ρ g (φ x)}
  add_mem' {φ ψ} hφ hψ g x := by
    simp only [Set.mem_ofPred_eq, AddMonoidHom.add_apply] at hφ hψ ⊢
    rw [hφ, hψ, map_add]
  zero_mem' g x := by simp
  neg_mem' {φ} hφ g x := by
    simp only [Set.mem_ofPred_eq, AddMonoidHom.neg_apply] at hφ ⊢
    rw [hφ, map_neg]

/-- **Standard result.** Local duality in degree two against the Cartier dual. For a finite
discrete `G_L`-module `M` killed by `n`, with `n ≠ 0` in `L`, the group `H²(G_L, M)` is the
character group of the group of `G_L`-equivariant homomorphisms `M → μ_n`, that is, of
`H⁰(G_L, Hom(M, μ_n))`. J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Corollary 2.3.

This is `nonempty_continuousCohomology_two_addEquiv` for the evaluation pairing
`M × Hom(M, μ_n) → μ_n`, with TauCeti's internal hom as the Cartier dual. The pairing is
nondegenerate on both sides because characters with values in `μ_n ≅ ℤ/n` separate the points
of `M` (`TauCeti.exists_addMonoidHom_zmod_apply_ne_zero`). -/
theorem nonempty_continuousCohomology_two_addEquiv_equivariantHom {n : ℕ} [NeZero (n : L)]
    (M : Type) [AddCommGroup M] [DistribMulAction (Field.absoluteGaloisGroup L) M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Field.absoluteGaloisGroup L) M]
    [Finite M] (hn : ∀ x : M, n • x = 0) :
    Nonempty (continuousCohomology 2 (ofDiscreteModule ℤ (Field.absoluteGaloisGroup L) M) ≃+
      (equivariantHom (ofDiscreteModule ℤ (Field.absoluteGaloisGroup L) M) n →+
        AddCircle (1 : ℚ))) := by
  let G := Field.absoluteGaloisGroup L
  let X := ofDiscreteModule ℤ G M
  have hX : IsSmoothDiscrete ℤ X :=
    (isSmoothDiscrete_iff_continuousSMul X).2 (inferInstanceAs (ContinuousSMul G M))
  have : Finite X := inferInstanceAs (Finite M)
  have := (isSmoothDiscrete_muRep (L := L) n).discreteTopology
  have : ContinuousSMul G (muRep L n).V :=
    (isSmoothDiscrete_iff_continuousSMul _).1 (isSmoothDiscrete_muRep n)
  have : NeZero n := ⟨fun h ↦ NeZero.ne (n : L) (by rw [h, Nat.cast_zero])⟩
  obtain ⟨eμ⟩ := nonempty_muCoeff_addEquiv_zmod (L := L) n
  have : Finite (muRep L n).V := Finite.of_equiv _ eμ.symm.toEquiv
  let D := InternalHom G M (muRep L n).V
  let M' := ofDiscreteModule ℤ G D
  have hM' : IsSmoothDiscrete ℤ M' :=
    (isSmoothDiscrete_iff_continuousSMul M').2 (inferInstanceAs (ContinuousSMul G D))
  have : Finite M' := inferInstanceAs (Finite D)
  let β : TopPairing X M' (muRep L n) :=
    { bil := LinearMap.mk₂ ℤ (fun (x : M) (φ : D) ↦ φ.toAddMonoidHom x)
        (fun x x' φ ↦ map_add _ x x') (fun c x φ ↦ map_zsmul _ c x)
        (fun x φ φ' ↦ rfl) (fun c x φ ↦ rfl)
      cont := continuous_of_discreteTopology
      equivariant g x φ := by
        change (g • φ : D).toAddMonoidHom (g • x) = g • φ.toAddMonoidHom x
        exact InternalHom.evalPairing_equivariant g φ x }
  have hl : ∀ x, (∀ φ, β.bil x φ = 0) → x = 0 := by
    intro x hx
    by_contra hne
    obtain ⟨f, hf⟩ := exists_addMonoidHom_zmod_apply_ne_zero hn hne
    refine hf ((AddEquiv.map_eq_zero_iff eμ.symm).1 ?_)
    exact hx (InternalHom.of G (eμ.symm.toAddMonoidHom.comp f))
  have hr : ∀ φ, (∀ x, β.bil x φ = 0) → φ = 0 := fun φ hφ ↦
    InternalHom.ext (AddMonoidHom.ext fun x ↦ hφ x)
  obtain ⟨e⟩ := nonempty_continuousCohomology_two_addEquiv hX hM' β hl hr
  let e₀ : continuousCohomology 0 M' ≃+ M'.ρ.invariants :=
    AddEquiv.ofBijective (ContinuousCohomology.zeroIso M').hom.hom.toLinearMap.toAddMonoidHom
      (CategoryTheory.ConcreteCategory.bijective_of_isIso (ContinuousCohomology.zeroIso M').hom)
  let e₁ : M'.ρ.invariants ≃+ equivariantHom X n :=
    { toFun φ := ⟨(φ.1 : D).toAddMonoidHom, fun g x ↦ by
        have h : (g • (φ.1 : D) : D) = φ.1 := φ.2 g
        exact InternalHom.smul_eq_self_iff.1 h x⟩
      invFun ψ := ⟨InternalHom.of G ψ.1, fun g ↦
        (InternalHom.smul_eq_self_iff (φ := InternalHom.of G ψ.1)).2 fun x ↦ ψ.2 g x⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  exact ⟨e.trans (e₀.trans e₁).addMonoidHomCongrLeft⟩

end CartierDual

end SectionConjecture.Standard
