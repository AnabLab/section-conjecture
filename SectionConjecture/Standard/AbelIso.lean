import SectionConjecture.Standard.WeilPairing

/-!
# Abel data and the Weil pairing on `A[n]`

Layer 2 of the Weil pairing (#700), in the form posted on #700. Layer 1 is the pairing `e_n` on
`Pic⁰(F)[n]` of a function field `F` over an algebraically closed field `k`
(`Standard/WeilPairing.lean`); layer 3, the Tate pairing, is in `Standard/TatePairing.lean`.

An `AbelIso hF A` is a map `α` from the places of `F` to an abelian group `A` whose sums over
degree-zero divisors identify `Pic⁰(F)` with `A`: they kill the principal divisors (Abel), and on
degree-zero divisors their kernel is the principal divisors and they are onto `A` (Jacobi). From
such data, `AbelIso.equiv : Pic⁰(F) ≃+ A`, and `AbelIso.weilPairing` carries `e_n` to `A[n]`. It
inherits compatibility in `n`, Galois equivariance, and, as stated in layer 1, alternation and
nondegeneracy.

This file imports only layer 1, so that Abel data can be used without the Galois cohomology that
the Tate pairing needs (`Standard/TateDuality.lean`).

## Main definitions

* `torsionMap`: an additive map, restricted to the `n`-torsion;
* `AbelIso`, `AbelIso.equiv`, `AbelIso.weilPairing`.
-/

open TauCeti TauCeti.Divisor SAV CategoryTheory
open SectionConjecture.WeilPairing SectionConjecture.AbelKummer

namespace SectionConjecture.Standard

noncomputable section

/-! ### Torsion -/

section Torsion

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- An additive map, restricted to the `n`-torsion. -/
def torsionMap (f : M →+ N) (n : ℕ) :
    AddSubgroup.torsionBy M (n : ℤ) →+ AddSubgroup.torsionBy N (n : ℤ) :=
  (f.comp (AddSubgroup.torsionBy M (n : ℤ)).subtype).codRestrict _ fun x ↦
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change n • f (x : M) = 0
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero])

@[simp]
theorem coe_torsionMap (f : M →+ N) (n : ℕ) (x : AddSubgroup.torsionBy M (n : ℤ)) :
    (torsionMap f n x : N) = f x :=
  rfl

/-- `p^m ≠ 0` in an algebra over a field of characteristic zero. -/
theorem neZero_pow (K : Type*) {Kb : Type*} [Field K] [CharZero K] [Field Kb] [Algebra K Kb]
    (p : ℕ) [Fact p.Prime] (m : ℕ) : NeZero ((p ^ m : ℕ) : Kb) :=
  have := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  ⟨Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero)⟩

end Torsion

/-! ### Layer 2: Abel data -/

section Abel

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **Abel data** for a function field `F/k` with values in an abelian group `A`: a map `α` from
the places of `F` to `A` whose sums over degree-zero divisors identify `Pic⁰(F)` with `A`. They
vanish on principal divisors (Abel's theorem); on degree-zero divisors their kernel consists of the
principal divisors, and they are onto `A` (Jacobi inversion). For `F = K̄(X)` and `A` the
`K̄`-points of the Jacobian, the Abel–Jacobi map at any point is one. -/
structure AbelIso (hF : IsFunctionField k F) (A : Type*) [AddCommGroup A] where
  /-- The Abel map on places. -/
  α : TauCeti.Place k F → A
  /-- Abel: principal divisors have Abel sum zero. -/
  abelSum_principal (f : Fˣ) : abelSum α (principal hF f) = 0
  /-- Jacobi, injectivity: a degree-zero divisor with Abel sum zero is principal. -/
  exists_principal (D : TauCeti.Divisor k F) (hD : degree D = 0) (h : abelSum α D = 0) :
    ∃ f : Fˣ, principal hF f = D
  /-- Jacobi, surjectivity: every element is the Abel sum of a degree-zero divisor. -/
  exists_abelSum (a : A) : ∃ D : TauCeti.Divisor k F, degree D = 0 ∧ abelSum α D = a

namespace AbelIso

variable {hF : IsFunctionField k F} {A : Type*} [AddCommGroup A] (ab : AbelIso hF A)

/-- The Abel sum on degree-zero divisors. -/
def degreeZeroSum : (degree (k := k) (F := F)).ker →+ A :=
  (abelSum ab.α).comp (degree (k := k) (F := F)).ker.subtype

theorem ker_le_ker_degreeZeroSum : (degreeZeroClassHom hF).ker ≤ ab.degreeZeroSum.ker :=
  fun D hD ↦ by
    obtain ⟨f, hf⟩ := (degreeZeroClassHom_eq_zero_iff hF).1 hD
    change abelSum ab.α D = 0
    rw [← hf, ab.abelSum_principal]

/-- The map `Pic⁰(F) → A` induced by the Abel sums. -/
def picHom : Pic0 hF →+ A :=
  (degreeZeroClassHom hF).liftOfSurjective (degreeZeroClassHom_surjective hF)
    ⟨ab.degreeZeroSum, ab.ker_le_ker_degreeZeroSum⟩

theorem picHom_cls (D : TauCeti.Divisor k F) (hD : degree D = 0) :
    ab.picHom (cls hF D hD) = abelSum ab.α D :=
  (degreeZeroClassHom hF).liftOfRightInverse_comp_apply _ _ _ ⟨D, hD⟩

theorem picHom_bijective : Function.Bijective ab.picHom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨D, hD, rfl, -⟩ := exists_cls_eq x ∅
    rw [picHom_cls] at hx
    obtain ⟨f, hf⟩ := ab.exists_principal D hD hx
    exact (degreeZeroClassHom_eq_zero_iff hF).2 ⟨f, hf⟩
  · obtain ⟨D, hD, rfl⟩ := ab.exists_abelSum a
    exact ⟨cls hF D hD, ab.picHom_cls D hD⟩

/-- **The identification `Pic⁰(F) ≅ A`** given by Abel data. -/
def equiv : Pic0 hF ≃+ A :=
  AddEquiv.ofBijective ab.picHom ab.picHom_bijective

theorem equiv_cls (D : TauCeti.Divisor k F) (hD : degree D = 0) :
    ab.equiv (cls hF D hD) = abelSum ab.α D :=
  ab.picHom_cls D hD

/-- Under a semilinear automorphism `(σ, τ)` of `k ⊆ F` and an additive map `s` of `A` such that
the Abel sums of degree-zero divisors are equivariant, the identification `Pic⁰(F) ≅ A` is
equivariant. -/
theorem equiv_transport (σ : k ≃+* k) (τ : F ≃+* F)
    (hστ : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c)) (s : A →+ A)
    (hs : ∀ D, degree D = 0 → abelSum ab.α (transport σ τ hστ D) = s (abelSum ab.α D))
    (D : TauCeti.Divisor k F) (hD : degree D = 0) :
    ab.equiv (cls hF (transport σ τ hστ D) (by rwa [degree_transport])) =
      s (ab.equiv (cls hF D hD)) := by
  rw [equiv_cls, equiv_cls, hs D hD]

variable [IsAlgClosed k]

/-- **The Weil pairing on `A[n]`**, carried from `Pic⁰(F)[n]` along `AbelIso.equiv`. -/
def weilPairing (n : ℕ) [NeZero (n : k)] :
    AddSubgroup.torsionBy A (n : ℤ) →+ AddSubgroup.torsionBy A (n : ℤ) →+
      Additive (rootsOfUnity n k) :=
  ((WeilPairing.weilPairing hF n).comp (torsionMap ab.equiv.symm.toAddMonoidHom n)).compl₂
    (torsionMap ab.equiv.symm.toAddMonoidHom n)

theorem weilPairing_apply (n : ℕ) [NeZero (n : k)] (x y : AddSubgroup.torsionBy A (n : ℤ)) :
    ab.weilPairing n x y = WeilPairing.weilPairing hF n
      (torsionMap ab.equiv.symm.toAddMonoidHom n x)
      (torsionMap ab.equiv.symm.toAddMonoidHom n y) :=
  rfl

/-- The Weil pairing on `A[n]` is alternating (from `WeilPairing.weilPairing_self`). -/
theorem weilPairing_self (n : ℕ) [NeZero (n : k)] (x : AddSubgroup.torsionBy A (n : ℤ)) :
    ab.weilPairing n x x = 0 :=
  WeilPairing.weilPairing_self _

/-- The Weil pairing on `A[n]` is nondegenerate (from `WeilPairing.weilPairing_nondegenerate`). -/
theorem weilPairing_nondegenerate (n : ℕ) [NeZero (n : k)] (x : AddSubgroup.torsionBy A (n : ℤ))
    (h : ∀ y, ab.weilPairing n x y = 0) : x = 0 := by
  have h0 := WeilPairing.weilPairing_nondegenerate (torsionMap ab.equiv.symm.toAddMonoidHom n x)
    fun y ↦ by
      have := h (torsionMap ab.equiv.toAddMonoidHom n y)
      rwa [weilPairing_apply, show torsionMap ab.equiv.symm.toAddMonoidHom n
        (torsionMap ab.equiv.toAddMonoidHom n y) = y from
          Subtype.ext (ab.equiv.symm_apply_apply _)] at this
  exact Subtype.ext (ab.equiv.symm.map_eq_zero_iff.mp (congrArg Subtype.val h0))

/-- **Compatibility in `n`**: for `N = m n`, `x ∈ A[N]` and `y ∈ A[n]`, `e_N(x, y) = e_n(m x, y)`
(from `WeilPairing.weilPairing_mul_left`). -/
theorem weilPairing_mul_left {m n N : ℕ} (hN : N = m * n) [NeZero (N : k)] [NeZero (n : k)]
    (x y' : AddSubgroup.torsionBy A (N : ℤ)) (x' y : AddSubgroup.torsionBy A (n : ℤ))
    (hx : (x' : A) = m • (x : A)) (hy : (y' : A) = y) :
    ((Additive.toMul (ab.weilPairing N x y') : rootsOfUnity N k) : kˣ) =
      ((Additive.toMul (ab.weilPairing n x' y) : rootsOfUnity n k) : kˣ) := by
  subst hN
  have key := WeilPairing.weilPairing_mul_left m (torsionMap ab.equiv.symm.toAddMonoidHom (m * n) x)
    (torsionMap ab.equiv.symm.toAddMonoidHom n y)
  have e₁ : (torsionMap ab.equiv.symm.toAddMonoidHom (m * n) y' : Pic0 hF) =
      torsionMap ab.equiv.symm.toAddMonoidHom n y := by
    simp only [coe_torsionMap, hy]
  have e₂ : (torsionMap ab.equiv.symm.toAddMonoidHom n x' : Pic0 hF) =
      m • (torsionMap ab.equiv.symm.toAddMonoidHom (m * n) x : Pic0 hF) := by
    simp only [coe_torsionMap, hx, map_nsmul]
  rw [weilPairing_apply, weilPairing_apply,
    show torsionMap ab.equiv.symm.toAddMonoidHom (m * n) y' = ⟨_, by
      convert (torsionMap ab.equiv.symm.toAddMonoidHom (m * n) y').2 using 1
      exact e₁.symm⟩ from
      Subtype.ext e₁,
    show torsionMap ab.equiv.symm.toAddMonoidHom n x' = ⟨_, by
      convert (torsionMap ab.equiv.symm.toAddMonoidHom n x').2 using 1
      exact e₂.symm⟩ from
      Subtype.ext e₂]
  exact key

/-- **Galois equivariance**: under a semilinear automorphism `(σ, τ)` of `k ⊆ F` and an additive
map `s` of `A` with equivariant Abel sums on degree-zero divisors, `e_n(s x, s y) = σ (e_n(x, y))`
(from `WeilPairing.weilPairing_transport`). -/
theorem weilPairing_transport (n : ℕ) [NeZero (n : k)] (σ : k ≃+* k) (τ : F ≃+* F)
    (hστ : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c)) (s : A →+ A)
    (hs : ∀ D, degree D = 0 → abelSum ab.α (transport σ τ hστ D) = s (abelSum ab.α D))
    (x y : AddSubgroup.torsionBy A (n : ℤ)) :
    ((Additive.toMul (ab.weilPairing n (torsionMap s n x) (torsionMap s n y)) :
        rootsOfUnity n k) : kˣ) =
      Units.map (σ : k →* k) (Additive.toMul (ab.weilPairing n x y) : rootsOfUnity n k) := by
  obtain ⟨d⟩ := nonempty_datum (n := n)
    (AddSubgroup.torsionBy.nsmul_iff.mp (torsionMap ab.equiv.symm.toAddMonoidHom n x).2)
    (AddSubgroup.torsionBy.nsmul_iff.mp (torsionMap ab.equiv.symm.toAddMonoidHom n y).2)
  refine WeilPairing.weilPairing_transport σ τ hστ d.admissible d.cls_left d.cls_right ?_ ?_
  · simp only [coe_torsionMap, AddEquiv.coe_toAddMonoidHom]
    rw [AddEquiv.eq_symm_apply, ab.equiv_transport σ τ hστ s hs _ d.admissible.degree_left,
      d.cls_left]
    simp
  · simp only [coe_torsionMap, AddEquiv.coe_toAddMonoidHom]
    rw [AddEquiv.eq_symm_apply, ab.equiv_transport σ τ hστ s hs _ d.admissible.degree_right,
      d.cls_right]
    simp

end AbelIso

end Abel

end

end SectionConjecture.Standard
