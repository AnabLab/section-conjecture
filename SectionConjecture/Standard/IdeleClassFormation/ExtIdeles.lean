import SectionConjecture.Standard.ExtInflation
import SectionConjecture.Standard.ExtLocalization
import SectionConjecture.Standard.IdeleClassFormation.CoinducedFamily
import SectionConjecture.Standard.IdeleClassFormation.IdeleFunctions
import SectionConjecture.Standard.IdeleClassFormation.PlaceMaps
import SectionConjecture.Standard.LocalUnitsKernel

/-!
# `Ext` into the `S`-idèles as a product of local `Ext` groups
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian PartI TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open scoped TensorProduct

section LocalUnits

variable (L : Type) [Field L]

/-- The units `(Lˢ)ˣ`, written additively, as a discrete module for `G_L = Gal(L̄/L)`: the module
of `TauCeti.ClassFieldTheory.unitsRep`. -/
def LocalUnits : Type := UnitsCoeff L

noncomputable instance : AddCommGroup (LocalUnits L) := inferInstanceAs (AddCommGroup (UnitsCoeff L))

instance : TopologicalSpace (LocalUnits L) := ⊥

instance : DiscreteTopology (LocalUnits L) := ⟨rfl⟩

noncomputable instance : DistribMulAction (Field.absoluteGaloisGroup L) (LocalUnits L) :=
  DistribMulAction.compHom (UnitsCoeff L)
    (absoluteGaloisGroupRestrictEquiv L : Field.absoluteGaloisGroup L →* AbsoluteGaloisGroup L)

instance : ContinuousSMul (Field.absoluteGaloisGroup L) (LocalUnits L) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x ↦
    (stabilizer_isOpen (AbsoluteGaloisGroup L) (show UnitsCoeff L from x)).preimage
      (absoluteGaloisGroupRestrictEquiv L).continuous

theorem ofDiscreteModule_localUnits :
    ofDiscreteModule ℤ (Field.absoluteGaloisGroup L) (LocalUnits L) = unitsRep L := rfl

/-- The units of a separably closed field of characteristic zero are divisible. -/
theorem exists_nsmul_eq_localUnits [CharZero L] {n : ℕ} (hn : n ≠ 0) (y : LocalUnits L) :
    ∃ y₀ : LocalUnits L, n • y₀ = y := by
  have : NeZero (n : SeparableClosure L) :=
    ⟨by rw [← map_natCast (algebraMap L _)]; simpa using hn⟩
  let u : (SeparableClosure L)ˣ := (show UnitsCoeff L from y).toMul
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (u : SeparableClosure L) n
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact u.ne_zero hz.symm
  exact ⟨(Additive.ofMul (Units.mk0 z hz0) : UnitsCoeff L),
    congrArg (Additive.ofMul : _ → UnitsCoeff L) (Units.ext
      ((Units.val_pow_eq_pow_val (Units.mk0 z hz0) n).trans hz))⟩

end LocalUnits

section Kernel

variable {K : Type} [Field K] [NumberField K] {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] {S : Set ℕ} {p : ℕ} [Fact p.Prime]
  {L : Type} [Field L] [CharZero L] [Algebra K L] [Algebra ℚ_[p] L]

/-- Let `L` be a completion of `K` at a place above a prime number and `N = ker (G_L → G_S)`, the
absolute Galois group of `(K_S)_𝔭`. If the prime factors of `n` lie in `S`, multiplication by `n`
is bijective on `Hⁱ(N, (Lˢ)ˣ)` for `i ≥ 1`, because `K_S` contains the roots of unity of `q`-power
order for every `q ∈ S`. -/
theorem bijective_nsmul_continuousCohomology_ker_decompHomS [FiniteDimensional ℚ_[p] L]
    (ι : Kb →ₐ[K] AlgebraicClosure L) {n : ℕ} (hn : n ≠ 0) (hS : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S)
    (i : ℕ) :
    Function.Bijective fun x : continuousCohomology (i + 1) (ofDiscreteModule ℤ
      (decompHomS ι S : Field.absoluteGaloisGroup L →* GalS K Kb S).ker (LocalUnits L)) ↦
        n • x := by
  sorry

end Kernel

section Ideles

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime_extIdeles {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

local instance (S : Finset ℕ) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction Gal(Kb/K) A] [ContinuousSMul Gal(Kb/K) A] :
    ContinuousSMul (GalS K Kb S) (FixedPoints.addSubgroup (ramKernel K Kb S) A) :=
  continuousSMul_quotient_fixedPoints_addSubgroup _ _

local instance : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

set_option hygiene false in
local notation "JS" => FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S)

set_option hygiene false in
local notation "MD" =>
  InternalHom (GalS K Kb S) M
    (FixedPoints.addSubgroup (ramKernel K Kb S) (Additive (rootsOfUnity (Nat.card M) Kb)))

variable {K Kb}

/-- The place map `J_S → (Lˢ)ˣ` as an additive map into `LocalUnits L`. -/
noncomputable def idelePlaceUnits (S : Finset ℕ) (p : S.filter Nat.Prime) (L : Type) [Field L]
    [CharZero L] [Algebra K L] [Algebra ℚ_[p] L] (ι : Kb →ₐ[K] AlgebraicClosure L) :
    JS →+ LocalUnits L :=
  (idelePlace K Kb S p L ι).comp (AddSubgroup.subtype _)

omit [NumberField K] in
theorem idelePlaceUnits_smul (S : Finset ℕ) (p : S.filter Nat.Prime) (L : Type) [Field L]
    [CharZero L] [Algebra K L] [Algebra ℚ_[p] L] (ι : Kb →ₐ[K] AlgebraicClosure L)
    (σ : Field.absoluteGaloisGroup L) (x : JS) :
    idelePlaceUnits S p L ι (decompHomS ι (S : Set ℕ) σ • x) = σ • idelePlaceUnits S p L ι x :=
  idelePlace_decompHomS_smul K Kb S p L ι σ x

/-- **`Ext` into the `S`-idèles is local.** Let `M` be a finite discrete `G_S`-module of odd order
with prime factors in `S`, `M^D` its Cartier dual, and `L_{p,i}` the completions of `K` above the
primes of `S`. For `r ≥ 1` restriction to the local Galois groups and the place maps give an
isomorphism `Extʳ_{G_S}(M^D, J_S) ≅ ∏_{p,i} Extʳ_{G_{L_{p,i}}}(M^D, (L̄_{p,i})ˣ)`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Lemma 4.13 and its
proof, pp. 59–60. -/
theorem bijective_extRes_ideles (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (hodd : Odd (Nat.card M))
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) (r : ℕ) (hr : 1 ≤ r) :
    Function.Bijective fun (e : Ext (DiscreteMod.of (GalS K Kb S) MD) (idelesS K Kb S) r) p i ↦
      DiscreteMod.extRes (decompHomS (ι p i) (S : Set ℕ)) (DiscreteMod.of (GalS K Kb S) MD)
        (idelePlaceUnits S p (Lw p i) (ι p i)) (idelePlaceUnits_smul S p (Lw p i) (ι p i)) r e := by
  sorry

end Ideles

end SectionConjecture.Standard
