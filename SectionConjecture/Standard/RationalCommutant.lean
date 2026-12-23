module

public import OAI.NumberTheory.Transcendence.Groups.Group.Equations
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim

/-!
# The rational commutant of the Mumford–Tate group

Commutation extends to algebraic monodromy. Expand the matrix coefficients
in a basis over the rationals. Since the Mumford–Tate group is defined over
the rationals, each resulting rational matrix commutes with the group.
-/

public section

section
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.Groups

namespace SectionConjecture.Standard

/-- A matrix commuting with a family of matrices over `K` also commutes with the
`K`-Zariski closure of that family. The commutant in (11.4) (`eq:matrix`) uses
this with the Galois image, and the commuting matrix may be singular. -/
theorem commute_of_mem_zClosureOver_range {K Γ n : Type} [Field K] [Algebra K ℂ]
    [Fintype n] [DecidableEq n] (ρ : Γ → GL n K) (X : Matrix n n K)
    (h : ∀ γ, (ρ γ).val * X = X * (ρ γ).val) {g : GL n ℂ}
    (hg : g ∈ zClosureOver K
      (Set.range fun γ => Matrix.GeneralLinearGroup.map (algebraMap K ℂ) (ρ γ))) :
    g.val * X.map (algebraMap K ℂ) = X.map (algebraMap K ℂ) * g.val := by
  apply Matrix.ext
  intro i j
  let p : MvPolynomial (Bool × n × n) K :=
    (∑ k, MvPolynomial.X (false, i, k) * C (X k j)) -
      (∑ k, C (X i k) * MvPolynomial.X (false, k, j))
  have hp (x : GL n ℂ) : aeval (glEntries x) p =
      (x.val * X.map (algebraMap K ℂ)) i j - (X.map (algebraMap K ℂ) * x.val) i j := by
    simp [p, Matrix.mul_apply]
  have hp_mem : p ∈ GLRelations K
      (Set.range fun γ => Matrix.GeneralLinearGroup.map (algebraMap K ℂ) (ρ γ)) := by
    apply mem_GLRelations.mpr
    rintro _ ⟨γ, rfl⟩
    rw [hp, sub_eq_zero]
    have he := congrArg (fun M : Matrix n n K => M.map (algebraMap K ℂ)) (h γ)
    simp only [Matrix.map_mul] at he
    exact congrArg (fun M : Matrix n n ℂ => M i j) he
  exact sub_eq_zero.mp ((hp g).symm.trans
    (mem_zClosureOver_iff_GLRelations.mp hg p hp_mem))

end SectionConjecture.Standard
end

open Matrix MvPolynomial
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.Arith.Local (stdEmb)
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open scoped BigOperators

namespace SectionConjecture.Standard

noncomputable section

/-- A matrix commuting with the Galois image also commutes with the Mumford–Tate
group when the latter lies in the identity component of algebraic monodromy. -/
theorem commute_mt_of_success {K L n : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq n] [Fintype n] {eq : Prop} {M : MHS n} {p : Nat.Primes}
    [Fact (p : ℕ).Prime] {ρ : Gal(L/K) →* GL n ℚ_[p]} (hs : Claim.Success eq M p ρ)
    (X : Matrix n n ℚ_[p]) (hX : ∀ τ, (ρ τ).val * X = X * (ρ τ).val) :
    ∀ g ∈ M.mt, g.val * X.map (stdEmb p) = X.map (stdEmb p) * g.val := by
  let : Algebra ℚ_[p] ℂ := (stdEmb p).toAlgebra
  obtain ⟨_, _, G, H, hG, rfl, _, _, hle, _⟩ := hs
  intro g hg
  have hg' : g ∈ (G : Set (GL n ℂ)) := zIdentityComponent_le G (hle hg)
  rw [hG] at hg'
  exact commute_of_mem_zClosureOver_range ρ X hX hg'

section Rational

variable {n : Type} [Fintype n]

/-- The `(i, j)` coefficient of the commutator with the universal matrix. -/
def commPoly {K : Type} [Field K] (X : Matrix n n K) (i j : n) :
    MvPolynomial (Bool × n × n) K :=
  (∑ k, MvPolynomial.X (false, i, k) * C (X k j)) -
    ∑ k, C (X i k) * MvPolynomial.X (false, k, j)

/-- Evaluation of the commutator equation at an invertible complex matrix. -/
theorem aeval_commPoly [DecidableEq n] {K : Type} [Field K] [Algebra K ℂ] (X : Matrix n n K)
    (i j : n) (g : GL n ℂ) : aeval (glEntries g) (commPoly X i j) =
      (g.val * X.map (algebraMap K ℂ) - X.map (algebraMap K ℂ) * g.val) i j := by
  simp [commPoly, Matrix.mul_apply]

/-- The commutant of a set defined over `ℚ` is spanned by rational matrices.
For (11.4) (`eq:matrix`), this applies to the Mumford–Tate group by `MHS.definedOver_mt`. -/
theorem exists_rat_expansion [DecidableEq n] {L : Type}
    [Field L] [Algebra ℚ L] [Algebra L ℂ] [IsScalarTower ℚ L ℂ]
    {s : Set (GL n ℂ)} (hs : DefinedOver ℚ s) (X : Matrix n n L)
    (h : ∀ g ∈ s, g.val * X.map (algebraMap L ℂ) = X.map (algebraMap L ℂ) * g.val) :
    ∃ (ι : Type) (d : ι → L) (I : Finset ι) (P : ι → Matrix n n ℚ),
      LinearIndependent ℚ d ∧ X = ∑ k ∈ I, d k • (P k).map (algebraMap ℚ L) ∧
      ∀ k ∈ I, ∀ g ∈ s,
        g.val * (P k).map (algebraMap ℚ ℂ) = (P k).map (algebraMap ℚ ℂ) * g.val := by
  classical
  let b := Module.Free.chooseBasis ℚ L
  let P (k) : Matrix n n ℚ := .of fun i j ↦ b.repr (X i j) k
  let I := Finset.univ.biUnion fun q : n × n ↦ (b.repr (X q.1 q.2)).support
  have hX (i j) : X i j = ∑ k ∈ I, b k * algebraMap ℚ L (P k i j) := by
    have hsub : (b.repr (X i j)).support ⊆ I := fun k hk ↦
      Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hk⟩
    calc
      X i j = (b.repr (X i j)).sum (fun k r ↦ r • b k) := by
        rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
      _ = ∑ k ∈ I, b.repr (X i j) k • b k :=
        Finsupp.sum_of_support_subset _ hsub _ fun _ _ ↦ zero_smul _ _
      _ = _ := Finset.sum_congr rfl fun k _ ↦ by
        rw [Algebra.smul_def, mul_comm]
        rfl
  have hXC : X.map (algebraMap L ℂ) =
      ∑ k ∈ I, algebraMap L ℂ (b k) • (P k).map (algebraMap ℚ ℂ) := by
    ext i j
    rw [Matrix.map_apply, hX, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
    rfl
  have hrel (i j) : ∀ k ∈ I, commPoly (P k) i j ∈ GLRelations ℚ s := by
    refine hs.mem_GLRelations_of_sum b.linearIndependent
      (q := fun k ↦ commPoly (P k) i j) (mem_GLRelations.mpr fun g hg ↦ ?_)
    have h0 := congrArg (fun M : Matrix n n ℂ ↦ M i j) (sub_eq_zero.mpr (h g hg))
    rw [hXC, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Matrix.sum_apply] at h0
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) h0
    rw [Algebra.smul_def, map_mul, MvPolynomial.aeval_map_algebraMap, aeval_commPoly,
      AlgHom.commutes, smul_mul_assoc, mul_smul_comm, ← smul_sub, Matrix.smul_apply, smul_eq_mul]
  refine ⟨_, b, I, P, b.linearIndependent, ?_, fun k hk g hg ↦ ?_⟩
  · ext i j
    rw [Matrix.sum_apply]
    exact hX i j
  · rw [← sub_eq_zero]
    ext i j
    rw [← aeval_commPoly]
    exact mem_GLRelations.mp (hrel i j k hk) g hg

/-- Expand a matrix commuting with the Galois image as a linear combination of
rational matrices commuting with the Mumford–Tate group. -/
theorem exists_rat_expansion_of_success [DecidableEq n] {K L : Type}
    [Field K] [Field L] [Algebra K L] {eq : Prop} {M : MHS n} {p : Nat.Primes}
    [Fact (p : ℕ).Prime] {ρ : Gal(L/K) →* GL n ℚ_[p]} (hs : Claim.Success eq M p ρ)
    (X : Matrix n n ℚ_[p]) (hX : ∀ τ, (ρ τ).val * X = X * (ρ τ).val) :
    ∃ (ι : Type) (d : ι → ℚ_[p]) (I : Finset ι) (P : ι → Matrix n n ℚ),
      LinearIndependent ℚ d ∧ X = ∑ k ∈ I, d k • (P k).map (algebraMap ℚ ℚ_[p]) ∧
      ∀ k ∈ I, ∀ g ∈ M.mt,
        g.val * (P k).map (algebraMap ℚ ℂ) = (P k).map (algebraMap ℚ ℂ) * g.val := by
  let : Algebra ℚ_[p] ℂ := (stdEmb p).toAlgebra
  have : IsScalarTower ℚ ℚ_[p] ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact exists_rat_expansion M.definedOver_mt X (commute_mt_of_success hs X hX)

/-- Realizing positive multiples of the rational Mumford–Tate commutant matrices
suffices to span the Galois commutant on the comparison vector space. -/
theorem mem_span_of_rat_realizations [DecidableEq n] {K L : Type}
    [Field K] [Field L] [Algebra K L] {eq : Prop} {M : MHS n} {p : Nat.Primes}
    [Fact (p : ℕ).Prime] {ρ : Gal(L/K) →* GL n ℚ_[p]} (hs : Claim.Success eq M p ρ)
    {W : Type*} [AddCommGroup W] [Module ℚ_[p] W] (b : Module.Basis n ℚ_[p] W)
    (T : Gal(L/K) → Module.End ℚ_[p] W)
    (hρ : ∀ τ, (ρ τ).val = LinearMap.toMatrix b b (T τ))
    (X : Module.End ℚ_[p] W) (hX : ∀ τ, T τ * X = X * T τ)
    {ι : Type*} (R : ι → Module.End ℚ_[p] W)
    (hR : ∀ P : Matrix n n ℚ,
      (∀ g ∈ M.mt, g.val * P.map (algebraMap ℚ ℂ) = P.map (algebraMap ℚ ℂ) * g.val) →
        ∃ N : ℕ, 0 < N ∧ ∃ i, LinearMap.toMatrix b b (R i) = N • P.map (algebraMap ℚ ℚ_[p])) :
    X ∈ Submodule.span ℚ_[p] (Set.range R) := by
  let B := LinearMap.toMatrixAlgEquiv b
  have hc (τ : Gal(L/K)) : (ρ τ).val * B X = B X * (ρ τ).val := by
    rw [hρ τ]
    change B (T τ) * B X = B X * B (T τ)
    simpa only [map_mul] using congrArg B (hX τ)
  obtain ⟨_, d, I, P, _, hP, hcomm⟩ := exists_rat_expansion_of_success hs (B X) hc
  have hsum := congrArg B.symm hP
  rw [B.symm_apply_apply, map_sum] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun k hk ↦ ?_
  rw [map_smul]
  apply Submodule.smul_mem
  obtain ⟨N, hN, i, hi⟩ := hR (P k) (hcomm k hk)
  have hN' : (N : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he := congrArg B.symm hi
  change B.symm (B (R i)) = _ at he
  rw [B.symm_apply_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at he
  apply ((Submodule.span ℚ_[p] (Set.range R)).smul_mem_iff hN').mp
  rw [← he]
  exact Submodule.subset_span (Set.mem_range_self i)

end Rational

end

end SectionConjecture.Standard

end
