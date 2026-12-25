import Mathlib.RingTheory.MvPowerSeries.Substitution
import SectionConjecture.Foundations.MvPowerSeriesJacobian
import SectionConjecture.Foundations.MvPowerSeriesPoincare
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Formal group laws in several variables

The proof of Lemma 2.2 (`lem:large`, `intnorms.tex`, lines 103–198) uses the formal group law
`𝓕` of a good model over `O_E`, in `g = dim B` variables. Mathlib's `FormalGroup` has only one
variable. This file sets up the `g`-dimensional version with the same conventions, together
with the few operations that the proof needs.

* `MvFormalGroup R g`: a tuple `F = (F_j)_{j < g}` of power series over `R` in the variables
  `X_i = (0, i)` and `Y_i = (1, i)`, with `F(X, Y) = X + Y + (terms of degree ≥ 2)` and
  `F(F(X, Y), Z) = F(X, F(Y, Z))`. `MvFormalGroup.IsComm` says `F(X, Y) = F(Y, X)`.
* `MvFormalGroup.addVia φ a b`: the formal sum `F(a, b)` of two tuples of power series without
  constant term, with the coefficients of `F` mapped along `φ : R →+* S`.
* `MvFormalGroup.nsmul F n`: the series `[n]_F(X)`, with `[0] = 0` and `[n + 1] = F(X, [n])`.
* `MvFormalGroup.FrobeniusCongruence F p D`: for every `r ≥ 1`, `[p^(r(D-1))]_F` is
  congruent modulo the maximal ideal to a series in the `X_i^(p^(rD))` (lines 113–147).
* `MvFormalGroup.IsLogarithm F φ ℓ`: `ℓ` is a logarithm of `F`, with coefficients in an algebra
  over `R` given by `φ`.

Two steps of Lemma 2.2 need only these definitions:
* `MvFormalGroup.exists_isLogarithm`: a commutative law has a logarithm `ℓ = ∑ c_I X^I` with
  `I_i c_I` integral (lines 127–133).
* `MvFormalGroup.coeff_eq_zero_of_subst_law_sub`, in characteristic `p`: a series invariant under
  translation modulo `Y_i^q` is a series in the `X_i^q` (lines 113–126).
-/

noncomputable section

namespace SectionConjecture

open MvPowerSeries

variable {R : Type*} [CommRing R] {g : ℕ}

/-- Substitute the tuples `a` and `b` for the two blocks of variables `X_i = (0, i)` and
`Y_i = (1, i)` of a power series `f(X, Y)`. -/
def MvFormalGroup.subst₂ {S τ : Type*} [CommRing S] [Algebra R S]
    (f : MvPowerSeries (Fin 2 × Fin g) R) (a b : Fin g → MvPowerSeries τ S) :
    MvPowerSeries τ S :=
  MvPowerSeries.subst (fun x : Fin 2 × Fin g => ![a, b] x.1 x.2) f

/-- **A formal group law in `g` variables** over `R` (M. Hazewinkel, *Formal Groups and
Applications*, §9.1): power series `F_j(X, Y)`, `j < g`, in the variables `X_i = (0, i)` and
`Y_i = (1, i)`, with `F(X, Y) ≡ X + Y` modulo terms of degree `2` and `F(F(X, Y), Z) =
F(X, F(Y, Z))`. As for Mathlib's one-dimensional `FormalGroup`, `F(X, 0) = X` and `F(0, Y) = Y`
follow from these axioms. -/
structure MvFormalGroup (R : Type*) [CommRing R] (g : ℕ) where
  /-- The components `F_j(X, Y)` of the law. -/
  law : Fin g → MvPowerSeries (Fin 2 × Fin g) R
  constantCoeff_law (j : Fin g) : constantCoeff (law j) = 0
  coeff_law_single (j : Fin g) (a : Fin 2) (i : Fin g) :
    coeff (Finsupp.single (a, i) 1) (law j) = if i = j then 1 else 0
  assoc (j : Fin g) :
    MvFormalGroup.subst₂ (law j)
        (fun i => MvFormalGroup.subst₂ (law i) (fun i => X (R := R) ((0 : Fin 3), i))
          (fun i => X (R := R) ((1 : Fin 3), i)))
        (fun i => X (R := R) ((2 : Fin 3), i)) =
      MvFormalGroup.subst₂ (law j) (fun i => X (R := R) ((0 : Fin 3), i))
        (fun i => MvFormalGroup.subst₂ (law i) (fun i => X (R := R) ((1 : Fin 3), i))
          (fun i => X (R := R) ((2 : Fin 3), i)))

namespace MvFormalGroup

variable (F : MvFormalGroup R g)

/-- A formal group law is **commutative** if `F(X, Y) = F(Y, X)`. -/
def IsComm : Prop :=
  ∀ j, subst₂ (F.law j) (fun i => X (R := R) ((1 : Fin 2), i))
    (fun i => X (R := R) ((0 : Fin 2), i)) = F.law j

/-- The formal sum `F(a, b)` of two tuples of power series, the coefficients of `F` being
mapped to `S` along `φ`. It is meant for tuples without constant term. -/
def addVia {S τ : Type*} [CommRing S] (φ : R →+* S) (a b : Fin g → MvPowerSeries τ S) :
    Fin g → MvPowerSeries τ S :=
  fun j => subst₂ ((F.law j).map φ) a b

/-- The multiplication-by-`n` series `[n]_F(X)`: `[0] = 0` and `[n + 1] = F(X, [n])`. -/
def nsmul : ℕ → Fin g → MvPowerSeries (Fin g) R
  | 0 => 0
  | n + 1 => F.addVia (RingHom.id R) (fun i => X i) (nsmul n)

/-- **The Frobenius congruence** of Lemma 2.2 (`intnorms.tex`, lines 113–147). For every
`r ≥ 1`, the series `[p^(r(D-1))]_F` is congruent modulo the maximal ideal of `R` to a series
in the `X_i^(p^(rD))`: its coefficient at every exponent `I` with some `I_i` not divisible by
`p^(rD)` lies in the maximal ideal. In the manuscript this comes from the factorization of
`[p^(r(D-1))]` through `F^(rD)` on the special fibre. -/
def FrobeniusCongruence [IsLocalRing R] (p D : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ (j : Fin g) (I : Fin g →₀ ℕ), (∃ i, ¬ p ^ (r * D) ∣ I i) →
    coeff I (F.nsmul (p ^ (r * (D - 1))) j) ∈ IsLocalRing.maximalIdeal R

/-- `ℓ` is **a logarithm** of `F` (`intnorms.tex`, lines 127–133), with coefficients in `K`
through `φ : R →+* K`: a tuple of power series over `K` with zero constant term and linear part
`X`, such that `ℓ(F(X, Y)) = ℓ(X) + ℓ(Y)`. -/
def IsLogarithm {K : Type*} [CommRing K] (φ : R →+* K) (ℓ : Fin g → MvPowerSeries (Fin g) K) :
    Prop :=
  (∀ k, constantCoeff (ℓ k) = 0) ∧
    (∀ k i, coeff (Finsupp.single i 1) (ℓ k) = if i = k then 1 else 0) ∧
    ∀ k, MvPowerSeries.subst (fun i => (F.law i).map φ) (ℓ k) =
      MvPowerSeries.subst (fun i => X (R := K) ((0 : Fin 2), i)) (ℓ k) +
        MvPowerSeries.subst (fun i => X (R := K) ((1 : Fin 2), i)) (ℓ k)

/-! ### Substitution into a formal group law

Tools for Lemma 2.2 (`intnorms.tex`, lines 113–133): substitution into the two blocks of
variables, the image `F.map f` of a law under a ring homomorphism (the Frobenius twist `F^(p)` in
characteristic `p`), the identities `F(X, 0) = X` and `F(0, Y) = Y`, the matrix
`J(X) = ∂F/∂Y(X, 0)`, and the expansion of `ψ(F(X, Y))` to first order in `Y`. -/

section Subst

variable {τ υ : Type*}

/-- Two tuples without constant term can be substituted for the two blocks of variables (Lemma 2.2,
`intnorms.tex` l.113–126). -/
theorem hasSubst_pair {S : Type*} [CommRing S] {a b : Fin g → MvPowerSeries τ S}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) :
    HasSubst (fun x : Fin 2 × Fin g => ![a, b] x.1 x.2) :=
  hasSubst_of_constantCoeff_zero fun x => by
    rcases x with ⟨c, i⟩
    fin_cases c
    exacts [ha i, hb i]

/-- `G(a, b)` has no constant term if `G`, `a` and `b` have none (Lemma 2.2, `intnorms.tex`
l.113–126). -/
theorem constantCoeff_subst₂ {G : MvPowerSeries (Fin 2 × Fin g) R} (hG : constantCoeff G = 0)
    {a b : Fin g → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) : constantCoeff (subst₂ G a b) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_pair ha hb)
    (fun x => by rcases x with ⟨c, i⟩; fin_cases c; exacts [ha i, hb i]) hG

/-- `G(0, 0) = 0` if `G` has no constant term (Lemma 2.2, `intnorms.tex` l.113–126). -/
theorem subst₂_zero_zero {G : MvPowerSeries (Fin 2 × Fin g) R} (hG : constantCoeff G = 0) :
    subst₂ G (0 : Fin g → MvPowerSeries τ R) 0 = 0 := by
  have h : (fun x : Fin 2 × Fin g => ![(0 : Fin g → MvPowerSeries τ R), 0] x.1 x.2) = 0 := by
    funext x
    rcases x with ⟨c, i⟩
    fin_cases c <;> rfl
  rw [subst₂, h, subst_zero_of_constantCoeff_zero hG]

/-- Substituting `c` into `G(a, b)` gives `G` at the substituted tuples (Lemma 2.2,
`intnorms.tex` l.113–126). -/
theorem subst_subst₂ {G : MvPowerSeries (Fin 2 × Fin g) R} {a b : Fin g → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    {c : τ → MvPowerSeries υ R} (hc : HasSubst c) :
    subst c (subst₂ G a b) = subst₂ G (fun i => subst c (a i)) (fun i => subst c (b i)) := by
  rw [subst₂, subst₂, subst_comp_subst_apply (hasSubst_pair ha hb) hc]
  congr 1
  funext x
  rcases x with ⟨d, i⟩
  fin_cases d <;> rfl

/-- Setting the variables outside an embedding `e` to `0` in `G(a, b)` sets them to `0` in `a`
and `b` (Lemma 2.2, `intnorms.tex` l.113–126). -/
theorem killCompl_subst₂ (e : υ ↪ τ) {G : MvPowerSeries (Fin 2 × Fin g) R}
    {a b : Fin g → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    killCompl e (subst₂ G a b) =
      subst₂ G (fun i => killCompl e (a i)) (fun i => killCompl e (b i)) := by
  rw [subst₂, subst₂, killCompl_subst e (hasSubst_pair ha hb)]
  congr 1
  funext x
  rcases x with ⟨d, i⟩
  fin_cases d <;> rfl

/-- Applying `f : R →+* S` to the coefficients of `G(a, b)` (Lemma 2.2, `intnorms.tex`
l.113–126). -/
theorem map_subst₂ {S : Type*} [CommRing S] (f : R →+* S) {G : MvPowerSeries (Fin 2 × Fin g) R}
    {a b : Fin g → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) :
    (subst₂ G a b).map f = subst₂ (G.map f) (fun i => (a i).map f) (fun i => (b i).map f) := by
  rw [subst₂, subst₂, map_subst (hasSubst_pair ha hb)]
  congr 1
  funext x
  rcases x with ⟨d, i⟩
  fin_cases d <;> rfl

/-- `G(X, 0)` is `G` with the variables `Y_i` set to `0` (Lemma 2.2, `intnorms.tex`
l.113–126). -/
theorem subst₂_X_zero (G : MvPowerSeries (Fin 2 × Fin g) R) :
    subst₂ G (fun i => X (R := R) i) 0 = killCompl (Function.Embedding.sectR 0 (Fin g)) G := by
  have h := killCompl_subst (Function.Embedding.sectR (0 : Fin 2) (Fin g))
    (HasSubst.X (S := R)) G
  rw [show subst (fun s => (X s : MvPowerSeries (Fin 2 × Fin g) R)) G = G from
    congrFun subst_self G] at h
  rw [h, subst₂]
  congr 1
  funext x
  rcases x with ⟨c, i⟩
  fin_cases c
  · exact (killCompl_X i).symm
  · exact (killCompl_X_eq_zero (by simp)).symm

/-- `G(0, Y)` is `G` with the variables `X_i` set to `0` (Lemma 2.2, `intnorms.tex`
l.113–126). -/
theorem subst₂_zero_X (G : MvPowerSeries (Fin 2 × Fin g) R) :
    subst₂ G 0 (fun i => X (R := R) i) = killCompl (Function.Embedding.sectR 1 (Fin g)) G := by
  have h := killCompl_subst (Function.Embedding.sectR (1 : Fin 2) (Fin g))
    (HasSubst.X (S := R)) G
  rw [show subst (fun s => (X s : MvPowerSeries (Fin 2 × Fin g) R)) G = G from
    congrFun subst_self G] at h
  rw [h, subst₂]
  congr 1
  funext x
  rcases x with ⟨c, i⟩
  fin_cases c
  · exact (killCompl_X_eq_zero (by simp)).symm
  · exact (killCompl_X i).symm

end Subst

/-- The components of a formal group law can be substituted (Lemma 2.2, `intnorms.tex`
l.113–126). -/
theorem hasSubst_law : HasSubst F.law :=
  hasSubst_of_constantCoeff_zero F.constantCoeff_law

/-- **The image of a formal group law under a ring homomorphism** `f : R →+* S`: `f` applied to
the coefficients of `F`. For the Frobenius `x ↦ x^p` of a ring of characteristic `p` this is the
twist `F^(p)` in the proof of Lemma 2.2 (`intnorms.tex` l.113–126). -/
@[simps]
def map {S : Type*} [CommRing S] (f : R →+* S) : MvFormalGroup S g where
  law j := (F.law j).map f
  constantCoeff_law j := by rw [constantCoeff_map, F.constantCoeff_law, map_zero]
  coeff_law_single j a i := by
    rw [coeff_map, F.coeff_law_single]
    split_ifs <;> simp
  assoc j := by
    have hX : ∀ (c : Fin 3) (i : Fin g), constantCoeff (X (R := R) (c, i)) = 0 :=
      fun c i => constantCoeff_X _
    have hin : ∀ (c d : Fin 3) (i : Fin g), constantCoeff (subst₂ (F.law i)
        (fun i => X (R := R) (c, i)) (fun i => X (R := R) (d, i))) = 0 :=
      fun c d i => constantCoeff_subst₂ (F.constantCoeff_law i) (hX c) (hX d)
    have hmap : ∀ (c d : Fin 3) (i : Fin g), (subst₂ (F.law i) (fun i => X (R := R) (c, i))
        (fun i => X (R := R) (d, i))).map f = subst₂ ((F.law i).map f)
          (fun i => X (R := S) (c, i)) (fun i => X (R := S) (d, i)) := by
      intro c d i
      rw [map_subst₂ f (hX c) (hX d)]
      simp only [map_X]
    have h := congrArg (MvPowerSeries.map f) (F.assoc j)
    rw [map_subst₂ f (hin 0 1) (hX 2), map_subst₂ f (hX 0) (hin 1 2)] at h
    simpa only [hmap, map_X] using h

/-- **`F(X, 0) = X`** (M. Hazewinkel, *Formal Groups and Applications*, §9.1; Lemma 2.2,
`intnorms.tex` l.113–126). Associativity at `Y = Z = 0` makes `f(X) = F(X, 0)` idempotent under
substitution, and `f ≡ X` modulo terms of degree `2`, so `f = X`
(`MvPowerSeries.eq_X_of_subst_self`). -/
theorem subst₂_law_X_zero (j : Fin g) : subst₂ (F.law j) (fun i => X (R := R) i) 0 = X j := by
  let f : Fin g → MvPowerSeries (Fin g) R := fun j => subst₂ (F.law j) (fun i => X i) 0
  have hX : ∀ i : Fin g, constantCoeff (X (R := R) i) = 0 := fun i => constantCoeff_X i
  have hX3 : ∀ (c : Fin 3) (i : Fin g), constantCoeff (X (R := R) (c, i)) = 0 :=
    fun c i => constantCoeff_X _
  have h0 : ∀ i : Fin g, constantCoeff ((0 : Fin g → MvPowerSeries (Fin g) R) i) = 0 :=
    fun i => by simp
  have hf0 : ∀ i, constantCoeff (f i) = 0 :=
    fun i => constantCoeff_subst₂ (F.constantCoeff_law i) hX h0
  have hsub : HasSubst f := hasSubst_of_constantCoeff_zero hf0
  -- `f(f(X)) = F(f(X), 0)`
  have h1 : ∀ j, subst f (f j) = subst₂ (F.law j) f 0 := fun j => by
    rw [subst_subst₂ hX h0 hsub]
    congr 1
    · funext i
      exact subst_X hsub i
    · funext i
      rw [Pi.zero_apply, ← substAlgHom_apply hsub, map_zero]
  -- `F(f(X), 0) = F(X, 0)`, by associativity at `Y = Z = 0`
  have h2 : ∀ j, subst₂ (F.law j) f 0 = f j := fun j => by
    let e := Function.Embedding.sectR (0 : Fin 3) (Fin g)
    have hk0 : (fun i => killCompl e (X (R := R) ((0 : Fin 3), i))) = fun i => X i :=
      funext fun i => killCompl_X i
    have hk1 : (fun i => killCompl e (X (R := R) ((1 : Fin 3), i))) = 0 :=
      funext fun i => killCompl_X_eq_zero (by simp [e])
    have hk2 : (fun i => killCompl e (X (R := R) ((2 : Fin 3), i))) = 0 :=
      funext fun i => killCompl_X_eq_zero (by simp [e])
    have h := congrArg (killCompl e) (F.assoc j)
    rw [killCompl_subst₂ e (fun i => constantCoeff_subst₂ (F.constantCoeff_law i) (hX3 0)
        (hX3 1)) (hX3 2), killCompl_subst₂ e (hX3 0) (fun i => constantCoeff_subst₂
        (F.constantCoeff_law i) (hX3 1) (hX3 2))] at h
    simp only [killCompl_subst₂ e (hX3 0) (hX3 1), killCompl_subst₂ e (hX3 1) (hX3 2), hk0, hk1,
      hk2, subst₂_zero_zero (F.constantCoeff_law _)] at h
    exact h
  have hf2 : ∀ j, 2 ≤ (f j - X j).order := fun j => by
    refine le_order fun d hd => ?_
    have hd2 : d.degree ≤ 1 := by
      have : (d.degree : ℕ∞) < 2 := hd
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    rw [map_sub, show f j = subst₂ (F.law j) (fun i => X i) 0 from rfl, subst₂_X_zero,
      coeff_killCompl]
    rcases hd2.eq_or_lt with h1 | h1
    · obtain ⟨i, rfl⟩ : d ∈ Set.range fun a => Finsupp.single a 1 := by
        rw [Finsupp.range_single_one]
        exact h1
      rw [Finsupp.embDomain_single, Function.Embedding.sectR_apply, F.coeff_law_single, coeff_X]
      simp [Finsupp.single_left_inj one_ne_zero]
    · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, F.constantCoeff_law, constantCoeff_X, sub_self]
  exact eq_X_of_subst_self hf2 (fun j => (h1 j).trans (h2 j)) j

/-- `F(X, 0) = X`, in the form "setting `Y` to `0` in `F` gives `X`" (Lemma 2.2, `intnorms.tex`
l.113–126). -/
theorem killCompl_law (j : Fin g) :
    killCompl (Function.Embedding.sectR 0 (Fin g)) (F.law j) = X j := by
  rw [← subst₂_X_zero, subst₂_law_X_zero]

/-- **`F(0, Y) = Y`** (M. Hazewinkel, *Formal Groups and Applications*, §9.1; Lemma 2.2,
`intnorms.tex` l.113–126). Associativity at `X = Y = 0` makes `f(Y) = F(0, Y)` idempotent under
substitution, and `f ≡ Y` modulo terms of degree `2`, so `f = Y`
(`MvPowerSeries.eq_X_of_subst_self`). -/
theorem subst₂_law_zero_X (j : Fin g) : subst₂ (F.law j) 0 (fun i => X (R := R) i) = X j := by
  let f : Fin g → MvPowerSeries (Fin g) R := fun j => subst₂ (F.law j) 0 (fun i => X i)
  have hX : ∀ i : Fin g, constantCoeff (X (R := R) i) = 0 := fun i => constantCoeff_X i
  have hX3 : ∀ (c : Fin 3) (i : Fin g), constantCoeff (X (R := R) (c, i)) = 0 :=
    fun c i => constantCoeff_X _
  have h0 : ∀ i : Fin g, constantCoeff ((0 : Fin g → MvPowerSeries (Fin g) R) i) = 0 :=
    fun i => by simp
  have hf0 : ∀ i, constantCoeff (f i) = 0 :=
    fun i => constantCoeff_subst₂ (F.constantCoeff_law i) h0 hX
  have hsub : HasSubst f := hasSubst_of_constantCoeff_zero hf0
  -- `f(f(Y)) = F(0, f(Y))`
  have h1 : ∀ j, subst f (f j) = subst₂ (F.law j) 0 f := fun j => by
    rw [subst_subst₂ h0 hX hsub]
    congr 1
    · funext i
      rw [Pi.zero_apply, ← substAlgHom_apply hsub, map_zero]
    · funext i
      exact subst_X hsub i
  -- `F(0, f(Y)) = F(0, Y)`, by associativity at `X = Y = 0`
  have h2 : ∀ j, subst₂ (F.law j) 0 f = f j := fun j => by
    let e := Function.Embedding.sectR (2 : Fin 3) (Fin g)
    have hk0 : (fun i => killCompl e (X (R := R) ((0 : Fin 3), i))) = 0 :=
      funext fun i => killCompl_X_eq_zero (by simp [e])
    have hk1 : (fun i => killCompl e (X (R := R) ((1 : Fin 3), i))) = 0 :=
      funext fun i => killCompl_X_eq_zero (by simp [e])
    have hk2 : (fun i => killCompl e (X (R := R) ((2 : Fin 3), i))) = fun i => X i :=
      funext fun i => killCompl_X i
    have h := congrArg (killCompl e) (F.assoc j)
    rw [killCompl_subst₂ e (fun i => constantCoeff_subst₂ (F.constantCoeff_law i) (hX3 0)
        (hX3 1)) (hX3 2), killCompl_subst₂ e (hX3 0) (fun i => constantCoeff_subst₂
        (F.constantCoeff_law i) (hX3 1) (hX3 2))] at h
    simp only [killCompl_subst₂ e (hX3 0) (hX3 1), killCompl_subst₂ e (hX3 1) (hX3 2), hk0, hk1,
      hk2, subst₂_zero_zero (F.constantCoeff_law _)] at h
    exact h.symm
  have hf2 : ∀ j, 2 ≤ (f j - X j).order := fun j => by
    refine le_order fun d hd => ?_
    have hd2 : d.degree ≤ 1 := by
      have : (d.degree : ℕ∞) < 2 := hd
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    rw [map_sub, show f j = subst₂ (F.law j) 0 (fun i => X i) from rfl, subst₂_zero_X,
      coeff_killCompl]
    rcases hd2.eq_or_lt with h1 | h1
    · obtain ⟨i, rfl⟩ : d ∈ Set.range fun a => Finsupp.single a 1 := by
        rw [Finsupp.range_single_one]
        exact h1
      rw [Finsupp.embDomain_single, Function.Embedding.sectR_apply, F.coeff_law_single, coeff_X]
      simp [Finsupp.single_left_inj one_ne_zero]
    · obtain rfl : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, F.constantCoeff_law, constantCoeff_X, sub_self]
  exact eq_X_of_subst_self hf2 (fun j => (h1 j).trans (h2 j)) j

/-- **The matrix `J(X) = ∂F/∂Y(X, 0)`** of a formal group law (Lemma 2.2, `intnorms.tex`
l.113–133): `J_{lj}(X) = ∂F_l/∂Y_j(X, 0)` is the coefficient of `Y_j` in `F_l(X, Y)`, as a
series in `X`. -/
def jacobian : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) R) :=
  Matrix.of fun l j => subst₂ (pderiv ((1 : Fin 2), j) (F.law l)) (fun i => X i) 0

/-- The coefficient of `X^A` in `J_{lj}(X)` is the coefficient of `X^A Y_j` in `F_l(X, Y)`
(Lemma 2.2, `intnorms.tex` l.113–126). -/
theorem coeff_jacobian (l j : Fin g) (A : Fin g →₀ ℕ) :
    coeff A (F.jacobian l j) = coeff (Finsupp.embDomain (Function.Embedding.sectR 0 (Fin g)) A +
      Finsupp.single ((1 : Fin 2), j) 1) (F.law l) := by
  rw [jacobian, Matrix.of_apply, subst₂_X_zero, coeff_killCompl, coeff_pderiv,
    Finsupp.embDomain_of_notMem_range _ _ _ (by simp), Nat.cast_zero, zero_add, mul_one]

/-- `J(X) ≡ 1` modulo `X` (Lemma 2.2, `intnorms.tex` l.113–126). -/
theorem constantCoeff_jacobian (l j : Fin g) :
    constantCoeff (F.jacobian l j) = if l = j then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_jacobian, Finsupp.embDomain_zero, zero_add,
    F.coeff_law_single]
  exact if_congr eq_comm rfl rfl

/-- **`J(X)` is invertible** over `R⟦X⟧`, being congruent to the identity modulo `X` (Lemma 2.2,
`intnorms.tex` l.113–133). -/
theorem isUnit_jacobian : IsUnit F.jacobian := by
  rw [isUnit_matrix_iff]
  convert isUnit_one
  ext l j
  rw [Matrix.map_apply, constantCoeff_jacobian, Matrix.one_apply]

/-- **`ψ(F(X, Y))` to first order in `Y`** (Lemma 2.2, `intnorms.tex` l.113–126): at `Y = 0`,
`∂/∂Y_j (ψ(F(X, Y))) = ∑_l (∂_l ψ)(X) J_{lj}(X)`. This is the chain rule, with `F(X, 0) = X`. -/
theorem pderiv_subst_law_X_zero (ψ : MvPowerSeries (Fin g) R) (j : Fin g) :
    subst₂ (pderiv ((1 : Fin 2), j) (subst F.law ψ)) (fun i => X (R := R) i) 0 =
      ∑ l, pderiv l ψ * F.jacobian l j := by
  rw [subst₂_X_zero, pderiv_subst_eq_sum F.hasSubst_law, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, killCompl_subst _ F.hasSubst_law, jacobian, Matrix.of_apply, subst₂_X_zero]
  simp only [killCompl_law]
  rw [show subst (fun s => (X s : MvPowerSeries (Fin g) R)) (pderiv l ψ) = pderiv l ψ from
    congrFun subst_self _]

/-- **The coefficient of `X^A Y_j` in `ψ(F(X, Y))`** is the coefficient of `X^A` in
`∑_l (∂_l ψ)(X) J_{lj}(X)` (Lemma 2.2, `intnorms.tex` l.113–126). -/
theorem coeff_subst_law_embDomain_add_single (ψ : MvPowerSeries (Fin g) R) (A : Fin g →₀ ℕ)
    (j : Fin g) :
    coeff (Finsupp.embDomain (Function.Embedding.sectR 0 (Fin g)) A +
        Finsupp.single ((1 : Fin 2), j) 1) (subst F.law ψ) =
      coeff A (∑ l, pderiv l ψ * F.jacobian l j) := by
  rw [← F.pderiv_subst_law_X_zero, subst₂_X_zero, coeff_killCompl, coeff_pderiv,
    Finsupp.embDomain_of_notMem_range _ _ _ (by simp), Nat.cast_zero, zero_add, mul_one]

/-- **The Frobenius twist** (Lemma 2.2, `intnorms.tex` l.113–126). Over a ring of
characteristic `p`, a series `φ(X^p)` composed with `F` is the series `φ ∘ F^(p)` in the `X_i^p`
and `Y_i^p`, where `F^(p) = F.map (frobenius k p)`: `F_l(X, Y)^p = F^(p)_l(X^p, Y^p)`. -/
theorem subst_law_expand {k : Type*} [CommRing k] (p : ℕ) [ExpChar k p] (hp : p ≠ 0)
    (F : MvFormalGroup k g) (φ : MvPowerSeries (Fin g) k) :
    subst F.law (expand p hp φ) = expand p hp (subst (F.map (frobenius k p)).law φ) :=
  subst_expand_of_expChar p hp F.hasSubst_law φ

/-! ### Invariant differentials and the logarithm

Tools for Lemma 2.2 (`intnorms.tex`, lines 127–133), following M. Hazewinkel, *Formal Groups and
Applications*, §§5.4 and 10.4, and A. Fröhlich, *Formal Groups*, Ch. IV, §1: the forms
`ω = J(X)⁻¹ dX` are invariant under translation, and closed when the law is commutative. Over a
`ℚ`-algebra they integrate to the logarithm (`MvPowerSeries.exists_pderiv_eq`). -/

/-- **`ψ(F(X, 0)) = ψ(X)`**: setting `Y` to `0` in `ψ(F(X, Y))` gives `ψ` back (Lemma 2.2,
`intnorms.tex` l.127–133). -/
theorem killCompl_subst_law (ψ : MvPowerSeries (Fin g) R) :
    killCompl (Function.Embedding.sectR 0 (Fin g)) (subst F.law ψ) = ψ := by
  rw [killCompl_subst _ F.hasSubst_law]
  simp only [killCompl_law]
  exact congrFun subst_self ψ

/-- `∂F_l/∂Y_j` at `Y = 0` is `J_{lj}(X)` (Lemma 2.2, `intnorms.tex` l.127–133). -/
theorem killCompl_pderiv_law (l j : Fin g) :
    killCompl (Function.Embedding.sectR 0 (Fin g)) (pderiv ((1 : Fin 2), j) (F.law l)) =
      F.jacobian l j := by
  rw [jacobian, Matrix.of_apply, subst₂_X_zero]

/-- `∂/∂Y_j (ψ(F(X, Y)))` at `Y = 0` is `∑_l (∂_l ψ)(X) J_{lj}(X)`: the identity
`MvFormalGroup.pderiv_subst_law_X_zero`, with `Y` set to `0` by `killCompl` (Lemma 2.2,
`intnorms.tex` l.127–133). -/
theorem killCompl_pderiv_subst_law (ψ : MvPowerSeries (Fin g) R) (j : Fin g) :
    killCompl (Function.Embedding.sectR 0 (Fin g)) (pderiv ((1 : Fin 2), j) (subst F.law ψ)) =
      ∑ l, pderiv l ψ * F.jacobian l j := by
  rw [← subst₂_X_zero, F.pderiv_subst_law_X_zero]

/-- **Translating `J`** (Lemma 2.2, `intnorms.tex` l.127–133; A. Fröhlich, *Formal Groups*,
Ch. IV, §1): `J(F(X, Y)) = ∂F/∂Y(X, Y) · J(Y)`. Differentiate `F(F(X, Y), Z) = F(X, F(Y, Z))` in
`Z_j` at `Z = 0`: the left side gives `J_{lj}(F(X, Y))`, and by the chain rule the right side
gives `∑_m ∂F_l/∂Y_m(X, Y) J_{mj}(Y)`. -/
theorem subst_law_jacobian (l j : Fin g) :
    subst F.law (F.jacobian l j) = ∑ m, pderiv ((1 : Fin 2), m) (F.law l) *
      subst (fun i => X (R := R) ((1 : Fin 2), i)) (F.jacobian m j) := by
  classical
  -- `e (c, i) = (c, i)` and `e' (c, i) = (c + 1, i)` embed two blocks of variables into three
  let e : Fin 2 × Fin g ↪ Fin 3 × Fin g := Fin.castSuccEmb.prodMap (Function.Embedding.refl _)
  let e' : Fin 2 × Fin g ↪ Fin 3 × Fin g := (Fin.succEmb 2).prodMap (Function.Embedding.refl _)
  have hX : ∀ i : Fin g, constantCoeff (X (R := R) i) = 0 := fun i => constantCoeff_X i
  have h0 : ∀ i : Fin g, constantCoeff ((0 : Fin g → MvPowerSeries (Fin g) R) i) = 0 :=
    fun i => by simp
  have hXe : HasSubst fun x => (X (e x) : MvPowerSeries (Fin 3 × Fin g) R) :=
    hasSubst_of_constantCoeff_zero fun x => constantCoeff_X _
  have hXe' : HasSubst fun x => (X (e' x) : MvPowerSeries (Fin 3 × Fin g) R) :=
    hasSubst_of_constantCoeff_zero fun x => constantCoeff_X _
  have hX1 : HasSubst fun i => (X ((1 : Fin 2), i) : MvPowerSeries (Fin 2 × Fin g) R) :=
    hasSubst_of_constantCoeff_zero fun x => constantCoeff_X _
  have hcXe : ∀ i, constantCoeff (subst (fun x => (X (e x) : MvPowerSeries (Fin 3 × Fin g) R))
      (F.law i)) = 0 := fun i =>
    constantCoeff_subst_eq_zero hXe (fun x => constantCoeff_X _) (F.constantCoeff_law i)
  have hcXe' : ∀ i, constantCoeff (subst (fun x => (X (e' x) : MvPowerSeries (Fin 3 × Fin g) R))
      (F.law i)) = 0 := fun i =>
    constantCoeff_subst_eq_zero hXe' (fun x => constantCoeff_X _) (F.constantCoeff_law i)
  -- `F(X, Y)` and `F(Y, Z)` are series in the variables of `e` and of `e'`
  have hU : (fun i => subst₂ (F.law i) (fun i => X (R := R) ((0 : Fin 3), i))
      (fun i => X ((1 : Fin 3), i))) = fun i => subst (fun x => X (e x)) (F.law i) := by
    funext i
    rw [subst₂]
    congr 1
    funext x
    rcases x with ⟨c, i⟩
    fin_cases c <;> rfl
  have hV : (fun i => subst₂ (F.law i) (fun i => X (R := R) ((1 : Fin 3), i))
      (fun i => X ((2 : Fin 3), i))) = fun i => subst (fun x => X (e' x)) (F.law i) := by
    funext i
    rw [subst₂]
    congr 1
    funext x
    rcases x with ⟨c, i⟩
    fin_cases c <;> rfl
  -- setting `Z` to `0` in a series in `Y` and `Z`
  have hkey : ∀ G : MvPowerSeries (Fin 2 × Fin g) R,
      killCompl e (subst (fun x => (X (e' x) : MvPowerSeries (Fin 3 × Fin g) R)) G) =
        subst (fun i => X (R := R) ((1 : Fin 2), i)) (subst₂ G (fun i => X (R := R) i) 0) := by
    intro G
    rw [killCompl_subst e hXe', subst_subst₂ hX h0 hX1, subst₂]
    congr 1
    funext x
    rcases x with ⟨c, i⟩
    fin_cases c
    · exact (killCompl_X (e := e) ((1 : Fin 2), i)).trans (subst_X hX1 i).symm
    · refine (killCompl_X_eq_zero ?_).trans ?_
      · rintro ⟨⟨c, i'⟩, h⟩
        simp [e, e', Prod.ext_iff, Fin.ext_iff] at h
        omega
      · show (0 : MvPowerSeries (Fin 2 × Fin g) R) =
          subst (fun i => X (R := R) ((1 : Fin 2), i)) (0 : MvPowerSeries (Fin g) R)
        rw [← substAlgHom_apply hX1, map_zero]
  -- differentiate the left side of associativity in `Z_j` at `Z = 0`
  have hL : killCompl e (pderiv ((2 : Fin 3), j) (subst₂ (F.law l)
      (fun i => subst (fun x => (X (e x) : MvPowerSeries (Fin 3 × Fin g) R)) (F.law i))
      (fun i => X ((2 : Fin 3), i)))) = subst F.law (F.jacobian l j) := by
    have hw := hasSubst_pair hcXe (fun i => constantCoeff_X (R := R) ((2 : Fin 3), i))
    have h2 : ((2 : Fin 3), j) ∉ Set.range e := by
      rintro ⟨⟨c, i'⟩, h⟩
      simp [e, Prod.ext_iff, Fin.ext_iff] at h
      omega
    rw [subst₂, pderiv_subst_eq_sum hw, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      pderiv_subst_X_embedding_of_notMem e _ h2, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j (fun i _ hi => by
        rw [pderiv_X_of_ne (by simpa [Prod.ext_iff] using hi), mul_zero])
      (fun h => absurd (Finset.mem_univ j) h), pderiv_X_self, mul_one, killCompl_subst e hw,
      jacobian, Matrix.of_apply, subst_subst₂ hX h0 F.hasSubst_law, subst₂]
    congr 1
    funext x
    rcases x with ⟨c, i⟩
    fin_cases c
    · exact (killCompl_subst_X_embedding e (F.law i)).trans (subst_X F.hasSubst_law i).symm
    · refine (killCompl_X_eq_zero ?_).trans ?_
      · rintro ⟨⟨c, i'⟩, h⟩
        simp [e, Prod.ext_iff, Fin.ext_iff] at h
        omega
      · show (0 : MvPowerSeries (Fin 2 × Fin g) R) = subst F.law (0 : MvPowerSeries (Fin g) R)
        rw [← substAlgHom_apply F.hasSubst_law, map_zero]
  -- differentiate the right side of associativity in `Z_j` at `Z = 0`
  have hR : killCompl e (pderiv ((2 : Fin 3), j) (subst₂ (F.law l)
      (fun i => X (R := R) ((0 : Fin 3), i))
      (fun i => subst (fun x => (X (e' x) : MvPowerSeries (Fin 3 × Fin g) R)) (F.law i)))) =
      ∑ m, pderiv ((1 : Fin 2), m) (F.law l) *
        subst (fun i => X (R := R) ((1 : Fin 2), i)) (F.jacobian m j) := by
    have hw := hasSubst_pair (fun i => constantCoeff_X (R := R) ((0 : Fin 3), i)) hcXe'
    have h0' : ∀ i, pderiv ((2 : Fin 3), j) (X (R := R) ((0 : Fin 3), i)) = 0 := fun i =>
      pderiv_X_of_ne (by simp [Prod.ext_iff])
    have h1' : ∀ i, pderiv ((2 : Fin 3), j)
        (subst (fun x => (X (e' x) : MvPowerSeries (Fin 3 × Fin g) R)) (F.law i)) =
          subst (fun x => (X (e' x) : MvPowerSeries (Fin 3 × Fin g) R))
            (pderiv ((1 : Fin 2), j) (F.law i)) := fun i =>
      pderiv_subst_X_embedding e' (F.law i) ((1 : Fin 2), j)
    -- setting `Z` to `0` in the tuple `(X, F(Y, Z))` gives `(X, Y)`
    have hw0 : (fun x => killCompl e (![fun i => X (R := R) ((0 : Fin 3), i),
        fun i => subst (fun x => (X (e' x) : MvPowerSeries (Fin 3 × Fin g) R)) (F.law i)]
          x.1 x.2)) = fun x => X x := by
      funext x
      rcases x with ⟨c, i⟩
      fin_cases c
      · exact killCompl_X (e := e) ((0 : Fin 2), i)
      · exact (hkey (F.law i)).trans (by rw [subst₂_law_X_zero, subst_X hX1]; rfl)
    rw [subst₂, pderiv_subst_eq_sum hw, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0', h1', mul_zero,
      Finset.sum_const_zero, zero_add, map_sum, map_mul, killCompl_subst e hw, hkey, hw0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show subst (fun x => (X x : MvPowerSeries (Fin 2 × Fin g) R)) = id from subst_self]
    rfl
  have h := F.assoc l
  rw [hU, hV] at h
  rw [← hL, ← hR, h]

/-- **The forms `ω = J(X)⁻¹ dX` are invariant** (Lemma 2.2, `intnorms.tex` l.127–133;
A. Fröhlich, *Formal Groups*, Ch. IV, §1): `J(F(X, Y))⁻¹ · ∂F/∂Y(X, Y) = J(Y)⁻¹`, so the
translation `Y ↦ F(X, Y)` pulls `ω_k = ∑_i (J⁻¹)_{ki} dX_i` back to `ω_k(Y)`. This is
`MvFormalGroup.subst_law_jacobian`, multiplied by `J(F(X, Y))⁻¹` and `J(Y)⁻¹`. -/
theorem sum_subst_law_inv_jacobian_mul_pderiv (k j : Fin g) :
    ∑ l, subst F.law (F.jacobian⁻¹ k l) * pderiv ((1 : Fin 2), j) (F.law l) =
      subst (fun i => X (R := R) ((1 : Fin 2), i)) (F.jacobian⁻¹ k j) := by
  classical
  have hdet : IsUnit F.jacobian.det := (Matrix.isUnit_iff_isUnit_det _).mp F.isUnit_jacobian
  have hX1 : HasSubst fun i => (X ((1 : Fin 2), i) : MvPowerSeries (Fin 2 × Fin g) R) :=
    hasSubst_of_constantCoeff_zero fun x => constantCoeff_X _
  let s := substAlgHom (R := R) F.hasSubst_law
  let t := substAlgHom (R := R) hX1
  let P : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin 2 × Fin g) R) :=
    Matrix.of fun l m => pderiv ((1 : Fin 2), m) (F.law l)
  have h1 : F.jacobian.map s = P * F.jacobian.map t := by
    ext l j
    simp [s, t, P, Matrix.mul_apply, F.subst_law_jacobian]
  have h2 : F.jacobian⁻¹.map s * P = F.jacobian⁻¹.map t := by
    calc F.jacobian⁻¹.map s * P
        = F.jacobian⁻¹.map s * P * (F.jacobian * F.jacobian⁻¹).map t := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero t) (map_one t), mul_one]
      _ = (F.jacobian⁻¹ * F.jacobian).map s * F.jacobian⁻¹.map t := by
          simp only [Matrix.map_mul, h1, mul_assoc]
      _ = F.jacobian⁻¹.map t := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.map_one _ (map_zero s) (map_one s), one_mul]
  have := congrFun (congrFun h2 k) j
  simpa [s, t, P, Matrix.mul_apply] using this

/-- `J(X)⁻¹ ≡ 1` modulo `X` (Lemma 2.2, `intnorms.tex` l.127–133). -/
theorem constantCoeff_inv_jacobian (a b : Fin g) :
    constantCoeff (F.jacobian⁻¹ a b) = if a = b then 1 else 0 := by
  classical
  have hdet : IsUnit F.jacobian.det := (Matrix.isUnit_iff_isUnit_det _).mp F.isUnit_jacobian
  have h := congrArg (Matrix.map · constantCoeff) (Matrix.nonsing_inv_mul _ hdet)
  have hJ0 : F.jacobian.map constantCoeff = 1 := by
    ext a b
    rw [Matrix.map_apply, constantCoeff_jacobian, Matrix.one_apply]
  simp only [Matrix.map_mul, hJ0, mul_one, Matrix.map_one _ (map_zero _) (map_one _)] at h
  rw [← Matrix.one_apply, ← h, Matrix.map_apply]

/-- For a commutative law, the coefficient of `X_a Y_b` in `F_k(X, Y)` is that of `X_b Y_a`: the
quadratic part of `F` is symmetric (Lemma 2.2, `intnorms.tex` l.127–133). -/
theorem IsComm.coeff_single_add_single {F : MvFormalGroup R g} (hF : F.IsComm) (k a b : Fin g) :
    coeff (Finsupp.single ((0 : Fin 2), a) 1 + Finsupp.single ((1 : Fin 2), b) 1) (F.law k) =
      coeff (Finsupp.single ((0 : Fin 2), b) 1 + Finsupp.single ((1 : Fin 2), a) 1)
        (F.law k) := by
  classical
  let s : Fin 2 × Fin g ↪ Fin 2 × Fin g :=
    (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)).toEmbedding
  have hs : subst₂ (F.law k) (fun i => X (R := R) ((1 : Fin 2), i))
      (fun i => X ((0 : Fin 2), i)) = rename s (F.law k) := by
    rw [rename_eq_subst, subst₂]
    congr 1
    funext x
    rcases x with ⟨c, i⟩
    fin_cases c <;> simp [s]
  have h := hF k
  rw [hs] at h
  conv_rhs => rw [← h]
  rw [show Finsupp.single ((0 : Fin 2), b) 1 + Finsupp.single ((1 : Fin 2), a) 1 =
      Finsupp.embDomain s (Finsupp.single ((0 : Fin 2), a) 1 +
        Finsupp.single ((1 : Fin 2), b) 1) by
    simp [s, Finsupp.embDomain_add, Finsupp.embDomain_single, add_comm],
    coeff_embDomain_rename]

/-- **The invariant forms of a commutative law are closed** (Lemma 2.2, `intnorms.tex`
l.127–133; M. Hazewinkel, *Formal Groups and Applications*, §5.4; A. Fröhlich, *Formal Groups*,
Ch. IV, §1, Prop. 1): `ω_k = ∑_i (J⁻¹)_{ki} dX_i` satisfies `∂_i (J⁻¹)_{kj} = ∂_j (J⁻¹)_{ki}`,
over any commutative ring.

Proof: differentiate the invariance `J⁻¹(F(X, Y)) ∂F/∂Y(X, Y) = J⁻¹(Y)` in `Y_a` at `Y = 0`. With
`B_{ml} = ∂_m (J⁻¹)_{kl}`, this gives `(Jᵀ B J)_{ab} + ∑_l (J⁻¹)_{kl} ∂²F_l/∂Y_a∂Y_b(X, 0) =
∂_a (J⁻¹)_{kb}(0)`. The second derivatives are symmetric in `a` and `b`. So is the right side:
`∂_a (J⁻¹)_{kb}(0) = -∂_a J_{kb}(0)` is minus the coefficient of `X_a Y_b` in `F_k`, and `F` is
commutative. Hence `Jᵀ B J` is symmetric, and so is `B`, as `J` is invertible. -/
theorem pderiv_inv_jacobian_comm (hF : F.IsComm) (k i j : Fin g) :
    pderiv i (F.jacobian⁻¹ k j) = pderiv j (F.jacobian⁻¹ k i) := by
  classical
  have hJ := F.isUnit_jacobian
  have hdet : IsUnit F.jacobian.det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  -- the constant term of `∂_a f` is the coefficient of `X_a`
  have hcc : ∀ (a : Fin g) (f : MvPowerSeries (Fin g) R),
      constantCoeff (pderiv a f) = coeff (Finsupp.single a 1) f := fun a f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
    simp
  -- the linear terms of `J⁻¹` are those of `-J`, which are symmetric as `F` is commutative
  have hlin : ∀ a b, constantCoeff (pderiv a (F.jacobian⁻¹ k b)) =
      -constantCoeff (pderiv a (F.jacobian k b)) := by
    intro a b
    have h := congrArg (fun A => constantCoeff (pderiv a (A k b)))
      (Matrix.nonsing_inv_mul _ hdet)
    simp only [Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      F.constantCoeff_inv_jacobian, constantCoeff_jacobian] at h
    have h1 : pderiv a ((1 : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) R)) k b) = 0 := by
      rw [Matrix.one_apply]
      split_ifs
      exacts [pderiv_one, map_zero _]
    rw [h1, map_zero] at h
    simp only [Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    linear_combination h
  have hsymm : ∀ a b, constantCoeff (pderiv a (F.jacobian⁻¹ k b)) =
      constantCoeff (pderiv b (F.jacobian⁻¹ k a)) := by
    intro a b
    rw [hlin, hlin, hcc, hcc, coeff_jacobian, coeff_jacobian, Finsupp.embDomain_single,
      Finsupp.embDomain_single, Function.Embedding.sectR_apply,
      Function.Embedding.sectR_apply, hF.coeff_single_add_single]
  -- the second-order terms of `J⁻¹(F(X, Y)) ∂F/∂Y(X, Y) = J⁻¹(Y)` in `Y`
  have hsec : ∀ a b, ∑ l, (∑ m, F.jacobian m a * pderiv m (F.jacobian⁻¹ k l)) *
      F.jacobian l b = C (constantCoeff (pderiv a (F.jacobian⁻¹ k b))) -
        ∑ l, F.jacobian⁻¹ k l * killCompl (Function.Embedding.sectR 0 (Fin g))
          (pderiv ((1 : Fin 2), a) (pderiv ((1 : Fin 2), b) (F.law l))) := by
    intro a b
    have h := congrArg (fun f => killCompl (Function.Embedding.sectR 0 (Fin g))
      (pderiv ((1 : Fin 2), a) f)) (F.sum_subst_law_inv_jacobian_mul_pderiv k b)
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      F.killCompl_subst_law, F.killCompl_pderiv_law, F.killCompl_pderiv_subst_law] at h
    have hY : pderiv ((1 : Fin 2), a) (subst (fun i => X (R := R) ((1 : Fin 2), i))
        (F.jacobian⁻¹ k b)) =
          subst (fun i => X (R := R) ((1 : Fin 2), i)) (pderiv a (F.jacobian⁻¹ k b)) :=
      pderiv_subst_X_embedding (Function.Embedding.sectR 1 (Fin g)) _ a
    have hY0 : killCompl (Function.Embedding.sectR 0 (Fin g))
        (subst (fun i => X (R := R) ((1 : Fin 2), i)) (pderiv a (F.jacobian⁻¹ k b))) =
          C (constantCoeff (pderiv a (F.jacobian⁻¹ k b))) :=
      killCompl_subst_X_of_notMem _ (b := fun i => ((1 : Fin 2), i)) (fun i => by simp) _
    rw [hY, hY0] at h
    rw [eq_sub_iff_add_eq, ← h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [add_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by ring
  -- so `Jᵀ B J` is symmetric, where `B_{ml} = ∂_m (J⁻¹)_{kl}`, and hence so is `B`
  let B : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) R) :=
    Matrix.of fun m l => pderiv m (F.jacobian⁻¹ k l)
  have hT : (F.jacobian.transpose * B * F.jacobian).transpose =
      F.jacobian.transpose * B * F.jacobian := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.transpose_apply, Matrix.mul_apply, B, Matrix.of_apply]
    rw [hsec b a, hsec a b, hsymm b a]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [pderiv_comm ((1 : Fin 2), b)]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc] at hT
  have hBt : B.transpose = B :=
    ((Matrix.isUnit_transpose F.jacobian).mpr hJ).mul_left_cancel (hJ.mul_right_cancel hT)
  exact (congrFun (congrFun hBt i) j).symm

/-- **The logarithm and its integrality** (Lemma 2.2, `intnorms.tex`, lines 127–133). A
commutative formal group law `F` over `R` has a logarithm `ℓ = ∑ c_I X^I` over every `ℚ`-algebra
`K` under `R`, such that `I_i c_I` comes from `R` for all `I` and `i`. In particular `|I| c_I`
comes from `R`: this is the preliminary estimate `v_p(c_I) ≥ -v_p(|I|)` of the manuscript, "by
radial integration of the integral invariant forms".

Proof sketch. The matrix `J(X) = (∂F_i/∂Y_j(X, 0))` is congruent to the identity modulo `X`, so
it is invertible over `R[[X]]`. The components of `J(X)⁻¹ dX` are invariant `1`-forms with
coefficients in `R`. They are closed: their differentials are invariant `2`-forms, determined by
their values at `0`, where they come from the antisymmetric part of the quadratic terms of `F`.
That part vanishes since `F` is commutative. Over `K`, integrate to `ℓ` with `ℓ(0) = 0` and
`dℓ = J(X)⁻¹ dX`. By invariance, `ℓ(F(X, Y)) - ℓ(X) - ℓ(Y)` has zero partial derivatives, and it
vanishes at `0`. Finally, `I_i c_I` is the coefficient of `X^(I - e_i)` in `∂ℓ_k/∂X_i`.

Proof: from `MvFormalGroup.pderiv_inv_jacobian_comm`, `MvPowerSeries.exists_pderiv_eq`,
`MvFormalGroup.sum_subst_law_inv_jacobian_mul_pderiv` and
`MvPowerSeries.eq_zero_of_killCompl_eq_zero`. -/
theorem exists_isLogarithm {K : Type*} [CommRing K] [Algebra ℚ K] (φ : R →+* K)
    (hF : F.IsComm) :
    ∃ ℓ : Fin g → MvPowerSeries (Fin g) K, F.IsLogarithm φ ℓ ∧
      ∀ k (I : Fin g →₀ ℕ) i, ∃ a : R, φ a = (I i : K) * coeff I (ℓ k) := by
  classical
  -- integrate the closed invariant forms `ω_k = ∑_i (J⁻¹)_{ki} dX_i` over `K`
  choose ℓ hℓ0 hℓ using fun k => exists_pderiv_eq (fun i => (F.jacobian⁻¹ k i).map φ)
    fun i j => by rw [pderiv_map, pderiv_map, F.pderiv_inv_jacobian_comm hF]
  refine ⟨ℓ, ⟨hℓ0, fun k i => ?_, fun k => ?_⟩, fun k I i => ?_⟩
  · -- the linear part of `ℓ` is `X`, as `J(0) = 1`
    have h := congrArg (coeff 0) (hℓ k i)
    rw [coeff_pderiv, zero_add, coeff_zero_eq_constantCoeff_apply, constantCoeff_map,
      F.constantCoeff_inv_jacobian] at h
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] at h
    rw [h, apply_ite φ, map_one, map_zero]
    exact if_congr eq_comm rfl rfl
  · -- `ℓ(F(X, Y)) - ℓ(X) - ℓ(Y)` vanishes at `Y = 0` and has zero derivatives in `Y`
    have hX1 : HasSubst fun i => (X ((1 : Fin 2), i) : MvPowerSeries (Fin 2 × Fin g) R) :=
      hasSubst_of_constantCoeff_zero fun x => constantCoeff_X _
    have hlaw : HasSubst fun i => (F.law i).map φ := (F.map φ).hasSubst_law
    have hk0 : killCompl (Function.Embedding.sectR 0 (Fin g))
        (subst (fun i => (F.law i).map φ) (ℓ k)) = ℓ k :=
      (F.map φ).killCompl_subst_law (ℓ k)
    have hk1 : killCompl (Function.Embedding.sectR 0 (Fin g))
        (subst (fun i => X (R := K) ((0 : Fin 2), i)) (ℓ k)) = ℓ k :=
      killCompl_subst_X_embedding _ _
    have hk2 : killCompl (Function.Embedding.sectR 0 (Fin g))
        (subst (fun i => X (R := K) ((1 : Fin 2), i)) (ℓ k)) = C (constantCoeff (ℓ k)) :=
      killCompl_subst_X_of_notMem _ (b := fun i => ((1 : Fin 2), i)) (fun i => by simp) _
    rw [← sub_eq_zero, ← sub_sub]
    refine eq_zero_of_killCompl_eq_zero (Function.Embedding.sectR 0 (Fin g)) ?_ ?_
    · rw [map_sub, map_sub, hk0, hk1, hk2, hℓ0, map_zero, sub_self, sub_zero]
    · rintro ⟨c, j⟩ ht
      fin_cases c
      · exact absurd ⟨j, rfl⟩ ht
      have hd0 : pderiv ((1 : Fin 2), j) (subst (fun i => X (R := K) ((0 : Fin 2), i)) (ℓ k)) =
          0 := pderiv_subst_X_embedding_of_notMem (Function.Embedding.sectR 0 (Fin g)) _
            (t := ((1 : Fin 2), j)) (by simp)
      have hd1 : pderiv ((1 : Fin 2), j) (subst (fun i => X (R := K) ((1 : Fin 2), i)) (ℓ k)) =
          subst (fun i => X (R := K) ((1 : Fin 2), i)) (pderiv j (ℓ k)) :=
        pderiv_subst_X_embedding (Function.Embedding.sectR 1 (Fin g)) _ j
      -- the invariance of the forms, mapped to `K`
      have h := congrArg (MvPowerSeries.map φ) (F.sum_subst_law_inv_jacobian_mul_pderiv k j)
      simp only [map_sum, map_mul, map_subst F.hasSubst_law, ← pderiv_map, map_subst hX1,
        map_X] at h
      change pderiv ((1 : Fin 2), j) _ = 0
      rw [map_sub, map_sub, pderiv_subst_eq_sum hlaw, hd0, hd1, sub_zero]
      simp only [hℓ]
      rw [h, sub_self]
  · -- `I_i c_I` is a coefficient of `(J⁻¹)_{ki}`
    by_cases hI : I i = 0
    · exact ⟨0, by rw [map_zero, hI, Nat.cast_zero, zero_mul]⟩
    · refine ⟨coeff (I - Finsupp.single i 1) (F.jacobian⁻¹ k i), ?_⟩
      have h1 : 1 ≤ I i := Nat.one_le_iff_ne_zero.mpr hI
      have h := congrArg (coeff (I - Finsupp.single i 1)) (hℓ k i)
      rw [coeff_pderiv, coeff_map, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1),
        Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub h1, Nat.cast_one,
        sub_add_cancel] at h
      rw [← h, mul_comm]

/-- **Series invariant modulo `Y^q` are series in `X^q`** (Lemma 2.2, `intnorms.tex`,
lines 113–126, in formal coordinates). Let `k` have characteristic `p` and `q = p^s`. If a power
series `φ` over `k` satisfies `φ(F(X, Y)) ≡ φ(X)` modulo `(Y_1^q, …, Y_g^q)`, then `φ` is a series
in the `X_i^q`: its coefficient at every exponent `I` with some `I_i` not divisible by `q`
vanishes. Applied to `φ = [p^(r(D-1))]_F` modulo `𝔪_E`, this turns the kernel criterion for
`[p^(r(D-1))]` and `F^(rD)` into `MvFormalGroup.FrobeniusCongruence`.

Proof sketch. Induction on `s`; for `s = 0` there is nothing to prove. The coefficient of `Y_j`
in `φ(F(X, Y)) - φ(X)` is `∑_i ∂_iφ(X) ∂F_i/∂Y_j(X, 0)`. The matrix `(∂F_i/∂Y_j(X, 0))` is
congruent to the identity modulo `X`, so it is invertible, and every partial derivative of `φ`
vanishes. As `p` is zero in `k`, this gives `φ = φ₁(X_1^p, …, X_g^p)`. Since
`F(X, Y)^p = F^(p)(X^p, Y^p)`, where `F^(p)` has the coefficients of `F` raised to the power
`p`, the series `φ₁` satisfies the hypothesis for the formal group law `F^(p)` and `s - 1`.

Proof: from `MvFormalGroup.coeff_subst_law_embDomain_add_single`,
`MvFormalGroup.isUnit_jacobian` and `MvFormalGroup.subst_law_expand`. -/
theorem coeff_eq_zero_of_subst_law_sub {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (F : MvFormalGroup k g) (s : ℕ) (φ : MvPowerSeries (Fin g) k)
    (h : ∀ J : Fin 2 × Fin g →₀ ℕ, (∀ i, J ((1 : Fin 2), i) < p ^ s) →
      coeff J (MvPowerSeries.subst F.law φ -
        MvPowerSeries.subst (fun i => X (R := k) ((0 : Fin 2), i)) φ) = 0)
    (I : Fin g →₀ ℕ) (hI : ∃ i, ¬ p ^ s ∣ I i) : coeff I φ = 0 := by
  have hp : p.Prime := Fact.out
  have : ExpChar k p := ExpChar.prime hp
  have hX0 : HasSubst (fun i : Fin g => X (R := k) ((0 : Fin 2), i)) :=
    hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _
  have hdiv : ∀ I : Fin g →₀ ℕ, (∀ l, p ∣ I l) → ∃ A : Fin g →₀ ℕ, p • A = I := fun I hI =>
    ⟨I.mapRange (· / p) (Nat.zero_div p), by ext l; simp [Nat.mul_div_cancel' (hI l)]⟩
  induction s generalizing F φ I with
  | zero =>
    obtain ⟨i, hi⟩ := hI
    exact (hi (by simp)).elim
  | succ s ih =>
    -- `φ(X)` has no monomial involving a variable `Y_j`
    have hY : ∀ (J : Fin 2 × Fin g →₀ ℕ) (j : Fin g), J ((1 : Fin 2), j) ≠ 0 →
        coeff J (subst (fun i => X (R := k) ((0 : Fin 2), i)) φ) = 0 := fun J j hj =>
      coeff_subst_X_embedding_eq_zero (Function.Embedding.sectR 0 (Fin g)) φ (by simp) hj
    -- Step 1: the coefficients of `Y_j` give `∑_l (∂_l φ) J_{lj} = 0`, so `∂_l φ = 0`
    have hvec : ∀ j, ∑ l, pderiv l φ * F.jacobian l j = 0 := by
      intro j
      ext A
      have hJ1 : (Finsupp.embDomain (Function.Embedding.sectR (0 : Fin 2) (Fin g)) A +
          Finsupp.single ((1 : Fin 2), j) 1 : Fin 2 × Fin g →₀ ℕ) ((1 : Fin 2), j) = 1 := by
        rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ (by simp),
          Finsupp.single_eq_same, zero_add]
      have hJ := h (Finsupp.embDomain (Function.Embedding.sectR (0 : Fin 2) (Fin g)) A +
          Finsupp.single ((1 : Fin 2), j) 1) fun i => by
        rw [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ (by simp), zero_add]
        calc (Finsupp.single ((1 : Fin 2), j) 1) ((1 : Fin 2), i) ≤ 1 := by
              rw [Finsupp.single_apply]
              split_ifs <;> simp
          _ < p ^ (s + 1) := Nat.one_lt_pow (Nat.succ_ne_zero s) hp.one_lt
      rw [map_sub, hY _ j (by rw [hJ1]; exact one_ne_zero), sub_zero,
        F.coeff_subst_law_embDomain_add_single] at hJ
      rw [hJ, map_zero]
    have hder : ∀ l, pderiv l φ = 0 := by
      have hdet : IsUnit F.jacobian.det :=
        (Matrix.isUnit_iff_isUnit_det _).mp F.isUnit_jacobian
      have hv : Matrix.vecMul (fun l => pderiv l φ) F.jacobian = 0 := funext hvec
      have := congrArg (fun v => Matrix.vecMul v F.jacobian⁻¹) hv
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact fun l => congrFun this l
    -- as `p = 0` in `k`, `coeff I φ = 0` unless `p ∣ I l` for every `l`
    have step1 : ∀ (I : Fin g →₀ ℕ) (l : Fin g), ¬ p ∣ I l → coeff I φ = 0 := by
      intro I l hl
      have hIl : 1 ≤ I l := Nat.one_le_iff_ne_zero.mpr fun h0 => hl (h0 ▸ dvd_zero p)
      have hc := congrArg (coeff (I - Finsupp.single l 1)) (hder l)
      rw [coeff_pderiv, map_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hIl),
        Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub hIl, Nat.cast_one,
        sub_add_cancel] at hc
      have hu : IsUnit ((I l : ℕ) : k) := by
        have : IsUnit ((I l : ℕ) : ZMod p) := by
          rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (ZMod p) p]
          exact hl
        simpa using this.map (ZMod.castHom (dvd_refl p) k)
      exact hu.mul_left_eq_zero.mp hc
    -- Step 2: `φ = φ₁(X^p)`
    obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : MvPowerSeries (Fin g) k, ∀ A, coeff A φ₁ = coeff (p • A) φ :=
      ⟨fun A => coeff (p • A) φ, fun A => rfl⟩
    have hφ : φ = expand p hp.ne_zero φ₁ := by
      ext I
      by_cases hall : ∀ l, p ∣ I l
      · obtain ⟨A, rfl⟩ := hdiv I hall
        rw [coeff_expand_smul, hφ₁]
      · obtain ⟨l, hl⟩ := not_forall.mp hall
        rw [step1 I l hl, coeff_expand_of_not_dvd p hp.ne_zero φ₁ hl]
    -- Step 3: `φ₁` satisfies the hypothesis for `F^(p)` and `s`
    have hφ₁0 := ih (F.map (frobenius k p)) φ₁ fun J hJ => by
      have hpJ := h (p • J) fun i => by
        rw [Finsupp.smul_apply, smul_eq_mul, pow_succ']
        exact (Nat.mul_lt_mul_left hp.pos).mpr (hJ i)
      rw [hφ, F.subst_law_expand p hp.ne_zero, subst_expand_of_expChar p hp.ne_zero hX0] at hpJ
      simp only [map_X] at hpJ
      rwa [← map_sub, coeff_expand_smul] at hpJ
    -- conclusion
    obtain ⟨i, hi⟩ := hI
    by_cases hall : ∀ l, p ∣ I l
    · obtain ⟨A, rfl⟩ := hdiv I hall
      rw [hφ, coeff_expand_smul]
      refine hφ₁0 A ⟨i, fun hd => hi ?_⟩
      rw [Finsupp.smul_apply, smul_eq_mul, pow_succ']
      exact mul_dvd_mul_left p hd
    · obtain ⟨l, hl⟩ := not_forall.mp hall
      exact step1 I l hl

end MvFormalGroup

end SectionConjecture
