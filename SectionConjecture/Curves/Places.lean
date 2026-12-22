import Mathlib

/-!
# Function fields of curves, places and the genus

A smooth proper geometrically connected curve over a field `K` of characteristic zero is
determined by its function field `F`: a finitely generated extension of transcendence degree
one in which `K` is algebraically closed. Its closed points are the places of `F/K`, and its
`K`-rational points are the places of degree one. We work with this description throughout.

Places are normalized discrete valuations `F → ℤ` trivial on `K` (the convention `ord 0 = 0`
is harmless). The genus is defined by Riemann's deficiency formula
`g = max_D (deg D + 1 - ℓ(D))` (Stichtenoth, *Algebraic Function Fields and Codes*,
Def. 1.4.15 and Prop. 1.4.14), with degrees weighted by residue degrees.
-/

noncomputable section

namespace SectionConjecture

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- `F/K` is the function field of a smooth proper geometrically connected curve over `K`
(in characteristic zero): finitely generated of transcendence degree one, with `K`
algebraically closed in `F`. -/
structure IsCurveFunctionField : Prop where
  fg : (⊤ : IntermediateField K F).FG
  trdeg_eq_one : Algebra.trdeg K F = 1
  algClosed : ∀ x : F, IsAlgebraic K x → x ∈ (algebraMap K F).range

/-- A place of `F/K`, given by its normalized discrete valuation. -/
@[ext]
structure Place where
  /-- The normalized valuation, with the convention `ord 0 = 0`. -/
  ord : F → ℤ
  ord_zero : ord 0 = 0
  ord_mul {x y : F} : x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  min_ord_le {x y : F} : x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_algebraMap (a : K) : ord (algebraMap K F a) = 0
  exists_ord_one : ∃ z, ord z = 1

namespace Place

variable {K F}

/-- The valuation ring `O_P`, as a `K`-subspace of `F`. -/
def intSubmodule (P : Place K F) : Submodule K F where
  carrier := {x | x = 0 ∨ 0 ≤ P.ord x}
  zero_mem' := .inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases h : x + y = 0
    · exact .inl h
    refine .inr ?_
    rcases hx with rfl | hx
    · simpa using hy.resolve_left (by simpa using h)
    rcases hy with rfl | hy
    · simpa using hx
    exact (le_min hx hy).trans (P.min_ord_le h)
  smul_mem' := by
    intro a x hx
    rw [Algebra.smul_def]
    by_cases h : algebraMap K F a * x = 0
    · exact .inl h
    obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
    refine .inr ?_
    rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
    exact hx.resolve_left hx'

/-- The maximal ideal `m_P`, as a `K`-subspace of `F`. -/
def maxSubmodule (P : Place K F) : Submodule K F where
  carrier := {x | x = 0 ∨ 0 < P.ord x}
  zero_mem' := .inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases h : x + y = 0
    · exact .inl h
    refine .inr ?_
    rcases hx with rfl | hx
    · simpa using hy.resolve_left (by simpa using h)
    rcases hy with rfl | hy
    · simpa using hx
    exact (lt_min hx hy).trans_le (P.min_ord_le h)
  smul_mem' := by
    intro a x hx
    rw [Algebra.smul_def]
    by_cases h : algebraMap K F a * x = 0
    · exact .inl h
    obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
    refine .inr ?_
    rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
    exact hx.resolve_left hx'

/-- The degree of a place: the `K`-dimension of its residue field `O_P / m_P`. -/
def degree (P : Place K F) : ℕ :=
  Module.finrank K (P.intSubmodule ⧸ P.maxSubmodule.comap P.intSubmodule.subtype)

/-- A place is rational (a `K`-rational point of the curve) if it has degree one. -/
def IsRational (P : Place K F) : Prop := P.degree = 1

end Place

/-- Divisors on the curve. -/
abbrev Divisor := Place K F →₀ ℤ

namespace Divisor

variable {K F}

/-- The degree of a divisor, weighted by the degrees of the places. -/
def deg (D : Divisor K F) : ℤ := D.sum fun P n => n * P.degree

/-- The Riemann–Roch space `L(D) = {x | x = 0 ∨ ord_P x ≥ -D(P) for all P}`. -/
def space (D : Divisor K F) : Submodule K F where
  carrier := {x | x = 0 ∨ ∀ P, -D P ≤ P.ord x}
  zero_mem' := .inl rfl
  add_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · rw [add_zero]; exact .inr hx
    by_cases h : x + y = 0
    · exact .inl h
    exact .inr fun P => (le_min (hx _) (hy _)).trans (P.min_ord_le h)
  smul_mem' := by
    intro a x hx
    rw [Algebra.smul_def]
    by_cases h : algebraMap K F a * x = 0
    · exact .inl h
    obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
    refine Or.inr fun P => ?_
    rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
    exact (Or.resolve_left hx hx') P

/-- `ℓ(D) = dim_K L(D)`. -/
def ell (D : Divisor K F) : ℕ := Module.finrank K D.space

end Divisor

/-- The genus of `F/K`, by Riemann's formula `g = max_D (deg D + 1 - ℓ(D))`. -/
def genus : ℕ := ⨆ D : Divisor K F, (D.deg + 1 - (D.ell : ℤ)).toNat

end SectionConjecture
