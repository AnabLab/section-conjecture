import Mathlib.Algebra.Module.Submodule.Union
import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Height.Combine
import SectionConjecture.LogBound.Height.PoleDegree
import SectionConjecture.Ported.WeilCurves.FunctionField.Divisor
import SectionConjecture.Standard.NeronTate
import SectionConjecture.AbelianVarieties.ChartMap
import SectionConjecture.AbelianVarieties.AtlasLine
import SectionConjecture.AbelianVarieties.GeneratedCharts
import SectionConjecture.AbelianVarieties.SquareIdentity
import SectionConjecture.LogBound.Height.Specialize
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Two height estimates on the arithmetic graph

Each estimate is uniform along the chosen sequence, for a fixed
projection and a fixed finite list of endomorphisms. The numerical
combination uses a sum of lengths, so no common polarization or
common choice of resolution is required in the two statements.
-/

open Filter SAV

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Kummer Kummer.Two FixedField
open SectionConjecture.LogBound.Projection (Form integral)

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

namespace CurveDegree

section Integral

variable {M : Type} [AddCommGroup M] {q : M → ℕ}

/-- Parallelogram identity for integral degrees, before taking square roots. -/
def Parallelogram (q : M → ℕ) : Prop :=
  ∀ x y, q (x + y) + q (x - y) = 2 * (q x + q y)

variable (h : Parallelogram q)

include h

private theorem at_zero : q 0 = 0 := by
  have e := h 0 0
  simp only [add_zero, sub_zero] at e
  omega

private theorem line_nat (x y : M) (m : ℕ) :
    (q (m • x + y) : ℤ) = (m : ℤ) ^ 2 * q x +
      m * ((q (x + y) : ℤ) - q x - q y) + q y := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more m ih ih' =>
    have e := h ((m + 1) • x + y) x
    rw [show (m + 1) • x + y + x = (m + 2) • x + y by
      rw [show m + 2 = m + 1 + 1 from rfl, succ_nsmul x (n := m + 1)]; abel,
      show (m + 1) • x + y - x = m • x + y by rw [succ_nsmul]; abel] at e
    have e' : (q ((m + 2) • x + y) : ℤ) + q (m • x + y) =
        2 * ((q ((m + 1) • x + y) : ℤ) + q x) := by exact_mod_cast e
    rw [ih, ih'] at e'
    push_cast at e' ⊢
    linarith

private theorem line (x y : M) (m : ℤ) :
    (q (m • x + y) : ℤ) = m ^ 2 * q x +
      m * ((q (x + y) : ℤ) - q x - q y) + q y := by
  cases m with
  | ofNat n => simpa using line_nat h x y n
  | negSucc n =>
    have hn : q (-x) = q x := by
      have e := h 0 x
      rw [zero_add, zero_sub, at_zero h] at e
      omega
    have e : (q (y + x) : ℤ) + q (y - x) = 2 * ((q y : ℤ) + q x) := by
      exact_mod_cast h y x
    have E := line_nat h (-x) y (n + 1)
    rw [hn, add_comm (-x), ← sub_eq_add_neg, show (q (y - x) : ℤ) =
      2 * ((q y : ℤ) + q x) - q (y + x) by omega, add_comm y x] at E
    rw [negSucc_zsmul, ← smul_neg, E, Int.negSucc_eq]
    push_cast
    ring

private theorem scale (x : M) (m : ℤ) : (q (m • x) : ℤ) = m ^ 2 * q x := by
  simpa [at_zero h] using line h x 0 m

private theorem plane (x y : M) (m n : ℤ) :
    0 ≤ m ^ 2 * q x + m * n * ((q (x + y) : ℤ) - q x - q y) + n ^ 2 * q y := by
  have e : (0 : ℤ) ≤ q (m • x + n • y) := by positivity
  rw [line h, add_comm x, line h y x, add_comm y x, scale h] at e
  linarith

-- Integrality lets us test the discriminant at two lattice vectors.
private theorem cauchy (x y : M) :
    ((q (x + y) : ℤ) - q x - q y) ^ 2 ≤ 4 * (q x : ℤ) * q y := by
  let a : ℤ := q x
  let b : ℤ := q y
  let c : ℤ := (q (x + y) : ℤ) - q x - q y
  by_cases hz : q x + q y = 0
  · have e := h x y
    rw [show q (x + y) = 0 by omega, show q x = 0 by omega, show q y = 0 by omega]
    simp
  have hp : 0 < a + b := by
    dsimp [a, b]
    exact_mod_cast Nat.pos_of_ne_zero hz
  apply le_of_mul_le_mul_left _ hp
  have e := add_nonneg (plane h x y c (-2 * a)) (plane h x y (-2 * b) c)
  dsimp [a, b, c] at e ⊢
  linarith

private theorem triangle (x y : M) :
    Real.sqrt (q (x + y)) ≤ Real.sqrt (q x) + Real.sqrt (q y) := by
  have hxy : ((q (x + y) : ℝ) - q x - q y) ^ 2 ≤ 4 * (q x : ℝ) * q y := by
    exact_mod_cast cauchy h x y
  have he : (q (x + y) : ℝ) - q x - q y ≤ 2 * Real.sqrt (q x) * Real.sqrt (q y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num
    exact hxy
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith

private theorem sqrt_scale (x : M) (m : ℤ) :
    Real.sqrt (q (m • x)) = |(m : ℝ)| * Real.sqrt (q x) := by
  have e : (q (m • x) : ℝ) = (m : ℝ) ^ 2 * q x := by exact_mod_cast scale h x m
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Integral

variable {Γ M : Type} [Group Γ] [AddCommGroup M]

/-- Only the fixed subgroup is used to compute curve degrees. -/
def fixed (ρ : Γ →* AddMonoid.End M) : AddSubgroup M where
  carrier := {x | ∀ σ, ρ σ x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy σ
    rw [map_add, hx σ, hy σ]
  neg_mem' := by
    intro x hx σ
    rw [map_neg, hx σ]

variable {ρ : Γ →* AddMonoid.End M}

/-- Extend the square root by zero away from the fixed subgroup. -/
private def root (q : fixed ρ → ℕ) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ fixed ρ then Real.sqrt (q ⟨x, hx⟩) else 0

private theorem root_eq (q : fixed ρ → ℕ) (x : M) (hx : x ∈ fixed ρ) :
    root q x = Real.sqrt (q ⟨x, hx⟩) := by
  classical
  exact dite_eq_left hx

private def separates (q : fixed ρ → ℕ) (hq : Parallelogram q)
    {P : M → Prop} (hz : ∀ x, q x = 0 → P x.val) :
    Separates ρ (fun _ => True) P where
  val := root q
  zero := by
    rw [root_eq q _ (fixed ρ).zero_mem]
    change Real.sqrt (q 0) = 0
    simp [at_zero hq]
  nonneg x hx := by rw [root_eq q x hx]; exact Real.sqrt_nonneg _
  add x y hx hy := by
    rw [root_eq q _ ((fixed ρ).add_mem hx hy), root_eq q x hx, root_eq q y hy]
    exact triangle hq ⟨x, hx⟩ ⟨y, hy⟩
  scale x hx m := by
    rw [root_eq q _ ((fixed ρ).zsmul_mem hx m), root_eq q x hx]
    exact sqrt_scale hq ⟨x, hx⟩ m
  short x hx _ h := by
    rw [root_eq q x hx] at h
    apply hz ⟨x, hx⟩
    by_contra hn
    have hp : (1 : ℝ) ≤ q ⟨x, hx⟩ := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact h.not_ge (by simpa using Real.sqrt_le_sqrt hp)

end CurveDegree

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]

open CurveDegree

/-- Degree of a scalar function on the curve obtained by leaving only
parameter i free. A constant on this curve gives an infinite extension,
whose natural finrank is zero. -/
def sliceDegree (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (z : ℂ_[p]) : ℕ :=
  let K := IntermediateField.adjoin π.F (d.model.centres.base '' {i}ᶜ)
  let E := IntermediateField.adjoin K {z}
  Module.finrank E (IntermediateField.adjoin E (d.arithmetic (π.model c) j : Set ℂ_[p]))

/-- Coordinates of an affine patch and the linear system used for testing poles. -/
structure DegreeChart (π : Projector G p) where
  C : AV.Chart π.A
  s : Finset C.R
  gen : Algebra.adjoin π.F (s : Set C.R) = ⊤

/-- Degrees tested by linear combinations of affine coordinates on one patch. -/
def tests (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m) (D : DegreeChart π)
    (g : D.C.R →ₐ[π.F] ℂ_[p]) : Set ℕ :=
  (fun r => d.sliceDegree π j i (g r)) '' (Submodule.span π.F (D.s : Set D.C.R) : Set D.C.R)

/-- The actual subgroup on which the degree is evaluated. -/
abbrev graphFixed (π : Projector G p) (j : ℕ) :=
  fixed (action π.A (d.arithmetic (π.model c) j))

section Orders

open Function

variable {F Ω R : Type} [Field F] [Field Ω] [Algebra F Ω] [CommRing R] [Algebra F R]

/-- An integer order on the subfield `L`, possibly weighted, trivial on `F`.
We set the order at zero to zero so its pole part is zero. Values outside
`L` play no role. -/
structure SliceOrder (L : IntermediateField F Ω) where
  ord : Ω → ℤ
  constant : ∀ a : F, ord (algebraMap F Ω a) = 0
  mul : ∀ {x y : Ω}, x ∈ L → y ∈ L → x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  add : ∀ {x y : Ω}, x ∈ L → y ∈ L → x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)

variable {L : IntermediateField F Ω}

namespace SliceOrder

variable (v : SliceOrder L)

/-- The nonnegative pole order, including at zero. -/
def pole (z : Ω) : ℕ := (-v.ord z).toNat

private theorem pole_zero : v.pole 0 = 0 := by
  have h := v.constant 0
  rw [map_zero] at h
  simp [pole, h]

private theorem pole_add {x y : Ω} (hx : x ∈ L) (hy : y ∈ L) :
    v.pole (x + y) ≤ max (v.pole x) (v.pole y) := by
  by_cases h : x + y = 0
  · rw [h, v.pole_zero]
    exact Nat.zero_le _
  have := v.add hx hy h
  unfold pole
  omega

private theorem pole_smul (a : F) {x : Ω} (hx : x ∈ L) : v.pole (a • x) ≤ v.pole x := by
  by_cases ha : a = 0
  · rw [ha, zero_smul, v.pole_zero]
    exact Nat.zero_le _
  by_cases h : x = 0
  · rw [h, smul_zero]
  rw [Algebra.smul_def, pole, v.mul (L.algebraMap_mem a) hx ((map_ne_zero _).mpr ha) h,
    v.constant, zero_add]
  exact le_rfl

variable (g : R →ₐ[F] Ω) (hg : ∀ r, g r ∈ L)

/-- The elements satisfying one pole bound form a subspace. -/
private def bounded (b : ℕ) : Submodule F R where
  carrier := {r | v.pole (g r) ≤ b}
  zero_mem' := by simp [v.pole_zero]
  add_mem' := by
    intro r s hr hs
    change v.pole (g (r + s)) ≤ b
    rw [map_add]
    exact (v.pole_add (hg r) (hg s)).trans (max_le hr hs)
  smul_mem' := by
    intro a r hr
    change v.pole (g (a • r)) ≤ b
    rw [map_smul]
    exact (v.pole_smul a (hg r)).trans hr

/-- Largest pole part among the generators of a patch. -/
def maxPole (s : Finset R) : ℕ := s.sup fun r => v.pole (g r)

include hg in
private theorem pole_le_maxPole (s : Finset R) {r : R}
    (hr : r ∈ Submodule.span F (s : Set R)) : v.pole (g r) ≤ v.maxPole g s := by
  have h : Submodule.span F (s : Set R) ≤ v.bounded g hg (v.maxPole g s) :=
    Submodule.span_le.mpr fun _ hx => Finset.le_sup (f := fun t => v.pole (g t)) hx
  exact h hr

private theorem ord_one : v.ord 1 = 0 := by simpa using v.constant 1

/-- Zero is included even for a positive lower bound, since `ord 0 = 0`. -/
private def orderGE (b : ℤ) : Submodule F Ω where
  carrier := {x | x ∈ L ∧ (x ≠ 0 → b ≤ v.ord x)}
  zero_mem' := ⟨L.zero_mem, fun h => (h rfl).elim⟩
  add_mem' := by
    rintro x y ⟨hx, bx⟩ ⟨hy, by'⟩
    refine ⟨L.add_mem hx hy, fun h => ?_⟩
    by_cases hx' : x = 0
    · rw [hx', zero_add] at h ⊢
      exact by' h
    by_cases hy' : y = 0
    · rw [hy', add_zero] at h ⊢
      exact bx h
    exact (le_min (bx hx') (by' hy')).trans (v.add hx hy h)
  smul_mem' := by
    rintro a x ⟨hx, bx⟩
    rw [Algebra.smul_def]
    refine ⟨L.mul_mem (L.algebraMap_mem a) hx, fun h => ?_⟩
    rw [v.mul (L.algebraMap_mem a) hx (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      v.constant, zero_add]
    exact bx (right_ne_zero_of_mul h)

/-- The space lies in `L` and its nonzero elements have least order `b`. -/
private structure HasMinimum (S : Submodule F Ω) (b : ℤ) : Prop where
  lower : S ≤ v.orderGE b
  attained : ∃ x ∈ S, x ≠ 0 ∧ v.ord x = b

private theorem hasMinimum_singleton {z : Ω} (hz : z ∈ L) (hn : z ≠ 0) :
    v.HasMinimum (Submodule.span F {z}) (v.ord z) :=
  ⟨(Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hz, fun _ => le_rfl⟩,
    z, Submodule.mem_span_singleton_self _, hn, rfl⟩

namespace HasMinimum

variable {v : SliceOrder L} {S T : Submodule F Ω} {a b : ℤ}

private theorem unique (ha : v.HasMinimum S a) (hb : v.HasMinimum S b) : a = b := by
  obtain ⟨x, hx, hx', rfl⟩ := ha.attained
  obtain ⟨y, hy, hy', rfl⟩ := hb.attained
  exact le_antisymm ((ha.lower hy).2 hy') ((hb.lower hx).2 hx')

private theorem mul (ha : v.HasMinimum S a) (hb : v.HasMinimum T b) :
    v.HasMinimum (S * T) (a + b) := by
  constructor
  · refine Submodule.mul_le.mpr fun x hx y hy => ?_
    obtain ⟨hxL, bx⟩ := ha.lower hx
    obtain ⟨hyL, by'⟩ := hb.lower hy
    refine ⟨L.mul_mem hxL hyL, fun h => ?_⟩
    rw [v.mul hxL hyL (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
    exact add_le_add (bx (left_ne_zero_of_mul h)) (by' (right_ne_zero_of_mul h))
  · obtain ⟨x, hx, hx', rfl⟩ := ha.attained
    obtain ⟨y, hy, hy', rfl⟩ := hb.attained
    exact ⟨x * y, Submodule.mul_mem_mul hx hy, mul_ne_zero hx' hy',
      v.mul (ha.lower hx).1 (hb.lower hy).1 hx' hy'⟩

private theorem pow (ha : v.HasMinimum S a) (n : ℕ) :
    v.HasMinimum (S ^ n) (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Nat.cast_zero, zero_mul, ← v.ord_one]
    exact v.hasMinimum_singleton L.one_mem one_ne_zero
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ha

end HasMinimum

include hg in
private theorem hasMinimum_maxPole (s : Finset R) :
    v.HasMinimum (Submodule.span F (insert 1 (g '' (s : Set R)))) (-(v.maxPole g s : ℤ)) := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨L.one_mem, fun _ => by rw [v.ord_one]; omega⟩
    · refine ⟨hg r, fun _ => ?_⟩
      have h := v.pole_le_maxPole g hg s (Submodule.subset_span hr)
      unfold pole at h
      omega
  · by_cases h : v.maxPole g s = 0
    · exact ⟨1, Submodule.subset_span (Set.mem_insert _ _), one_ne_zero, by simp [h, v.ord_one]⟩
    have hs : s.Nonempty := by
      by_contra! he
      simp [maxPole, he] at h
    obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup s hs fun t => v.pole (g t)
    change v.maxPole g s = v.pole (g r) at he
    refine ⟨g r, Submodule.subset_span (.inr ⟨r, hr, rfl⟩), ?_, ?_⟩
    · intro hz
      exact h (he.trans (hz ▸ v.pole_zero))
    · unfold pole at he
      omega

end SliceOrder

/-- The comparison scalar already belongs to the input field, independently of any order. -/
private theorem scalar_mem_of_span_eq {S T : Submodule F Ω} {z : Ω} {n : ℕ}
    (hS : S ≤ L.toSubalgebra.toSubmodule) (hs : (1 : Ω) ∈ S) (ht : (1 : Ω) ∈ T)
    (he : Submodule.span F {z} * T * S ^ n = S ^ (n + 2)) : z ∈ L := by
  have hn : (1 : Ω) ∈ S ^ n := by simpa only [one_pow] using S.pow_mem_pow hs n
  have hz : z ∈ S ^ (n + 2) := by
    rw [← he]
    simpa only [mul_one] using Submodule.mul_mem_mul
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self z) ht) hn
  exact Submodule.pow_induction_on_left S (C := fun t => t ∈ L) L.algebraMap_mem
    (fun _ _ => L.add_mem) (fun _ hx _ => L.mul_mem (hS hx)) hz

/-- Orders with finite support on each scalar and the product formula. -/
structure SlicePlaces (L : IntermediateField F Ω) where
  ι : Type
  place : ι → SliceOrder L
  finite : ∀ z ∈ L, HasFiniteSupport fun a => (place a).ord z
  product : ∀ z ∈ L, z ≠ 0 → ∑ᶠ a, (place a).ord z = 0

namespace SlicePlaces

variable (P : SlicePlaces L) (g : R →ₐ[F] Ω) (hg : ∀ r, g r ∈ L) (s : Finset R)

private theorem finite_pole {z : Ω} (hz : z ∈ L) :
    HasFiniteSupport fun a => (P.place a).pole z :=
  (P.finite z hz).fun_comp (g := fun n : ℤ => (-n).toNat) (by simp)

include hg

private theorem finite_maxPole :
    HasFiniteSupport fun a => (P.place a).maxPole g s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SliceOrder.maxPole, HasFiniteSupport]
  | @insert r s hr ih =>
    simp only [SliceOrder.maxPole, Finset.sup_insert]
    exact (P.finite_pole (hg r)).sup ih

/-- Avoid the proper subspaces where cancellation lowers a positive
maximum. The same linear combination then works at every place. -/
private theorem exists_full_poles [Infinite F] :
    ∃ r ∈ Submodule.span F (s : Set R), ∀ a, (P.place a).pole (g r) =
      (P.place a).maxPole g s := by
  let W := Submodule.span F (s : Set R)
  let b := fun a => (P.place a).maxPole g s
  have hb : (support b).Finite := P.finite_maxPole g hg s
  let := hb.fintype
  let bad (a : support b) : Submodule F W :=
    ((P.place a.val).bounded g hg (b a.val - 1)).comap W.subtype
  have proper (a : support b) : bad a ≠ ⊤ := by
    intro h
    have hle : b a.val ≤ b a.val - 1 := by
      apply Finset.sup_le
      intro r hr
      have : (⟨r, Submodule.subset_span hr⟩ : W) ∈ bad a := by rw [h]; trivial
      exact this
    exact (Nat.sub_one_lt (show b a.val ≠ 0 from a.property)).not_ge hle
  obtain ⟨r, hr⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
  refine ⟨r.val, r.property, fun a => le_antisymm
    ((P.place a).pole_le_maxPole g hg s r.property) ?_⟩
  change b a ≤ (P.place a).pole (g r.val)
  by_contra! h
  exact hr ⟨a, ((Nat.zero_le _).trans_lt h).ne'⟩ (Nat.le_sub_one_of_lt h)

/-- On a single patch the sum of the maxima is attained by a test and
bounds every test. -/
private theorem greatest [Infinite F] (δ : Ω → ℕ)
    (hδ : ∀ z ∈ L, δ z = ∑ᶠ a, (P.place a).pole z) :
    IsGreatest ((fun r => δ (g r)) '' (Submodule.span F (s : Set R) : Set R))
      (∑ᶠ a, (P.place a).maxPole g s) := by
  obtain ⟨r, hr, he⟩ := P.exists_full_poles g hg s
  refine ⟨⟨r, hr, (hδ _ (hg r)).trans (finsum_congr he)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change δ (g t) ≤ _
  rw [hδ _ (hg t)]
  exact finsum_le_finsum (P.finite_pole (hg t)) (P.finite_maxPole g hg s)
    fun a => (P.place a).pole_le_maxPole g hg s ht

end SlicePlaces

private theorem sum_square {ι : Type} {x y u v : ι → ℕ} {e : ι → ℤ}
    (hx : HasFiniteSupport x) (hy : HasFiniteSupport y)
    (hu : HasFiniteSupport u) (hv : HasFiniteSupport v)
    (he : HasFiniteSupport e) (hz : ∑ᶠ a, e a = 0)
    (h : ∀ a, (u a : ℤ) + v a = 2 * ((x a : ℤ) + y a) + e a) :
    (∑ᶠ a, u a) + (∑ᶠ a, v a) = 2 * ((∑ᶠ a, x a) + (∑ᶠ a, y a)) := by
  have cast_sum {f : ι → ℕ} (hf : HasFiniteSupport f) :
      ((∑ᶠ a, f a : ℕ) : ℤ) = ∑ᶠ a, (f a : ℤ) :=
    (Nat.castAddMonoidHom ℤ).map_finsum hf
  have hd : HasFiniteSupport fun a => (2 : ℤ) * ↑(x a + y a) :=
    (hx.fun_add hy).fun_comp (g := fun n : ℕ => (2 : ℤ) * n) (by simp)
  have H : (∑ᶠ a, ((u a + v a : ℕ) : ℤ)) = ∑ᶠ a, ((2 : ℤ) * ↑(x a + y a) + e a) := by
    apply finsum_congr
    intro a
    simpa only [Nat.cast_add] using h a
  rw [finsum_add_distrib hd he, hz, add_zero, ← mul_finsum,
    ← cast_sum (hu.fun_add hv), ← cast_sum (hx.fun_add hy),
    finsum_add_distrib hu hv, finsum_add_distrib hx hy] at H
  exact_mod_cast H

end Orders

omit [IsAlgClosed k] in
/-- The chart values of a fixed point lie in the actual arithmetic field. -/
private theorem fixed_chart_mem (π : Projector G p) (j : ℕ) (D : DegreeChart π)
    (g : D.C.R →ₐ[π.F] ℂ_[p]) (hg : D.C.point g ∈ d.graphFixed π j) (r : D.C.R) :
    g r ∈ d.arithmetic (π.model c) j := by
  let L := d.arithmetic (π.model c) j
  apply (OAI.NumberTheory.Transcendence.Fields.fixed_iff_mem L (g r)).mp
  intro σ
  let τ := σ.restrictScalars π.F
  have ht : τ ∈ L.fixingSubgroup :=
    (L.mem_fixingSubgroup_iff τ).mpr fun z hz => σ.commutes ⟨z, hz⟩
  have he : π.A.map τ.toAlgHom (D.C.point g) = D.C.point g := hg ⟨τ, ht⟩
  rw [D.C.map_point] at he
  exact DFunLike.congr_fun (D.C.point_injective he) r

/-- A chart from a given family together with a presentation of the point. -/
structure ChartAt {π : Projector G p} (V : Set (DegreeChart π)) (x : π.A.Point ℂ_[p]) where
  D : DegreeChart π
  mem : D ∈ V
  g : D.C.R →ₐ[π.F] ℂ_[p]
  point : D.C.point g = x

/-- Local pole bound for this presentation. -/
def ChartAt.poles {π : Projector G p} {V : Set (DegreeChart π)} {x : π.A.Point ℂ_[p]}
    (X : ChartAt V x) {L : IntermediateField π.F ℂ_[p]} (v : SliceOrder L) : ℕ :=
  v.maxPole X.g X.D.s

/-- The linear span of the evaluated chart generators and the constant one. -/
def ChartAt.coordSpan {π : Projector G p} {V : Set (DegreeChart π)} {x : π.A.Point ℂ_[p]}
    (X : ChartAt V x) : Submodule π.F ℂ_[p] :=
  Submodule.span π.F (insert 1 (X.g '' (X.D.s : Set X.D.C.R)))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
private theorem ChartAt.one_mem_coordSpan {π : Projector G p} {V : Set (DegreeChart π)}
    {x : π.A.Point ℂ_[p]} (X : ChartAt V x) : (1 : ℂ_[p]) ∈ X.coordSpan :=
  Submodule.subset_span (Set.mem_insert _ _)

section Ratios

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
  {M N T : Submodule F Ω} {a : Ω}

/-- The algebra of values of affine coordinates on the patch with denominator `a`. -/
def ratios (T : Submodule F Ω) (a : Ω) : Subalgebra F Ω :=
  Algebra.adjoin F ((fun t => t / a) '' (T : Set Ω))

-- Raise both summands to the sum of their degrees before adding.
private theorem clear_add (ha : a ∈ T) {x y : Ω}
    (hx : ∃ m : ℕ, x * a ^ m ∈ N * T ^ m) (hy : ∃ n : ℕ, y * a ^ n ∈ N * T ^ n) :
    ∃ n : ℕ, (x + y) * a ^ n ∈ N * T ^ n := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  refine ⟨m + n, ?_⟩
  rw [add_mul]
  apply Submodule.add_mem
  · rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Submodule.mul_mem_mul hm (T.pow_mem_pow ha n)
  · rw [Nat.add_comm, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Submodule.mul_mem_mul hn (T.pow_mem_pow ha m)

private theorem clear_ratio (ha : a ∈ T) (ha₀ : a ≠ 0) {r : Ω} (hr : r ∈ ratios T a) :
    ∃ n : ℕ, r * a ^ n ∈ T ^ n := by
  unfold ratios at hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨1, by rwa [pow_one, pow_one, div_mul_cancel₀ _ ha₀]⟩
  | algebraMap c =>
    exact ⟨0, by rw [pow_zero, pow_zero, mul_one]; exact Submodule.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    have h := clear_add (N := 1) (x := x) (y := y) ha
    simp only [one_mul] at h
    exact h hx hy
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [pow_add, pow_add, mul_mul_mul_comm]
    exact Submodule.mul_mem_mul hm hn

private theorem clear_mul_ratios (ha : a ∈ T) (ha₀ : a ≠ 0) {w : Ω}
    (hw : w ∈ N * (ratios T a).toSubmodule) :
    ∃ n : ℕ, w * a ^ n ∈ N * T ^ n := by
  refine Submodule.mul_induction_on (C := fun x => ∃ n : ℕ, x * a ^ n ∈ N * T ^ n) hw ?_ ?_
  · intro x hx r hr
    obtain ⟨n, hn⟩ := clear_ratio ha ha₀ hr
    exact ⟨n, by rw [mul_assoc]; exact Submodule.mul_mem_mul hx hn⟩
  · exact fun _ _ hx hy => clear_add ha hx hy

-- Split off the last factor. Each branch uses up one of the required factors
-- from its own space, or contributes one more factor from T.
private theorem sup_pow_le {A B : Submodule F Ω} (hA : A ≤ T) (hB : B ≤ T) (m n : ℕ) :
    (A ⊔ B) ^ (m + n) ≤ A ^ m * T ^ n ⊔ B ^ n * T ^ m := by
  have h := pow_le_pow_left' (sup_le hA hB)
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_add, pow_zero, one_mul]
    exact (h n).trans le_sup_left
  | succ m ihm =>
    induction n with
    | zero =>
      rw [Nat.add_zero, pow_zero, pow_zero, one_mul]
      exact (h _).trans le_sup_right
    | succ n ihn =>
      rw [Nat.add_succ, pow_succ, Submodule.mul_sup]
      refine sup_le ?_ ?_
      · rw [Nat.succ_add]
        refine (mul_le_mul_left (ihm (n + 1)) A).trans ?_
        rw [Submodule.sup_mul, mul_right_comm (A ^ m), ← pow_succ, pow_succ T m,
          ← mul_assoc (B ^ (n + 1))]
        exact sup_le_sup le_rfl (mul_le_mul_right hA _)
      · refine (mul_le_mul_left ihn B).trans ?_
        rw [Submodule.sup_mul, mul_right_comm (B ^ n), ← pow_succ, pow_succ T n,
          ← mul_assoc (A ^ (m + 1))]
        exact sup_le_sup (mul_le_mul_right hB _) le_rfl

private theorem mul_pow_le_add {m : ℕ} (h : M * T ^ m ≤ N * T ^ m) (n : ℕ) :
    M * T ^ (m + n) ≤ N * T ^ (m + n) := by
  rw [pow_add, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_left h _

-- First make the exponent uniform over the denominators of a fixed element.
private theorem clear_generators (hT : T.FG) {w : Ω}
    (hw : ∀ a ∈ T, ∃ n : ℕ, w * a ^ n ∈ N * T ^ n) :
    ∃ n : ℕ, Submodule.span F {w} * T ^ n ≤ N * T ^ n := by
  refine Submodule.fg_induction (motive := fun A _ =>
    A ≤ T → ∃ n : ℕ, Submodule.span F {w} * A ^ n ≤ N * T ^ n) ?_ ?_ T hT le_rfl
  · intro a ha
    obtain ⟨n, hn⟩ := hw a (ha (Submodule.mem_span_singleton_self a))
    refine ⟨n, ?_⟩
    rwa [Submodule.span_pow, Set.singleton_pow, Submodule.span_mul_span,
      Set.singleton_mul_singleton, Submodule.span_singleton_le_iff_mem]
  · intro A B _ _ ihA ihB h
    obtain ⟨hA, hB⟩ := sup_le_iff.mp h
    obtain ⟨m, hm⟩ := ihA hA
    obtain ⟨n, hn⟩ := ihB hB
    refine ⟨m + n, (mul_le_mul_right (sup_pow_le hA hB m n) _).trans ?_⟩
    rw [Submodule.mul_sup]
    apply sup_le
    · rw [pow_add, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_left hm _
    · rw [Nat.add_comm, pow_add, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_left hn _

/-- An inclusion over each affine ratio algebra holds in a common degree
after multiplying both spaces by the same power of the coordinate span. -/
theorem exists_mul_pow_le_of_ratios (hM : M.FG) (hT : T.FG)
    (h : ∀ a ∈ T, a ≠ 0 → M * (ratios T a).toSubmodule ≤ N * (ratios T a).toSubmodule) :
    ∃ n : ℕ, M * T ^ n ≤ N * T ^ n := by
  refine Submodule.fg_induction (motive := fun P _ =>
    P ≤ M → ∃ n : ℕ, P * T ^ n ≤ N * T ^ n) ?_ ?_ M hM le_rfl
  · intro w hw
    refine clear_generators hT fun a ha => ?_
    by_cases ha₀ : a = 0
    · exact ⟨1, by simp [ha₀]⟩
    apply clear_mul_ratios ha ha₀
    apply h a ha ha₀
    have h₁ : (1 : Ω) ∈ (ratios T a).toSubmodule := (ratios T a).one_mem
    simpa only [mul_one] using
      Submodule.mul_mem_mul (hw (Submodule.mem_span_singleton_self w)) h₁
  · intro A B _ _ ihA ihB hAB
    obtain ⟨hm, hn⟩ := sup_le_iff.mp hAB
    obtain ⟨m, hm⟩ := ihA hm
    obtain ⟨n, hn⟩ := ihB hn
    refine ⟨m + n, ?_⟩
    rw [Submodule.sup_mul]
    exact sup_le (mul_pow_le_add hm n) (Nat.add_comm n m ▸ mul_pow_le_add hn m)

/-- Clear the two inclusions of an affine equality at a common degree. -/
theorem exists_mul_pow_eq_of_ratios (hM : M.FG) (hN : N.FG) (hT : T.FG)
    (h : ∀ a ∈ T, a ≠ 0 → M * (ratios T a).toSubmodule = N * (ratios T a).toSubmodule) :
    ∃ n : ℕ, M * T ^ n = N * T ^ n := by
  obtain ⟨m, hm⟩ := exists_mul_pow_le_of_ratios hM hT fun a ha ha₀ => (h a ha ha₀).le
  obtain ⟨n, hn⟩ := exists_mul_pow_le_of_ratios hN hT fun a ha ha₀ => (h a ha ha₀).ge
  exact ⟨m + n, le_antisymm (mul_pow_le_add hm n) (Nat.add_comm n m ▸ mul_pow_le_add hn m)⟩

-- The exponent is made uniform over a finite set of generators of the span.
private theorem clear_finite_generators {G : Set Ω} (hG : G.Finite) {w : Ω}
    (hw : ∀ g ∈ G, ∃ n : ℕ, w * g ^ n ∈ N * Submodule.span F G ^ n) :
    ∃ n : ℕ, Submodule.span F {w} * Submodule.span F G ^ n ≤ N * Submodule.span F G ^ n := by
  suffices h : ∀ H ⊆ G, H.Finite →
      ∃ n : ℕ, Submodule.span F {w} * Submodule.span F H ^ n ≤ N * Submodule.span F G ^ n from
    h G le_rfl hG
  intro H hH hHf
  induction H, hHf using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert g H _ _ ih =>
    have hgH := Set.insert_subset_iff.mp hH
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Submodule.span F {w} * Submodule.span F {g} ^ m ≤
        N * Submodule.span F G ^ m := by
      obtain ⟨m, hm⟩ := hw g hgH.1
      refine ⟨m, ?_⟩
      rwa [Submodule.span_pow, Set.singleton_pow, Submodule.span_mul_span,
        Set.singleton_mul_singleton, Submodule.span_singleton_le_iff_mem]
    obtain ⟨n, hn⟩ := ih hgH.2
    have hA : Submodule.span F {g} ≤ Submodule.span F G :=
      Submodule.span_mono (Set.singleton_subset_iff.mpr hgH.1)
    have hB : Submodule.span F H ≤ Submodule.span F G := Submodule.span_mono hgH.2
    refine ⟨m + n, ?_⟩
    rw [Set.insert_eq, Submodule.span_union]
    refine (mul_le_mul_right (sup_pow_le hA hB m n) _).trans ?_
    rw [Submodule.mul_sup]
    apply sup_le
    · rw [pow_add, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_left hm _
    · rw [Nat.add_comm, pow_add, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_left hn _

private theorem exists_mul_pow_le_of_ratios_generators {G : Set Ω} (hG : G.Finite)
    (hM : M.FG) (h : ∀ g ∈ G, g ≠ 0 → M * (ratios (Submodule.span F G) g).toSubmodule ≤
      N * (ratios (Submodule.span F G) g).toSubmodule) :
    ∃ n : ℕ, M * Submodule.span F G ^ n ≤ N * Submodule.span F G ^ n := by
  refine Submodule.fg_induction (motive := fun P _ =>
    P ≤ M → ∃ n : ℕ, P * Submodule.span F G ^ n ≤ N * Submodule.span F G ^ n) ?_ ?_ M hM le_rfl
  · intro w hw
    refine clear_finite_generators hG fun g hg => ?_
    by_cases hg₀ : g = 0
    · exact ⟨1, by simp [hg₀]⟩
    apply clear_mul_ratios (Submodule.subset_span hg) hg₀
    apply h g hg hg₀
    have h₁ : (1 : Ω) ∈ (ratios (Submodule.span F G) g).toSubmodule :=
      (ratios (Submodule.span F G) g).one_mem
    simpa only [mul_one] using
      Submodule.mul_mem_mul (hw (Submodule.mem_span_singleton_self w)) h₁
  · intro A B _ _ ihA ihB hAB
    obtain ⟨hm, hn⟩ := sup_le_iff.mp hAB
    obtain ⟨m, hm⟩ := ihA hm
    obtain ⟨n, hn⟩ := ihB hn
    refine ⟨m + n, ?_⟩
    rw [Submodule.sup_mul]
    exact sup_le (mul_pow_le_add hm n) (Nat.add_comm n m ▸ mul_pow_le_add hn m)

/-- An equality over the ratio algebra of each nonzero generator of a finitely generated
span holds in a common degree after multiplying both spaces by the same power of the span. -/
theorem exists_mul_pow_eq_of_ratios_generators {G : Set Ω} (hG : G.Finite) (hM : M.FG)
    (hN : N.FG) (h : ∀ g ∈ G, g ≠ 0 → M * (ratios (Submodule.span F G) g).toSubmodule =
      N * (ratios (Submodule.span F G) g).toSubmodule) :
    ∃ n : ℕ, M * Submodule.span F G ^ n = N * Submodule.span F G ^ n := by
  obtain ⟨m, hm⟩ := exists_mul_pow_le_of_ratios_generators hG hM fun g hg hg₀ =>
    (h g hg hg₀).le
  obtain ⟨n, hn⟩ := exists_mul_pow_le_of_ratios_generators hG hN fun g hg hg₀ =>
    (h g hg hg₀).ge
  exact ⟨m + n, le_antisymm (mul_pow_le_add hm n) (Nat.add_comm n m ▸ mul_pow_le_add hn m)⟩

private theorem span_singleton_mul_span_singleton (x y : Ω) :
    Submodule.span F {x} * Submodule.span F {y} = Submodule.span F {x * y} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

private theorem span_singleton_pow (x : Ω) (n : ℕ) :
    Submodule.span F {x} ^ n = Submodule.span F {x ^ n} := by
  rw [Submodule.span_pow, Set.singleton_pow]

-- Multiplication by a nonzero scalar is cancellable on subspaces.
private theorem span_singleton_mul_cancel {x : Ω} (hx : x ≠ 0)
    (h : Submodule.span F {x} * M = Submodule.span F {x} * N) : M = N := by
  have e : Submodule.span F {x⁻¹} * Submodule.span F {x} = 1 := by
    rw [span_singleton_mul_span_singleton, inv_mul_cancel₀ hx, Submodule.one_eq_span]
  rw [← one_mul M, ← one_mul N, ← e, mul_assoc, mul_assoc, h]

private theorem span_inv_mul_le_ratios (a : Ω) :
    Submodule.span F {a⁻¹} * T ≤ (ratios T a).toSubmodule := by
  refine Submodule.mul_le.mpr fun u hu t ht => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [smul_mul_assoc, inv_mul_eq_div]
  exact Submodule.smul_mem _ c (Algebra.subset_adjoin ⟨t, ht, rfl⟩)

/-- Over the ratio algebra of `a ∈ T`, the `n`-th power of `T` is generated by `a ^ n`. -/
theorem pow_mul_ratios (ha : a ∈ T) (ha₀ : a ≠ 0) (n : ℕ) :
    T ^ n * (ratios T a).toSubmodule = Submodule.span F {a ^ n} * (ratios T a).toSubmodule := by
  set E := (ratios T a).toSubmodule
  set T' := Submodule.span F {a⁻¹} * T
  have hT : T = Submodule.span F {a} * T' := by
    rw [← mul_assoc, span_singleton_mul_span_singleton, mul_inv_cancel₀ ha₀,
      ← Submodule.one_eq_span, one_mul]
  have h1 : (1 : Submodule F Ω) ≤ T' := by
    rw [Submodule.one_le]
    simpa only [inv_mul_cancel₀ ha₀] using
      Submodule.mul_mem_mul (Submodule.mem_span_singleton_self a⁻¹) ha
  have hE : T' * E ≤ E := (mul_le_mul_left (span_inv_mul_le_ratios a) E).trans
    (Subalgebra.isIdempotentElem_toSubmodule (ratios T a)).eq.le
  have key : ∀ m : ℕ, T' ^ m * E = E := by
    intro m
    induction m with
    | zero => rw [pow_zero, one_mul]
    | succ m ih =>
      refine le_antisymm ?_ ?_
      · rw [pow_succ, mul_assoc]
        exact (mul_le_mul_right hE _).trans ih.le
      · calc E = 1 * E := (one_mul E).symm
          _ ≤ T' ^ (m + 1) * E := mul_le_mul_left (one_le_pow_of_one_le' h1 _) E
  rw [hT, mul_pow, span_singleton_pow, mul_assoc, key]

/-- Rescaling the span and the denominator by the same nonzero scalar leaves the ratio
algebra unchanged. -/
theorem ratios_span_singleton_mul {c : Ω} (hc : c ≠ 0) (b : Ω) :
    ratios (Submodule.span F {c} * T) (c * b) = ratios T b := by
  unfold ratios
  congr 1
  ext u
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_span_singleton_mul]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (mul_div_mul_left t b hc).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨c * t, ⟨t, ht, rfl⟩, mul_div_mul_left t b hc⟩

/-- A square identity cleared by a power of the span gives the identity over the ratio
algebra of each nonzero element of the span. -/
theorem mul_ratios_eq_of_mul_pow_eq {P Q : Submodule F Ω} {ζ : Ω} {n : ℕ}
    (h : Submodule.span F {ζ} * Q * P ^ n = P ^ (n + 2)) (ha : a ∈ P) (ha₀ : a ≠ 0) :
    Submodule.span F {ζ} * Q * (ratios P a).toSubmodule = P ^ 2 * (ratios P a).toSubmodule := by
  set E := (ratios P a).toSubmodule
  have h' := congrArg (· * E) h
  rw [mul_assoc, pow_mul_ratios ha ha₀, pow_mul_ratios ha ha₀, ← mul_assoc,
    mul_comm _ (Submodule.span F {a ^ n}), mul_assoc, pow_add,
    ← span_singleton_mul_span_singleton, mul_assoc] at h'
  rw [pow_mul_ratios ha ha₀]
  apply span_singleton_mul_cancel (pow_ne_zero n ha₀)
  simpa only [mul_assoc] using h'

-- Rescaling the spaces, the denominator and the scalar of an identity over a ratio algebra.
private theorem mul_ratios_rescale {P Q : Submodule F Ω} {ζ l u : Ω} (hl : l ≠ 0) (hu : u ≠ 0)
    (h : Submodule.span F {ζ} * Q * (ratios P a).toSubmodule =
      P ^ 2 * (ratios P a).toSubmodule) :
    Submodule.span F {ζ * u * l⁻¹ ^ 2} * (Submodule.span F {u⁻¹} * Q) *
        (ratios (Submodule.span F {l⁻¹} * P) (l⁻¹ * a)).toSubmodule =
      (Submodule.span F {l⁻¹} * P) ^ 2 *
        (ratios (Submodule.span F {l⁻¹} * P) (l⁻¹ * a)).toSubmodule := by
  have hz : ζ * u * l⁻¹ ^ 2 * u⁻¹ = l⁻¹ ^ 2 * ζ := by field_simp
  rw [ratios_span_singleton_mul (inv_ne_zero hl), mul_pow, span_singleton_pow, ← mul_assoc,
    span_singleton_mul_span_singleton, hz, ← span_singleton_mul_span_singleton,
    mul_assoc (Submodule.span F {l⁻¹ ^ 2}) (Submodule.span F {ζ}) Q,
    mul_assoc (Submodule.span F {l⁻¹ ^ 2}) (Submodule.span F {ζ} * Q), h, ← mul_assoc]

end Ratios

/-- Homogeneous coordinates of a symmetric projective embedding. Each standard
open has a degree chart generated by all coordinate ratios. Inversion acts
projectively by a fixed permutation, allowing any choice of representatives. -/
structure SymmetricAtlas (π : Projector G p) where
  n : ℕ
  D : Fin n → DegreeChart π
  v : π.A.Point ℂ_[p] → Fin n → ℂ_[p]
  nz : ∀ x, ∃ i, v x i ≠ 0
  patch : ∀ x i, (∃ g : (D i).C.R →ₐ[π.F] ℂ_[p], (D i).C.point g = x) ↔ v x i ≠ 0
  ratio : ∀ i, ∃ r : Fin n → (D i).C.R, ((D i).s : Set (D i).C.R) = Set.range r ∧
    ∀ (g : (D i).C.R →ₐ[π.F] ℂ_[p]) j,
      g (r j) = v ((D i).C.point g) j / v ((D i).C.point g) i
  perm : Equiv.Perm (Fin n)
  symm : ∀ x, ∃ a : ℂ_[p], a ≠ 0 ∧ ∀ j, v (-x) j = a * v x (perm j)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, choice of a symmetric
very ample bundle over `π.F`. Pair a projective embedding with its composite
with inversion and apply Segre. Transposing the indices implements inversion,
and the standard affine patches give the ratio generators
(`AV.exists_symmetric_atlas`). -/
theorem symmetricAtlas_nonempty (π : Projector G p) : Nonempty (SymmetricAtlas π) := by
  classical
  obtain ⟨n, C, r, v, perm, gen, nz, patch, ratio, symm⟩ :=
    AV.exists_symmetric_atlas π.A ℂ_[p]
  have hs (i : Fin n) : ((Finset.univ.image (r i) : Finset (C i).R) : Set (C i).R) =
      Set.range (r i) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact ⟨{ n := n
           D := fun i => ⟨C i, Finset.univ.image (r i), by rw [hs i]; exact gen i⟩
           v := v
           nz := nz
           patch := patch
           ratio := fun i => ⟨r i, hs i, ratio i⟩
           perm := perm
           symm := fun x => ⟨1, one_ne_zero, fun j => (symm x j).trans (one_mul _).symm⟩ }⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence in
/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`: the atlas ratios glue over
`π.F` to a symmetric very ample bundle. On the overlap of two patches the two families of
ratios differ by the ratio of the two denominators. This holds at every point over `ℂ_p`,
hence as functions, since the patches are reduced and of finite type over `π.F`. The glued
morphism to projective space is a closed immersion, since each patch is generated by its
ratios and so maps onto a closed subscheme of a standard chart. The hyperplane sections `s`
of the pulled back bundle `L` are proportional to `v` at every point
(`AV.exists_line_of_charts`). Inversion permutes the coordinates by `perm`, so `[-1]^*L ≅ L`
(`AV.inv_lineMap_isomorphic`). -/
theorem SymmetricAtlas.exists_line {π : Projector G p} (c : SymmetricAtlas π) :
    ∃ (L : π.A.sch.left.Line) (s : Fin c.n → π.A.sch.left.Raw) (hs : L.Generates s),
      IsClosedImmersion (prod.lift π.A.sch.hom hs.hom) ∧
      ((GrpObj.inv : π.A.sch ⟶ π.A.sch).left.lineMap L).Isomorphic L ∧
      ∀ x : π.A.Point ℂ_[p], ∃ κ : ℂ_[p], ∀ m, c.v x m = κ * (schemePt x).eval (s m) := by
  choose r hr hratio using c.ratio
  obtain ⟨L, s, hs, hi, hv⟩ := AV.exists_line_of_charts (fun i => (c.D i).C) r
    (fun i => hr i ▸ (c.D i).gen) c.nz c.patch hratio
  refine ⟨L, s, hs, hi, AV.inv_lineMap_isomorphic (K := ℂ_[p]) hs c.perm fun x => ?_, hv⟩
  obtain ⟨a, -, ha⟩ := c.symm x
  obtain ⟨κ, hκ⟩ := hv x
  obtain ⟨κ', hκ'⟩ := hv (-x)
  have hκ₀ : κ' ≠ 0 := by
    obtain ⟨i, hi⟩ := c.nz (-x)
    exact fun h => hi (by rw [hκ', h, zero_mul])
  refine ⟨κ'⁻¹ * (a * κ), fun j => ?_⟩
  rw [mul_assoc, mul_assoc, ← hκ, ← ha, hκ', inv_mul_cancel_left₀ hκ₀]

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
open scoped Pointwise in
-- Sections proportional to the coordinates give the coordinate span of each chart:
-- the span of their values, divided by the value of the section of the chart.
private theorem ChartAt.coordSpan_eq {π : Projector G p} (c : SymmetricAtlas π)
    {s : Fin c.n → π.A.sch.left.Raw}
    (hv : ∀ x : π.A.Point ℂ_[p], ∃ κ : ℂ_[p], ∀ m, c.v x m = κ * (schemePt x).eval (s m))
    {w : π.A.Point ℂ_[p]} (X : ChartAt (Set.range c.D) w) :
    ∃ i, (schemePt w).eval (s i) ≠ 0 ∧
      X.coordSpan = Submodule.span π.F {((schemePt w).eval (s i))⁻¹} * AV.valueSpan s w := by
  obtain ⟨D, ⟨i, rfl⟩, g, hg⟩ := X
  obtain ⟨r, hr, hgr⟩ := c.ratio i
  obtain ⟨κ, hκ⟩ := hv w
  have hvi : c.v w i ≠ 0 := (c.patch w i).mp ⟨g, hg⟩
  have hκ₀ : κ ≠ 0 := fun h => hvi (by rw [hκ, h, zero_mul])
  have hei : (schemePt w).eval (s i) ≠ 0 := fun h => hvi (by rw [hκ, h, mul_zero])
  refine ⟨i, hei, ?_⟩
  have key (j : Fin c.n) :
      g (r j) = ((schemePt w).eval (s i))⁻¹ * (schemePt w).eval (s j) := by
    rw [hgr g j, hg, hκ, hκ, mul_div_mul_left _ _ hκ₀, div_eq_inv_mul]
  have hrange : g '' ((c.D i).s : Set (c.D i).C.R) =
      ({((schemePt w).eval (s i))⁻¹} : Set ℂ_[p]) * Set.range fun m => (schemePt w).eval (s m) := by
    rw [hr, ← Set.range_comp, Set.singleton_mul, ← Set.range_comp]
    exact congrArg Set.range (funext key)
  have h1 : (1 : ℂ_[p]) ∈ g '' ((c.D i).s : Set (c.D i).C.R) := by
    rw [hr]
    exact ⟨r i, ⟨i, rfl⟩, by rw [key, inv_mul_cancel₀ hei]⟩
  show Submodule.span π.F (insert 1 (g '' ((c.D i).s : Set (c.D i).C.R))) = _
  rw [Set.insert_eq_of_mem h1, hrange, ← Submodule.span_mul_span]
  rfl

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
open scoped Pointwise in
/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, square identity on
each affine patch of the Segre embedding. The atlas ratios glue over `π.F`
(`SymmetricAtlas.exists_line`).
The square isomorphism compares the output denominators with the square
of the input denominator by a single scalar `z`. On a patch with linear
form of value `a`, both generating families divided by the square of that
form generate the unit ideal (`AV.exists_square_identity`).
Evaluation gives the equality over `ratios T a`. -/
theorem SymmetricAtlas.affine_square {π : Projector G p} (c : SymmetricAtlas π)
    (x y : π.A.Point ℂ_[p]) (X : ChartAt (Set.range c.D) x) (Y : ChartAt (Set.range c.D) y)
    (A : ChartAt (Set.range c.D) (x + y)) (B : ChartAt (Set.range c.D) (x - y)) :
    let T := X.coordSpan * Y.coordSpan
    let W := A.coordSpan * B.coordSpan
    ∃ z : ℂ_[p], z ≠ 0 ∧ ∀ a ∈ T, a ≠ 0 →
      Submodule.span π.F {z} * W * (ratios T a).toSubmodule =
        T ^ 2 * (ratios T a).toSubmodule := by
  intro T W
  obtain ⟨L, s, hs, hcl, hL, hv⟩ := c.exists_line
  obtain ⟨ζ, hζ, hsq⟩ := AV.exists_square_identity hs hL x y
  obtain ⟨i₁, h₁, e₁⟩ := ChartAt.coordSpan_eq c hv X
  obtain ⟨i₂, h₂, e₂⟩ := ChartAt.coordSpan_eq c hv Y
  obtain ⟨i₃, h₃, e₃⟩ := ChartAt.coordSpan_eq c hv A
  obtain ⟨i₄, h₄, e₄⟩ := ChartAt.coordSpan_eq c hv B
  set P := AV.valueSpan (k := π.F) s x * AV.valueSpan s y with hP
  set Q := AV.valueSpan (k := π.F) s (x + y) * AV.valueSpan s (x - y) with hQ
  set l := (schemePt x).eval (s i₁) * (schemePt y).eval (s i₂) with hl
  set u := (schemePt (x + y)).eval (s i₃) * (schemePt (x - y)).eval (s i₄) with hu
  have hl₀ : l ≠ 0 := mul_ne_zero h₁ h₂
  have hu₀ : u ≠ 0 := mul_ne_zero h₃ h₄
  have hT : T = Submodule.span π.F {l⁻¹} * P := by
    show X.coordSpan * Y.coordSpan = _
    rw [e₁, e₂, mul_mul_mul_comm, span_singleton_mul_span_singleton, ← hP, hl, mul_inv]
  have hW : W = Submodule.span π.F {u⁻¹} * Q := by
    show A.coordSpan * B.coordSpan = _
    rw [e₃, e₄, mul_mul_mul_comm, span_singleton_mul_span_singleton, ← hQ, hu, mul_inv]
  -- The standard patches give the identity after clearing denominators.
  set Gs : Set ℂ_[p] := (Set.range fun m => (schemePt x).eval (s m)) *
    Set.range fun m => (schemePt y).eval (s m)
  have hPG : P = Submodule.span π.F Gs := Submodule.span_mul_span _ _ _
  have hfg (w : π.A.Point ℂ_[p]) : (AV.valueSpan (k := π.F) s w).FG :=
    Submodule.fg_span (Set.finite_range _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Submodule.span π.F {ζ} * Q * P ^ N = P ^ (N + 2) := by
    obtain ⟨N, hN⟩ := exists_mul_pow_eq_of_ratios_generators (M := Submodule.span π.F {ζ} * Q)
      (N := P ^ 2) (G := Gs) ((Set.finite_range _).mul (Set.finite_range _))
      ((Submodule.fg_span_singleton ζ).mul ((hfg _).mul (hfg _)))
      (((hfg x).mul (hfg y)).pow 2) fun g hg hg₀ => by
        rw [← hPG]
        obtain ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩ := hg
        have hj : (schemePt x).eval (s j) ≠ 0 := left_ne_zero_of_mul hg₀
        have hj' : (schemePt y).eval (s j') ≠ 0 := right_ne_zero_of_mul hg₀
        have hmem : (schemePt x).eval (s j) * (schemePt y).eval (s j') ∈ P :=
          Submodule.mul_mem_mul (Submodule.subset_span ⟨j, rfl⟩)
            (Submodule.subset_span ⟨j', rfl⟩)
        rw [pow_mul_ratios hmem hg₀]
        exact hsq j j' hj hj'
    refine ⟨N, ?_⟩
    rw [← hPG] at hN
    rw [hN, ← pow_add, Nat.add_comm]
  refine ⟨ζ * u * l⁻¹ ^ 2, mul_ne_zero (mul_ne_zero hζ hu₀) (pow_ne_zero 2 (inv_ne_zero hl₀)),
    fun a ha ha₀ => ?_⟩
  obtain ⟨a', ha', rfl⟩ := Submodule.mem_span_singleton_mul.mp (hT ▸ ha)
  rewrite [hT, hW]
  exact mul_ratios_rescale hl₀ hu₀
    (mul_ratios_eq_of_mul_pow_eq hN ha' (right_ne_zero_of_mul ha₀))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
private theorem ChartAt.fg_coordSpan {π : Projector G p} {V : Set (DegreeChart π)}
    {x : π.A.Point ℂ_[p]} (X : ChartAt V x) : X.coordSpan.FG :=
  Submodule.fg_span (((X.D.s.finite_toSet).image X.g).insert 1)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, geometric square identity.
Clear denominators in the affine square identities of a symmetric atlas
to obtain equality after multiplication by a common power of the Segre span. -/
theorem symmetric_chart_spans (π : Projector G p) :
    ∃ V : Set (DegreeChart π), (∀ x : π.A.Point ℂ_[p], Nonempty (ChartAt V x)) ∧
      ∀ (x y : π.A.Point ℂ_[p]) (X : ChartAt V x) (Y : ChartAt V y)
        (A : ChartAt V (x + y)) (B : ChartAt V (x - y)),
        ∃ (n : ℕ) (z : ℂ_[p]), z ≠ 0 ∧
          Submodule.span π.F {z} * (A.coordSpan * B.coordSpan) * (X.coordSpan * Y.coordSpan) ^ n =
            (X.coordSpan * Y.coordSpan) ^ (n + 2) := by
  obtain ⟨c⟩ := symmetricAtlas_nonempty π
  refine ⟨Set.range c.D, ?_, fun x y X Y A B => ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := c.nz x
    obtain ⟨g, hg⟩ := (c.patch x i).mpr hi
    exact ⟨⟨c.D i, Set.mem_range_self i, g, hg⟩⟩
  · obtain ⟨z, hz, he⟩ := c.affine_square x y X Y A B
    have hT := X.fg_coordSpan.mul Y.fg_coordSpan
    have hW := A.fg_coordSpan.mul B.fg_coordSpan
    obtain ⟨n, hn⟩ := exists_mul_pow_eq_of_ratios
      ((Submodule.fg_span_singleton z).mul hW) (hT.pow 2) hT he
    refine ⟨n, z, hz, ?_⟩
    rw [hn, ← pow_add, Nat.add_comm]

omit [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, local square identity.
The coordinate span identity puts the same scalar in the arithmetic field
for every order. Taking least orders of nonzero elements converts products
to sums and each chart span to the negative of its largest pole. -/
theorem symmetric_charts (π : Projector G p) :
    ∃ V : Set (DegreeChart π), (∀ x : π.A.Point ℂ_[p], Nonempty (ChartAt V x)) ∧
      ∀ (j : ℕ) (x y : d.graphFixed π j) (X : ChartAt V x.val) (Y : ChartAt V y.val)
        (A : ChartAt V (x + y).val) (B : ChartAt V (x - y).val),
        ∃ z ∈ d.arithmetic (π.model c) j, z ≠ 0 ∧
          ∀ v : SliceOrder (d.arithmetic (π.model c) j),
            (A.poles v : ℤ) + B.poles v = 2 * ((X.poles v : ℤ) + Y.poles v) + v.ord z := by
  obtain ⟨V, cover, square⟩ := symmetric_chart_spans π
  refine ⟨V, cover, fun j x y X Y A B => ?_⟩
  obtain ⟨n, z, hn, he⟩ := square x.val y.val X Y A B
  let L := d.arithmetic (π.model c) j
  have mem (t : d.graphFixed π j) (Z : ChartAt V t.val) :=
    d.fixed_chart_mem π j Z.D Z.g (Z.point.symm ▸ t.property)
  have le (t : d.graphFixed π j) (Z : ChartAt V t.val) :
      Z.coordSpan ≤ L.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ (rfl | ⟨r, _, rfl⟩)
    · exact L.one_mem
    · exact mem t Z r
  have hz : z ∈ L := by
    refine scalar_mem_of_span_eq ?_ ?_ ?_ he
    · exact Submodule.mul_le.mpr fun _ hx _ hy => L.mul_mem (le x X hx) (le y Y hy)
    · simpa only [one_mul] using Submodule.mul_mem_mul X.one_mem_coordSpan Y.one_mem_coordSpan
    · simpa only [one_mul] using Submodule.mul_mem_mul A.one_mem_coordSpan B.one_mem_coordSpan
  refine ⟨z, hz, hn, fun v => ?_⟩
  have m (t : d.graphFixed π j) (Z : ChartAt V t.val) :
      v.HasMinimum Z.coordSpan (-(Z.poles v : ℤ)) :=
    v.hasMinimum_maxPole Z.g (mem t Z) Z.D.s
  have hU := (m x X).mul (m y Y)
  have hW := (m (x + y) A).mul (m (x - y) B)
  have h := ((v.hasMinimum_singleton hz hn).mul hW).mul (hU.pow n)
  rw [he] at h
  have e := h.unique (hU.pow (n + 2))
  push_cast at e
  linarith only [e]

section

open IntermediateField

/-- Exchange a parameter for `z`. Otherwise the tuple with `z` prepended
would be algebraically independent over `F`. -/
private theorem exists_algebraic_parameter {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω]
    (t : ι → Ω) {z : Ω} (hz : Transcendental F z)
    (ha : IsAlgebraic (adjoin F (Set.range t)) z) :
    ∃ i, IsAlgebraic (adjoin (adjoin F (t '' {i}ᶜ)) {z}) (t i) := by
  by_contra! h
  have hind : AlgebraicIndependent F (fun o : Option ι => o.elim z t) := by
    apply algebraicIndependent_of_set_of_finite {none}
    · rw [algebraicIndependent_singleton_iff (⟨none, rfl⟩ : ↥({none} : Set (Option ι)))]
      exact hz
    rintro s _ _ (_ | i) ho hi
    · exact (ho rfl).elim
    let K := adjoin F (t '' {i}ᶜ)
    let E := adjoin K {z}
    refine Transcendental.of_tower_top_of_subalgebra_le
      (B := (E.restrictScalars F).toSubalgebra) (Algebra.adjoin_le ?_) (h i)
    rintro _ ⟨_ | l, hl, rfl⟩
    · exact mem_adjoin_simple_self K z
    · have hli : l ≠ i := fun e => hi (e ▸ hl)
      exact E.algebraMap_mem ⟨t l, subset_adjoin F _ ⟨l, hli, rfl⟩⟩
  exact (AlgebraicIndependent.option_iff.mp hind).2 (isAlgebraic_adjoin_iff.mp ha)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
/-- Over any field over which the parameters are algebraic, the constants,
parameters and graph coordinates together generate a finite extension. -/
private theorem finite_adjoin_arithmetic (π : Projection G p) (j : ℕ)
    (E : IntermediateField π.F ℂ_[p]) (ht : ∀ i, IsAlgebraic E (d.model.centres.base i)) :
    FiniteDimensional E (adjoin E (d.arithmetic π j : Set ℂ_[p])) := by
  obtain ⟨s, hs⟩ : π.constants.FG := essFiniteType_iff.mp inferInstance
  rw [arithmetic, adjoin_adjoin_left, ← hs, ← adjoin_union, adjoin_adjoin_right]
  apply finiteDimensional_adjoin
  rintro x (hx | ⟨i, rfl⟩ | ⟨l, rfl⟩)
  · have hc : x ∈ π.constants := hs ▸ subset_adjoin π.F _ hx
    have ha := mem_algebraicClosure_iff.mp (le_algebraicClosure π.F _ π.constants hc)
    exact (ha.tower_top E).isIntegral
  · exact (ht i).isIntegral
  · have hx := d.model.centres.point_algebraic (algebraicClosure E ℂ_[p])
      (fun i => ⟨⟨_, mem_algebraicClosure_iff.mpr (ht i)⟩, rfl⟩) j l
    exact (hx.restrictScalars E).isIntegral

/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, detecting constants on
the arithmetic graph. If `z` is transcendental, exchange makes the omitted
parameter algebraic over the other parameters and `z`. The graph then
has positive finite degree on that slice. -/
theorem constant_of_sliceDegree_zero (π : Projector G p) (j : ℕ) (z : ℂ_[p])
    (hz : z ∈ d.arithmetic (π.model c) j) (h : ∀ i, d.sliceDegree π j i z = 0) :
    z ∈ algebraicClosure π.F ℂ_[p] := by
  rw [mem_algebraicClosure_iff]
  by_contra htr
  let t := d.model.centres.base
  let L := d.arithmetic (π.model c) j
  let B := adjoin π.F (Set.range t)
  have ha : IsAlgebraic B z := by
    have : FiniteDimensional B (adjoin B (L : Set ℂ_[p])) :=
      d.finite_adjoin_arithmetic (π.model c) j B fun i =>
        isAlgebraic_algebraMap (⟨t i, subset_adjoin π.F _ ⟨i, rfl⟩⟩ : B)
    exact (isAlgebraic_adjoin_iff_isAlgebraic B ℂ_[p] (S := L)).mp
      (Algebra.IsAlgebraic.of_finite B (adjoin B (L : Set ℂ_[p]))) z hz
  obtain ⟨i, hi⟩ := exists_algebraic_parameter t htr ha
  let K := adjoin π.F (t '' {i}ᶜ)
  let E := adjoin K {z}
  have ht (l) : IsAlgebraic E (t l) := by
    by_cases hl : l = i
    · exact hl ▸ hi
    · exact isAlgebraic_algebraMap
        (⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin π.F _ ⟨l, hl, rfl⟩⟩⟩ : E)
  have : FiniteDimensional E (adjoin E (L : Set ℂ_[p])) :=
    d.finite_adjoin_arithmetic (π.model c) j (E.restrictScalars π.F) ht
  exact (Module.finrank_pos (R := E) (M := adjoin E (L : Set ℂ_[p]))).ne' (h i)

end

section

open AlgebraicGeometry CategoryTheory PrimeSpectrum Topology

-- Plot.exists_formula chooses its own patch. Here the generator list is prescribed.
private theorem formula_on_chart {F R Ω : Type} [Field F] [CommRing R] [Field Ω]
    [Algebra F R] [Algebra F Ω] {A : AbVar F} (C : AV.Chart A) (s : Finset C.R)
    (x : A.Point R) (q₀ : R →ₐ[F] Ω) (h : ∃ g : C.R →ₐ[F] Ω, C.point g = A.map q₀ x) :
    ∃ (r : R) (b : s → R) (e : s → ℕ), q₀ r ≠ 0 ∧
      ∀ q : R →ₐ[F] Ω, q r ≠ 0 → ∃ g : C.R →ₐ[F] Ω, C.point g = A.map q x ∧
        ∀ a : s, g a = q (b a) / q (r ^ e a) := by
  let v := Additive.toMul x
  let z : PrimeSpectrum R := ⟨RingHom.ker q₀, RingHom.ker_isPrime q₀⟩
  have hm : v.left z ∈ Set.range C.inclusion.left := by
    obtain ⟨g, hg⟩ := h
    refine ⟨AV.Chart.support g, ?_⟩
    rw [← AV.Chart.point_image, hg]
    change v.left (PrimeSpectrum.comap q₀.toRingHom (default : PrimeSpectrum Ω)) = _
    rw [show (default : PrimeSpectrum Ω) = ⟨⊥, inferInstance⟩ from Subsingleton.elim _ _]
    rfl
  have ho : v.left ⁻¹' Set.range C.inclusion.left ∈ 𝓝 z :=
    (C.inclusion.left.isOpenEmbedding.isOpen_range.preimage v.left.continuous).mem_nhds hm
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  let l : R →ₐ[F] Localization.Away r := IsScalarTower.toAlgHom F R _
  have hd : Set.range (specMap l ≫ v).left ⊆ Set.range C.inclusion.left := by
    rintro _ ⟨u, rfl⟩
    apply hsub
    intro h
    change algebraMap R (Localization.Away r) r ∈ u.asIdeal at h
    exact u.isPrime.ne_top (u.asIdeal.eq_top_of_isUnit_mem h
      (IsLocalization.Away.algebraMap_isUnit _))
  obtain ⟨f, hf⟩ := lift_spec_patch C.inclusion (specMap l ≫ v) hd
  choose e b he using fun a : s => IsLocalization.Away.surj r (f a)
  refine ⟨r, b, e, (mem_basicOpen r z).mp hr, fun q hq => ?_⟩
  have hu : ∀ y : Submonoid.powers r, IsUnit (q y) := by
    rintro ⟨_, m, rfl⟩
    exact (map_pow q r m).symm ▸ (isUnit_iff_ne_zero.mpr hq).pow m
  let q' : Localization.Away r →ₐ[F] Ω := IsLocalization.liftAlgHom hu
  have hl : q'.comp l = q := by
    ext z
    exact IsLocalization.lift_eq (g := q.toRingHom) hu _
  refine ⟨q'.comp f, ?_, fun a => ?_⟩
  · change Additive.ofMul (specMap (q'.comp f) ≫ C.inclusion) =
      Additive.ofMul (specMap q ≫ v)
    rw [specMap_comp, Category.assoc, hf, ← Category.assoc, ← specMap_comp, hl]
  · have h : f a * l r ^ e a = l (b a) := he a
    rw [map_pow, eq_div_iff (pow_ne_zero _ hq), ← hl, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgHom.comp_apply, ← map_pow, ← map_mul, h]

omit [IsAlgClosed k] in
private theorem projected_formula (π : Projector G p) (v : LogBound.Projection.ring π.A ℂ_[p])
    (D : DegreeChart π) (hD : ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (π.point (w.chart.point ((completion k p).comp w.f)))) :
    ∃ (b r : D.s → w.chart.R), ∀ᶠ j in atTop,
      ∃ (q : w.chart.R →ₐ[k] ℂ_[p]) (g : D.C.R →ₐ[π.F] ℂ_[p]),
        (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) ∧
        D.C.point g = v.val (d.projected (π.model c) j) ∧
        ∀ a : D.s, g a = q (b a) / q (r a) := by
  obtain ⟨f, hf⟩ := (show Represented v.val from v.property)
  let : Algebra π.F w.chart.R := Projector.base π w.chart
  let x : π.A.Point w.chart.R := Additive.ofMul (Additive.toMul (π.plot w.chart) ≫ f)
  have hx (q : w.chart.R →ₐ[k] ℂ_[p]) :
      π.A.map (π.restrict w.chart q) x = v.val (π.point (w.chart.point q)) := by
    rw [← π.apply_plot w.chart]
    apply Additive.toMul.injective
    refine Eq.trans ?_ (hf _).symm
    exact (Category.assoc (specMap (π.restrict w.chart q))
      (Additive.toMul (π.plot w.chart)) f).symm
  rw [← hx] at hD
  obtain ⟨r, b, e, hr, he⟩ := formula_on_chart D.C D.s x _ hD
  refine ⟨b, fun a => r ^ e a, ?_⟩
  filter_upwards [d.regular (r := r) hr] with j hj
  obtain ⟨q, hq, hne, ha⟩ := hj
  obtain ⟨g, hg, hb⟩ := he (π.restrict w.chart q) hne
  rw [hx, hq] at hg
  exact ⟨q, g, ha, hg, hb⟩

end

section

open IntermediateField

omit [IsAlgClosed k] in
private theorem sliceDegree_algebraic (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (z : ℂ_[p]) (hz : IsAlgebraic (adjoin π.F (d.model.centres.base '' {i}ᶜ)) z) :
    d.sliceDegree π j i z = 0 := by
  let K := adjoin π.F (d.model.centres.base '' {i}ᶜ)
  let E := adjoin K {z}
  let L := d.arithmetic (π.model c) j
  have ht : Transcendental K (d.model.centres.base i) :=
    transcendental_adjoin_iff.mpr ((d.model.centres.independent π.F).transcendental_adjoin
      (s := {i}ᶜ) (by simp))
  have hm : d.model.centres.base i ∈ L := by
    unfold L arithmetic
    rw [adjoin_adjoin_left]
    exact (show adjoin π.F _ ≤ _ from le_sup_right)
      (subset_adjoin π.F _ (.inl ⟨i, rfl⟩))
  by_contra hn
  have : FiniteDimensional E (adjoin E (L : Set ℂ_[p])) :=
    .of_finrank_pos (Nat.pos_of_ne_zero hn)
  have : FiniteDimensional K E := adjoin.finiteDimensional hz.isIntegral
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have ha := (isAlgebraic_adjoin_iff_isAlgebraic E ℂ_[p] (S := L)).mp
    (Algebra.IsAlgebraic.of_finite E (adjoin E (L : Set ℂ_[p]))) _ hm
  exact ht (ha.restrictScalars K)

private theorem simple_degree_le {F E Ω : Type} [Field F] [Field E] [Field Ω]
    [Algebra F E] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
    {z : Ω} (hz : IsAlgebraic F z) :
    Module.finrank E (adjoin E {z}) ≤ (minpoly F z).natDegree := by
  rw [adjoin.finrank (hz.tower_top E).isIntegral]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F E z)
    ((minpoly.monic hz.isIntegral).map (algebraMap F E)).ne_zero).trans
      Polynomial.natDegree_map_le

private theorem finrank_adjoin_union (E : Type) {Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    (S U : Set Ω) :
    Module.finrank E (adjoin E (S ∪ U)) =
      Module.finrank E (adjoin E S) * Module.finrank (adjoin E S) (adjoin (adjoin E S) U) := by
  rw [← adjoin_adjoin_left]
  exact (Module.finrank_mul_finrank E (adjoin E S) (adjoin (adjoin E S) U)).symm

/-- Compute the degree over a simple subfield of `K(S)` in the ambient field. -/
private theorem finrank_over_simple {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (S : Set Ω) (a : adjoin K S) :
    Module.finrank (adjoin K {a}) (adjoin K S) =
      Module.finrank (adjoin K {a.val}) (adjoin (adjoin K {a.val}) S) := by
  have h : (adjoin (adjoin K {a.val}) S).restrictScalars K = adjoin K S := by
    rw [adjoin_adjoin_left, adjoin_union, sup_eq_right.mpr (adjoin_simple_le_iff.mpr a.property)]
  let i : adjoin K {a} ≃ₐ[K] adjoin K {a.val} :=
    (liftAlgEquiv _).trans (equivOfEq (lift_adjoin_simple K (adjoin K S) a))
  let j : adjoin K S ≃+* adjoin (adjoin K {a.val}) S := (equivOfEq h.symm).toRingEquiv
  exact Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv j (RingHom.ext fun _ => rfl)

/-- If `K(S)` is finite over the parameter field, a transcendental element
of `K(S)` can replace the parameter. -/
private theorem finite_over_simple {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (S : Set Ω) (t : Ω)
    (hf : ∀ E : IntermediateField K Ω, IsAlgebraic E t → FiniteDimensional E (adjoin E S))
    {a : Ω} (ha : a ∈ adjoin K S) (htr : Transcendental K a) :
    FiniteDimensional (adjoin K {a}) (adjoin (adjoin K {a}) S) := by
  let B := adjoin K {t}
  have : FiniteDimensional B (adjoin B (adjoin K S : Set Ω)) := by
    rw [adjoin_adjoin_right]
    exact hf B (isAlgebraic_algebraMap (⟨t, mem_adjoin_simple_self K t⟩ : B))
  have halg := (isAlgebraic_adjoin_iff_isAlgebraic B Ω (S := adjoin K S)).mp
    (Algebra.IsAlgebraic.of_finite B (adjoin B (adjoin K S : Set Ω))) a ha
  let v : Unit → Ω := fun _ => t
  obtain ⟨i, hi⟩ := exists_algebraic_parameter v htr (by
    rw [show Set.range v = {t} from Set.range_const]
    exact halg)
  change IsAlgebraic ((adjoin (adjoin K (v '' {i}ᶜ)) {a}).restrictScalars K) t at hi
  have he : ({i}ᶜ : Set Unit) = ∅ := by ext j; simp [Subsingleton.elim j i]
  apply hf
  rwa [adjoin_adjoin_left, he, Set.image_empty, Set.empty_union] at hi

/-- Adjoining the two inputs after the graph preserves finiteness. -/
private theorem finite_adjoin_graph_pair {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (L E : IntermediateField F Ω) {x y : Ω} (hx : IsAlgebraic L x) (hy : IsAlgebraic L y)
    (hf : FiniteDimensional E (adjoin E (L : Set Ω))) :
    FiniteDimensional E (adjoin E ((L : Set Ω) ∪ {x, y})) := by
  let T := adjoin E (L : Set Ω)
  let : Algebra L T := (inclusion (show L ≤ T.restrictScalars F from subset_adjoin E _)).toAlgebra
  have : IsScalarTower L T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional T (adjoin T {x, y}) :=
    finiteDimensional_adjoin_pair (hx.tower_top T).isIntegral (hy.tower_top T).isIntegral
  apply FiniteDimensional.of_finrank_pos
  rw [finrank_adjoin_union]
  exact Nat.mul_pos Module.finrank_pos Module.finrank_pos

/-- Over a field already containing `x`, the only additional cost beyond
the graph is the degree of `y`, which can only decrease under base change. -/
private theorem finrank_adjoin_graph_le {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (L E : IntermediateField F Ω) {x y : Ω} (hx : x ∈ E) (hy : IsAlgebraic L y) :
    Module.finrank E (adjoin E ((L : Set Ω) ∪ {x, y})) ≤
      Module.finrank L (adjoin L {y}) * Module.finrank E (adjoin E (L : Set Ω)) := by
  have h : adjoin E {x} = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨⟨x, hx⟩, rfl⟩)
  rw [adjoin_union, ← Set.singleton_union, adjoin_union, h, sup_eq_right.mpr bot_le, ← adjoin_union,
    finrank_adjoin_union, mul_comm, adjoin.finrank hy.isIntegral]
  let T := adjoin E (L : Set Ω)
  let : Algebra L T := (inclusion (show L ≤ T.restrictScalars F from subset_adjoin E _)).toAlgebra
  have : IsScalarTower L T Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Nat.mul_le_mul_right _ (simple_degree_le (E := T) hy)

/-- Apply the pole inequality inside the common field, then compute all
three degrees in the ambient field. -/
private theorem finrank_adjoin_add_mul_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (S : Set Ω) (hf : ∀ a ∈ adjoin K S, Transcendental K a →
      FiniteDimensional (adjoin K {a}) (adjoin (adjoin K {a}) S))
    {x y z : Ω} (hx : x ∈ adjoin K S) (hy : y ∈ adjoin K S) (hz : z ∈ adjoin K S)
    (he : z = x + y ∨ z = x * y) (ht : Transcendental K z) :
    Module.finrank (adjoin K {z}) (adjoin (adjoin K {z}) S) ≤
      Module.finrank (adjoin K {x}) (adjoin (adjoin K {x}) S) +
      Module.finrank (adjoin K {y}) (adjoin (adjoin K {y}) S) := by
  let M := adjoin K S
  let X : M := ⟨x, hx⟩
  let Y : M := ⟨y, hy⟩
  let Z : M := ⟨z, hz⟩
  have hfin (a : M) (ha : Transcendental K a) : FiniteDimensional (adjoin K {a}) M := by
    have := hf a.val a.property (fun h => ha (IntermediateField.isAlgebraic_iff.mpr h))
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_over_simple]
    exact Module.finrank_pos
  have he' : Z = X + Y ∨ Z = X * Y := he.imp Subtype.ext Subtype.ext
  have ht' : Transcendental K Z := fun h => ht (IntermediateField.isAlgebraic_iff.mp h)
  have h := PoleDegree.finrank_add_mul_le (hfin X) (hfin Y) he' ht'
  rw [finrank_over_simple, finrank_over_simple, finrank_over_simple] at h
  exact h

omit [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`.
On one parameter curve, work in the compositum of two finite extensions
of the arithmetic graph. Bound pole orders of sums and products there,
then account for the two degrees of pullback. -/
theorem sliceDegree_add_mul_le (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (x y z : ℂ_[p]) (hx : IsAlgebraic (d.arithmetic (π.model c) j) x)
    (hy : IsAlgebraic (d.arithmetic (π.model c) j) y) (hz : z = x + y ∨ z = x * y) :
    let L := d.arithmetic (π.model c) j
    d.sliceDegree π j i z ≤ Module.finrank L (adjoin L {y}) * d.sliceDegree π j i x +
      Module.finrank L (adjoin L {x}) * d.sliceDegree π j i y := by
  intro L
  let t := d.model.centres.base
  let K := adjoin π.F (t '' {i}ᶜ)
  by_cases ht : IsAlgebraic K z
  · rw [d.sliceDegree_algebraic π j i z ht]
    exact Nat.zero_le _
  let S := (L : Set ℂ_[p]) ∪ {x, y}
  let M := adjoin K S
  have hf (E : IntermediateField K ℂ_[p]) (hi : IsAlgebraic E (t i)) :
      FiniteDimensional E (adjoin E S) := by
    refine finite_adjoin_graph_pair L (E.restrictScalars π.F) hx hy
      (d.finite_adjoin_arithmetic (π.model c) j (E.restrictScalars π.F) ?_)
    intro l
    by_cases hl : l = i
    · exact hl ▸ hi
    · exact isAlgebraic_algebraMap
        (⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin π.F _ ⟨l, hl, rfl⟩⟩⟩ : E)
  have hfin (a : ℂ_[p]) (ha : a ∈ M) := finite_over_simple S (t i) hf ha
  have hX : x ∈ M := subset_adjoin K S (.inr (Set.mem_insert x {y}))
  have hY : y ∈ M := subset_adjoin K S (.inr (Set.mem_insert_of_mem x rfl))
  have hZ : z ∈ M := by
    rcases hz with rfl | rfl
    · exact M.add_mem hX hY
    · exact M.mul_mem hX hY
  have := hfin z hZ ht
  refine (finrank_le_of_le_right (adjoin.mono (adjoin K {z}) (L : Set ℂ_[p]) S
    Set.subset_union_left)).trans ((finrank_adjoin_add_mul_le S hfin hX hY hZ hz ht).trans
      (Nat.add_le_add ?_ ?_))
  · exact finrank_adjoin_graph_le L ((adjoin K {x}).restrictScalars π.F)
      (mem_adjoin_simple_self K x) hy
  · unfold S
    rw [Set.pair_comm x y]
    exact finrank_adjoin_graph_le L ((adjoin K {y}).restrictScalars π.F)
      (mem_adjoin_simple_self K y) hx

section

open MvPolynomial OAI.NumberTheory.Transcendence.Arith.Elim

/-- Specializing at independent parameters preserves a nonzero coefficient.
The resulting equation bounds the degree over any field containing them. -/
private theorem specialized_degree_le {ι E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    {t : ι → Ω} (ht : AlgebraicIndependent ℤ t)
    (hm : ∀ l, t l ∈ Set.range (algebraMap E Ω))
    {P : MvPolynomial (Option ι) ℤ} (hP : P ≠ 0) {z : Ω}
    (hz : (atTuple t P).IsRoot z) :
    Module.finrank E (adjoin E {z}) ≤ P.totalDegree := by
  choose b hb using hm
  have he : (atTuple b P).map (algebraMap E Ω) = atTuple t P := by
    ext r
    rw [Polynomial.coeff_map, coeff_atTuple, coeff_atTuple, ← aeval_algebraMap_apply,
      show algebraMap E Ω ∘ b = t from funext hb]
  have hn : atTuple t P ≠ 0 := by
    rw [atTuple_eq_map, Ne, ← Polynomial.map_zero ((aeval (R := ℤ) t).toRingHom)]
    have hp : optionEquivLeft ℤ ι P ≠ 0 := by simpa using hP
    exact fun h => hp (Polynomial.map_injective _ ht h)
  have hb' : atTuple b P ≠ 0 := fun h => hn (by rw [← he, h, Polynomial.map_zero])
  have hr : Polynomial.aeval z (atTuple b P) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, he]
    exact hz
  have ha : IsAlgebraic E z := ⟨_, hb', hr⟩
  rw [adjoin.finrank ha.isIntegral]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd E z hr) hb').trans (natDegree_atTuple b P)

/-- Exchange the last variable of a sheet equation with the missing parameter. -/
private theorem exchange_degree_le {ι F Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    {t : ι → Ω} (ht : AlgebraicIndependent F t) (i : ι) {z : Ω}
    (hz : Transcendental (adjoin F (t '' {i}ᶜ)) z)
    (E : IntermediateField (adjoin F (t '' {i}ᶜ)) Ω) (hm : z ∈ E)
    {P : MvPolynomial (Option ι) ℤ} (hP : P ≠ 0) (hr : (atTuple t P).IsRoot z) :
    Module.finrank E (adjoin E {t i}) ≤ P.totalDegree := by
  classical
  let b := Function.update t i z
  have hb (l : ι) (h : l ≠ i) : b l = t l := Function.update_of_ne h _ _
  have hi : b i = z := Function.update_self _ _ _
  have hind : AlgebraicIndependent F b := by
    apply (AlgebraicIndependent.iff_transcendental_adjoin_image i).mpr
    constructor
    · rw [show (fun l : {l // l ≠ i} => b l) = (fun l : {l // l ≠ i} => t l) from
        funext (fun l => hb l l.property)]
      exact (AlgebraicIndependent.iff_transcendental_adjoin_image i |>.mp ht).1
    · rw [hi, show b '' {i}ᶜ = t '' {i}ᶜ from Set.image_congr fun l hl => hb l hl]
      exact transcendental_adjoin_iff.mp hz
  let σ := Equiv.swap (none : Option ι) (some i)
  have hs : snoc b (t i) ∘ σ = snoc t z := by
    funext l
    cases l with
    | none => simp [σ, snoc, hi]
    | some l =>
      by_cases h : l = i
      · subst l; simp [σ, snoc]
      · simp [σ, Equiv.swap_apply_def, snoc, h, hb l h]
  refine le_trans (specialized_degree_le (E := E)
    (hind.restrictScalars (Int.cast_injective (α := F))) ?_
    (mt (rename_eq_zero_iff_of_injective P σ.injective).mp hP) ?_)
    (totalDegree_rename_le σ P)
  · intro l
    by_cases h : l = i
    · rw [h, hi]; exact ⟨⟨z, hm⟩, rfl⟩
    · rw [hb l h]
      exact ⟨⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin F _ ⟨l, h, rfl⟩⟩⟩, rfl⟩
  · rw [Polynomial.IsRoot, eval_atTuple, aeval_rename, hs, ← eval_atTuple]
    exact hr

end

section

open Approximation

variable {ι : Type} [Fintype ι] {x : ι → ℂ_[p]}

/-- One coordinate already lies in the base field. Count the other roots
only after the base contains all the parameters. -/
private theorem remaining_roots_degree (s : Centres x) (j : ℕ) (a : ι)
    (E : Type) [Field E] [Algebra E ℂ_[p]]
    (ht : ∀ l, s.base l ∈ Set.range (algebraMap E ℂ_[p]))
    (ha : s.point j a ∈ Set.range (algebraMap E ℂ_[p])) :
    s.family.H j * Module.finrank E (adjoin E (Set.range (s.point j))) ≤
      s.family.H j ^ Fintype.card ι := by
  classical
  let v : {l // l ≠ a} → ℂ_[p] := fun l => s.point j l
  have he : adjoin E (Set.range (s.point j)) = adjoin E (Set.range v) := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨l, rfl⟩
      by_cases h : l = a
      · obtain ⟨b, hb⟩ := ha
        rw [h, ← hb]
        exact IntermediateField.algebraMap_mem _ _
      · exact subset_adjoin E _ ⟨⟨l, h⟩, rfl⟩
    · exact adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨l.val, rfl⟩)
  rw [he]
  refine (Nat.mul_le_mul_left _ (tuple_degree v (s.family.H j) ?_)).trans ?_
  · choose b hb using ht
    intro l
    have hi := coordinate_algebraic s.family E b hb j (some l.val)
    have := adjoin.finiteDimensional hi.isIntegral
    have hm : v l ∈ adjoin E {s.family.w j (some l.val)} :=
      div_mem (mem_adjoin_simple_self _ _) (pow_mem (IntermediateField.natCast_mem _ _) _)
    exact (finrank_le_of_le_right (adjoin_simple_le_iff.mpr hm)).trans
      (coordinate_degree s.family E b hb j (some l.val))
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (s.family.hH j)
      (Fintype.card_subtype_lt (p := fun l => l ≠ a) (x := a) (by simp))

set_option maxHeartbeats 400000 in
/-- Undo the normalization to exchange a nonconstant coordinate for the
missing parameter. -/
private theorem parameter_degree (s : Centres x) (F : Type) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Algebra F ℂ_[p]] (j : ℕ) (i : Fin s.m) (a : ι)
    (ha : Transcendental (adjoin F (s.base '' {i}ᶜ)) (s.point j a)) :
    let E := adjoin (adjoin F (s.base '' {i}ᶜ)) {s.point j a}
    Module.finrank E (adjoin E {s.base i}) ≤ s.family.H j := by
  let K := adjoin F (s.base '' {i}ᶜ)
  intro E
  have hw : Transcendental K (s.family.w j (some a)) := by
    intro h
    apply ha
    rw [Centres.point, recover, div_eq_mul_inv]
    exact h.mul ((isAlgebraic_natCast p).pow s.b).inv
  have hm : s.family.w j (some a) ∈ E := by
    have h : s.point j a ∈ E := mem_adjoin_simple_self _ _
    have h' := E.mul_mem h (pow_mem (IntermediateField.natCast_mem E p) s.b)
    rwa [Centres.point, recover, div_mul_cancel₀ _ (factor_ne p s.b)] at h'
  obtain ⟨P, hp, _, hn, hr, _⟩ := (s.family.sheet j).root (some a)
  change (OAI.NumberTheory.Transcendence.Arith.Elim.atTuple s.base P).IsRoot
    (s.family.w j (some a)) at hr
  -- The sheet uses the integer algebra induced from the completion.
  have hℤ : (inferInstance : Algebra ℤ ℂ_[p]) = Ring.toIntAlgebra ℂ_[p] :=
    Subsingleton.elim _ _
  refine (exchange_degree_le (s.independent F) i hw E hm hn ?_).trans hp
  rw [← hℤ]
  exact hr

/-- On a nonconstant slice, adjoining the parameters costs one sheet
degree, in place of the degree of the chosen root. -/
private theorem sheet_slice_degree (s : Centres x) (F : Type) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Algebra F ℂ_[p]] (j : ℕ) (i : Fin s.m) (a : ι)
    (ha : Transcendental (adjoin F (s.base '' {i}ᶜ)) (s.point j a)) :
    let E := adjoin (adjoin F (s.base '' {i}ᶜ)) {s.point j a}
    Module.finrank E (adjoin E (Set.range s.base ∪ Set.range (s.point j))) ≤
      s.family.H j ^ Fintype.card ι := by
  intro E
  let T := adjoin E (Set.range s.base)
  have ht : T = adjoin E {s.base i} := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr
      rintro _ ⟨l, rfl⟩
      by_cases h : l = i
      · rw [h]; exact mem_adjoin_simple_self _ _
      · exact IntermediateField.algebraMap_mem _ (⟨s.base l, E.algebraMap_mem
          ⟨s.base l, subset_adjoin F _ ⟨l, h, rfl⟩⟩⟩ : E)
    · exact adjoin_simple_le_iff.mpr (subset_adjoin E _ ⟨i, rfl⟩)
  have hd : Module.finrank E T ≤ s.family.H j := by
    rw [ht]
    exact parameter_degree s F j i a ha
  rw [finrank_adjoin_union]
  refine (Nat.mul_le_mul_right _ hd).trans (remaining_roots_degree s j a T ?_ ?_)
  · exact fun l => ⟨⟨s.base l, subset_adjoin E _ ⟨l, rfl⟩⟩, rfl⟩
  · have hm : s.point j a ∈ E := mem_adjoin_simple_self _ _
    exact ⟨⟨s.point j a, T.algebraMap_mem ⟨_, hm⟩⟩, rfl⟩

end

/-- Adjoining the fixed constants after base change costs at most their
original degree, by the primitive element theorem. -/
private theorem with_constants_degree {F Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    (B E : IntermediateField F Ω) [FiniteDimensional F B] (S : Set Ω) :
    Module.finrank E (adjoin E (↑(B ⊔ adjoin F S) : Set Ω)) ≤
      Module.finrank F B * Module.finrank E (adjoin E S) := by
  obtain ⟨b, hb⟩ := Field.exists_primitive_element F B
  have he : adjoin F {(b : Ω)} = B := by
    simpa only [lift_adjoin_simple, IntermediateField.lift_top] using congrArg lift hb
  have ha : IsAlgebraic F (b : Ω) :=
    mem_algebraicClosure_iff.mp (le_algebraicClosure F _ B b.property)
  rw [← he, ← adjoin_union, adjoin_adjoin_right, adjoin_union, adjoin.finrank ha.isIntegral]
  exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ (simple_degree_le ha))

omit [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`.
Exchange a nonconstant source generator for the missing parameter in
its sheet relation, then adjoin the other roots. -/
theorem generator_slice_bound (π : Projector G p) (a : c.s) :
    ∃ C : ℕ, ∀ j i, d.sliceDegree π j i (d.model.point j (.inl (.inl a))) ≤
      C * d.model.centres.family.H j ^
        Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params) := by
  let B : IntermediateField π.F ℂ_[p] := (π.model c).constants
  have : FiniteDimensional π.F B := (π.model c).finiteConstants
  refine ⟨Module.finrank π.F B, fun j i => ?_⟩
  let s := d.model.centres
  let K := adjoin π.F (s.base '' {i}ᶜ)
  let z := d.model.point j (.inl (.inl a))
  by_cases hz : IsAlgebraic K z
  · rw [d.sliceDegree_algebraic π j i _ hz]
    exact Nat.zero_le _
  let E := adjoin K {z}
  unfold sliceDegree arithmetic
  rw [adjoin_adjoin_left]
  exact (with_constants_degree B (E.restrictScalars π.F)
    (Set.range s.base ∪ Set.range (s.point j))).trans
    (Nat.mul_le_mul_left _ (sheet_slice_degree s π.F j i (.inl (.inl (.inl a))) hz))

end

section

open IntermediateField WeilCurves.FunctionField

/-- For the curve calculation in Proposition 11.1 (`eq:qform6`), write
the degree of a divisor as a sum over all places. -/
private theorem weighted_sum {K M : Type} [Field K] [Field M] [Algebra K M]
    (D : Divisor K M) : ∑ᶠ P, D P * (P.deg : ℤ) = D.deg :=
  finsum_eq_finsetSum_of_support_subset _ (s := D.support) fun _ h =>
    Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul h)

/-- Proposition 11.1 (`eq:qform6`). Restrict the orders of the function
field to `L`, counting each place with its residue degree. The sum of
pole parts is the polar divisor degree. -/
private theorem weighted_places {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K L : IntermediateField F Ω) [PerfectField K] [IsFunctionField K (adjoin K (L : Set Ω))] :
    ∃ S : SlicePlaces L, ∀ (z : Ω) (hz : z ∈ L),
      ((∑ᶠ a, (S.place a).pole z : ℕ) : ℤ) =
        (Divisor.polarDivisor K (⟨z, subset_adjoin K _ hz⟩ : adjoin K (L : Set Ω))).deg := by
  classical
  let M := adjoin K (L : Set Ω)
  let lift (z : Ω) : M := if hz : z ∈ L then ⟨z, subset_adjoin K _ hz⟩ else 0
  have val {z : Ω} (hz : z ∈ L) : (lift z).val = z := by simp [lift, hz]
  have lift_ne {z : Ω} (hz : z ∈ L) (hn : z ≠ 0) : lift z ≠ 0 :=
    fun e => hn ((val hz).symm.trans (congrArg Subtype.val e))
  let place (P : Place K M) : SliceOrder L := {
    ord := fun z => P.ord (lift z) * P.deg
    constant := by
      intro a
      have h : lift (algebraMap F Ω a) = algebraMap K M (algebraMap F K a) :=
        Subtype.ext (val (L.algebraMap_mem a))
      rw [h, P.ord_algebraMap_base, zero_mul]
    mul := by
      intro x y hx hy hnx hny
      have h : lift (x * y) = lift x * lift y := Subtype.ext (by
        rw [val (L.mul_mem hx hy), IntermediateField.coe_mul, val hx, val hy])
      rw [h, P.ord_mul (lift_ne hx hnx) (lift_ne hy hny), add_mul]
    add := by
      intro x y hx hy hn
      have h : lift (x + y) = lift x + lift y := Subtype.ext (by
        rw [val (L.add_mem hx hy), IntermediateField.coe_add, val hx, val hy])
      have ne : lift x + lift y ≠ 0 := h ▸ lift_ne (L.add_mem hx hy) hn
      rw [h, ← min_mul_of_nonneg _ _ (Int.natCast_nonneg P.deg)]
      exact mul_le_mul_of_nonneg_right (P.min_le_ord_add ne) (Int.natCast_nonneg _) }
  let S : SlicePlaces L := {
    ι := Place K M
    place := place
    finite := fun z _ =>
      (Divisor.div K (lift z)).hasFiniteSupport.mul_left (fun P => (P.deg : ℤ))
    product := fun z _ _ =>
      (weighted_sum (Divisor.div K (lift z))).trans (Divisor.deg_div (lift z)) }
  refine ⟨S, fun z hz => ?_⟩
  have he : (⟨z, subset_adjoin K _ hz⟩ : M) = lift z := Subtype.ext (val hz).symm
  rw [he, ← weighted_sum]
  refine ((Nat.castAddMonoidHom ℤ).map_finsum (S.finite_pole hz)).trans (finsum_congr ?_)
  intro P
  change ((-(P.ord (lift z) * (P.deg : ℤ))).toNat : ℤ) = _
  rw [Divisor.polarDivisor_apply, max_mul_of_nonneg _ _ (Int.natCast_nonneg _), zero_mul, neg_mul]
  omega

omit [IsAlgClosed k] in
/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, scalar degrees on one
parameter curve. The omitted parameter exhibits a one-variable function
field. The polar divisor of a nonconstant scalar has degree `sliceDegree`,
and algebraic scalars have no poles and infinite extension degree. -/
theorem slice_orders (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m) :
    ∃ P : SlicePlaces (d.arithmetic (π.model c) j),
      ∀ z ∈ d.arithmetic (π.model c) j, d.sliceDegree π j i z = ∑ᶠ a, (P.place a).pole z := by
  let t := d.model.centres.base
  let K := adjoin π.F (t '' {i}ᶜ)
  let L := d.arithmetic (π.model c) j
  let M := adjoin K (L : Set ℂ_[p])
  have ht : Transcendental K (t i) :=
    transcendental_adjoin_iff.mpr ((d.model.centres.independent π.F).transcendental_adjoin
      (s := {i}ᶜ) (by simp))
  have hm : t i ∈ L := by
    unfold L arithmetic
    rw [adjoin_adjoin_left]
    exact (show adjoin π.F _ ≤ _ from le_sup_right)
      (subset_adjoin π.F _ (.inl ⟨i, rfl⟩))
  let T : M := ⟨t i, subset_adjoin K _ hm⟩
  have : IsFunctionField K M := by
    refine ⟨T, fun h => ht (IntermediateField.isAlgebraic_iff.mp h), ?_⟩
    let E := adjoin K {t i}
    have : FiniteDimensional E (adjoin E (L : Set ℂ_[p])) := by
      apply d.finite_adjoin_arithmetic (π.model c) j (E.restrictScalars π.F)
      intro l
      by_cases hl : l = i
      · subst l
        exact isAlgebraic_algebraMap (⟨t i, mem_adjoin_simple_self K _⟩ : E)
      · exact isAlgebraic_algebraMap
          (⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin π.F _ ⟨l, hl, rfl⟩⟩⟩ : E)
    apply FiniteDimensional.of_finrank_pos
    rw [finrank_over_simple]
    exact Module.finrank_pos
  obtain ⟨S, hS⟩ := weighted_places K L
  refine ⟨S, fun z hz => ?_⟩
  let Z : M := ⟨z, subset_adjoin K _ hz⟩
  apply Nat.cast_injective (R := ℤ)
  rw [hS z hz]
  by_cases ha : IsAlgebraic K Z
  · have h : Divisor.polarDivisor K Z = 0 := by
      ext P
      simp [P.ord_eq_zero_of_isAlgebraic ha]
    rw [d.sliceDegree_algebraic π j i z (IntermediateField.isAlgebraic_iff.mp ha),
      h, Divisor.deg_zero, Nat.cast_zero]
  · rw [Divisor.deg_polarDivisor ha, finrank_over_simple]
    rfl

end

/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, restriction to curves.
Sum the local square identity and use the product formula. Varying just
the chart at the first point proves chart independence. A single linear
combination realizes all the pole maxima on each parameter curve. -/
theorem slice_charts (π : Projector G p) :
    ∃ V : Set (DegreeChart π),
      (∀ x : π.A.Point ℂ_[p], ∃ D ∈ V, ∃ g : D.C.R →ₐ[π.F] ℂ_[p], D.C.point g = x) ∧
      ∀ (j : ℕ) (i : Fin d.model.centres.m), ∃ q : d.graphFixed π j → ℕ,
        Parallelogram q ∧ ∀ D ∈ V, ∀ (g : D.C.R →ₐ[π.F] ℂ_[p]) (x : d.graphFixed π j),
          D.C.point g = x.val → IsGreatest (d.tests π j i D g) (q x) := by
  obtain ⟨V, cover, square⟩ := d.symmetric_charts π
  refine ⟨V, fun x => ?_, fun j i => ?_⟩
  · obtain ⟨X⟩ := cover x
    exact ⟨X.D, X.mem, X.g, X.point⟩
  obtain ⟨P, hP⟩ := d.slice_orders π j i
  let S (x : d.graphFixed π j) := Classical.choice (cover x.val)
  let total {x : π.A.Point ℂ_[p]} (X : ChartAt V x) := ∑ᶠ a, X.poles (P.place a)
  let q (x : d.graphFixed π j) := total (S x)
  have mem (x : d.graphFixed π j) (X : ChartAt V x.val) :=
    d.fixed_chart_mem π j X.D X.g (X.point.symm ▸ x.property)
  have finite (x : d.graphFixed π j) (X : ChartAt V x.val) :
      Function.HasFiniteSupport fun a => X.poles (P.place a) :=
    P.finite_maxPole X.g (mem x X) X.D.s
  have law (x y : d.graphFixed π j) (X : ChartAt V x.val) :
      q (x + y) + q (x - y) = 2 * (total X + q y) := by
    obtain ⟨z, hz, hn, he⟩ := square j x y X (S y) (S (x + y)) (S (x - y))
    exact sum_square (finite x X) (finite y (S y)) (finite _ (S (x + y)))
      (finite _ (S (x - y))) (P.finite z hz) (P.product z hz hn) fun a => he (P.place a)
  have hq : Parallelogram q := fun x y => law x y (S x)
  refine ⟨q, hq, ?_⟩
  intro D hD g x hg
  let X : ChartAt V x.val := ⟨D, hD, g, hg⟩
  have eq : q x = total X := by
    have := (hq x 0).symm.trans (law x 0 X)
    omega
  rw [eq]
  exact P.greatest g (mem x X) D.s (d.sliceDegree π j i) hP

section

open IntermediateField

omit [IsAlgClosed k]

-- A fixed chart coefficient may lie outside the arithmetic graph.
private structure SliceBound (π : Projector G p) (j C : ℕ) (x : ℂ_[p]) : Prop where
  alg : IsAlgebraic (d.arithmetic (π.model c) j) x
  degree : Module.finrank (d.arithmetic (π.model c) j)
    (adjoin (d.arithmetic (π.model c) j) {x}) ≤ C
  poles : ∀ i, d.sliceDegree π j i x ≤ C * d.model.centres.family.H j ^
    Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params)

namespace SliceBound

variable {d} {π : Projector G p} {j B C : ℕ} {x y z : ℂ_[p]}

private theorem combine (hx : d.SliceBound π j B x) (hy : d.SliceBound π j C y)
    (hz : z = x + y ∨ z = x * y) : d.SliceBound π j (2 * B * C) z := by
  let L := d.arithmetic (π.model c) j
  have : FiniteDimensional L (adjoin L {x}) := adjoin.finiteDimensional hx.alg.isIntegral
  have : FiniteDimensional L (adjoin L {y}) := adjoin.finiteDimensional hy.alg.isIntegral
  have h : z ∈ adjoin L {x} ⊔ adjoin L {y} := by
    let M := adjoin L {x} ⊔ adjoin L {y}
    have h₁ : x ∈ M := (le_sup_left : adjoin L {x} ≤ M) (mem_adjoin_simple_self L x)
    have h₂ : y ∈ M := (le_sup_right : adjoin L {y} ≤ M) (mem_adjoin_simple_self L y)
    rcases hz with rfl | rfl
    · exact M.add_mem h₁ h₂
    · exact M.mul_mem h₁ h₂
  constructor
  · rcases hz with rfl | rfl
    · exact hx.alg.add hy.alg
    · exact hx.alg.mul hy.alg
  · refine (finrank_le_of_le_right (adjoin_simple_le_iff.mpr h)).trans
      ((finrank_sup_le _ _).trans ((Nat.mul_le_mul hx.degree hy.degree).trans ?_))
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · intro i
    refine (d.sliceDegree_add_mul_le π j i x y z hx.alg hy.alg hz).trans
      ((Nat.add_le_add (Nat.mul_le_mul hy.degree (hx.poles i))
        (Nat.mul_le_mul hx.degree (hy.poles i))).trans ?_)
    exact le_of_eq (by ring)

private theorem inv (hx : d.SliceBound π j B x) : d.SliceBound π j B x⁻¹ := by
  have he (E : Type) [Field E] [Algebra E ℂ_[p]] : adjoin E {x⁻¹} = adjoin E {x} := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self E x))
    · exact adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self E x⁻¹))
  refine ⟨hx.alg.inv, ?_, fun i => ?_⟩
  · rw [he]; exact hx.degree
  · let K := adjoin π.F (d.model.centres.base '' {i}ᶜ)
    let δ (E : IntermediateField K ℂ_[p]) :=
      Module.finrank E (adjoin E (d.arithmetic (π.model c) j : Set ℂ_[p]))
    exact (congrArg δ (he K)).le.trans (hx.poles i)

private theorem scalar (a : π.F) : d.SliceBound π j 1 (algebraMap π.F ℂ_[p] a) := by
  let L := d.arithmetic (π.model c) j
  refine ⟨(isAlgebraic_algebraMap a).tower_top L, ?_, fun i => ?_⟩
  · exact (finrank_adjoin_simple_eq_one_iff.mpr
      (mem_bot.mpr ⟨algebraMap π.F L a, IsScalarTower.algebraMap_apply π.F L ℂ_[p] a |>.symm⟩)).le
  · rw [d.sliceDegree_algebraic π j i _ ((isAlgebraic_algebraMap a).tower_top _)]
    exact Nat.zero_le _

end SliceBound

private theorem regular_slice_bound (π : Projector G p) (r : w.chart.R) :
    ∃ B : ℕ, ∀ (j : ℕ) (q : w.chart.R →ₐ[k] ℂ_[p]),
      (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) → d.SliceBound π j B (q r) := by
  have hr : r ∈ Algebra.adjoin k (c.s : Set w.chart.R) := by rw [c.gens]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨B, hb⟩ := d.generator_slice_bound π ⟨a, ha⟩
    refine ⟨B + 1, fun j q hq => ?_⟩
    rw [hq ⟨a, ha⟩]
    let L := d.arithmetic (π.model c) j
    let b : L := ⟨_, d.coord_mem (π.model c) j (.inl (.inl ⟨a, ha⟩))⟩
    refine ⟨isAlgebraic_algebraMap b, ?_, fun i =>
      (hb j i).trans (Nat.mul_le_mul_right _ (Nat.le_succ B))⟩
    have he : Module.finrank L (adjoin L {(b : ℂ_[p])}) = 1 :=
      finrank_adjoin_simple_eq_one_iff.mpr (mem_bot.mpr ⟨b, rfl⟩)
    exact he.le.trans (Nat.succ_pos B)
  | algebraMap a =>
    have ha : IsAlgebraic ℚ (algebraMap k ℂ_[p] a) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algebraMap
    refine ⟨(minpoly π.F (algebraMap k ℂ_[p] a)).natDegree, fun j q _ => ?_⟩
    rw [AlgHom.commutes]
    have hf := ha.tower_top π.F
    exact ⟨hf.tower_top _, simple_degree_le hf, fun i => by
      rw [d.sliceDegree_algebraic π j i _ (hf.tower_top _)]
      exact Nat.zero_le _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨B, hb⟩ := hx
    obtain ⟨C, hc⟩ := hy
    exact ⟨2 * B * C, fun j q h => (hb j q h).combine (hc j q h) (.inl (map_add q _ _))⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨B, hb⟩ := hx
    obtain ⟨C, hc⟩ := hy
    exact ⟨2 * B * C, fun j q h => (hb j q h).combine (hc j q h) (.inr (map_mul q _ _))⟩

private theorem linear_slice_bound (π : Projector G p) {ι : Type} (b r : ι → w.chart.R)
    (s : Finset ι) :
    ∃ B : ℕ, ∀ (j : ℕ) (q : w.chart.R →ₐ[k] ℂ_[p]),
      (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) →
      ∀ f : ι → π.F, d.SliceBound π j B (∑ a ∈ s, algebraMap π.F ℂ_[p] (f a) *
        (q (b a) / q (r a))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun j _ _ _ => ?_⟩
    rw [Finset.sum_empty, ← map_zero (algebraMap π.F ℂ_[p])]
    exact SliceBound.scalar _
  | @insert a s ha ih =>
    obtain ⟨B, hb⟩ := d.regular_slice_bound π (b a)
    obtain ⟨C, hc⟩ := d.regular_slice_bound π (r a)
    obtain ⟨D, hd⟩ := ih
    refine ⟨2 * (2 * 1 * (2 * B * C)) * D, fun j q hq f => ?_⟩
    rw [Finset.sum_insert ha, div_eq_mul_inv]
    have h := (hb j q hq).combine (hc j q hq).inv (.inr rfl)
    exact ((SliceBound.scalar (f a)).combine h (.inr rfl)).combine (hd j q hq f) (.inl rfl)

end

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, degree bound
for one fixed map in the prescribed affine patch. A principal neighborhood
gives fixed fractions, with a uniform bound for their linear span. -/
theorem projected_slice_bound (π : Projector G p) (v : LogBound.Projection.ring π.A ℂ_[p])
    (D : DegreeChart π) (hD : ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (π.point (w.chart.point ((completion k p).comp w.f)))) :
    ∃ B : ℕ, ∀ᶠ j in atTop, ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (d.projected (π.model c) j) ∧
      ∀ i, ∀ b ∈ d.tests π j i D g, b ≤ B * (d.model.centres.family.H j) ^
        Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params) := by
  obtain ⟨b, r, he⟩ := d.projected_formula π v D hD
  obtain ⟨B, hb⟩ := d.linear_slice_bound π b r Finset.univ
  refine ⟨B, ?_⟩
  filter_upwards [he] with j hj
  obtain ⟨q, g, hq, hg, ha⟩ := hj
  refine ⟨g, hg, fun i => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨f, rfl⟩ := Submodule.mem_span_finset'.mp hz
  have heq : g (∑ a : D.s, f a • a.val) =
      ∑ a : D.s, algebraMap π.F ℂ_[p] (f a) * (q (b a) / q (r a)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, ha]
  exact (congrArg (d.sliceDegree π j i) heq).le.trans ((hb j q hq f).poles i)

/-- Zero on all parameter curves forces descent to the algebraic constants. -/
private theorem constant_of_sum_zero (π : Projector G p) (j : ℕ)
    (q : Fin d.model.centres.m → d.graphFixed π j → ℕ)
    (x : d.graphFixed π j) (D : DegreeChart π) (g : D.C.R →ₐ[π.F] ℂ_[p])
    (hg : D.C.point g = x.val)
    (hq : ∀ i, IsGreatest (d.tests π j i D g) (q i x))
    (hz : ∑ i, q i x = 0) : Constant π x.val := by
  rw [← hg]
  apply AV.Chart.descend g D.gen
  intro r
  have hm : D.C.point g ∈ d.graphFixed π j := hg.symm ▸ x.property
  apply d.constant_of_sliceDegree_zero π j _ (d.fixed_chart_mem π j D g hm r)
  intro i
  have ht : d.sliceDegree π j i (g r) ∈ d.tests π j i D g :=
    ⟨r.val, Submodule.subset_span r.property, rfl⟩
  exact Nat.eq_zero_of_le_zero (((hq i).2 ht).trans
    ((Finset.single_le_sum (f := fun l => q l x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hz))

/-- Bound the square root of the sum using one fixed dyadic overhead. -/
private theorem sqrt_sum_le {r H N B a : ℕ} (f : Fin r → ℕ)
    (hf : ∀ i, f i ≤ B * H ^ N) (ha : r * B ≤ 2 ^ a) :
    Real.sqrt (∑ i, f i : ℕ) ≤ (2 : ℝ) ^ ((H.log2 + 1) * N + a) := by
  have h : ∑ i, f i ≤ 2 ^ ((H.log2 + 1) * N + a) := by
    calc
      _ ≤ ∑ _i : Fin r, B * H ^ N := Finset.sum_le_sum fun i _ => hf i
      _ = r * B * H ^ N := by simp [mul_assoc]
      _ ≤ 2 ^ a * (2 ^ (H.log2 + 1)) ^ N :=
        Nat.mul_le_mul ha (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_comm a]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h' : (↑(∑ i, f i) : ℝ) ≤ 2 ^ ((H.log2 + 1) * N + a) := by exact_mod_cast h
  exact h'.trans (le_self_pow₀ (one_le_pow₀ one_le_two) (by decide))

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, geometric
term. Sum the integral degrees on the parameter curves before taking
the square root. A nonconstant map has positive degree on some curve.
For a fixed endomorphism list only a constant exponent is added to
the subpower cost of the graph. -/
theorem geometric_weight (ci : ClassicalInputs) (π : Projector G p) :
    d.Weight π (fun _ => True) (Constant π) := by
  classical
  intro t v
  obtain ⟨V, cover, slices⟩ := d.slice_charts π
  choose D hD hbase using fun l => cover
    ((v l).val (π.point (w.chart.point ((completion k p).comp w.f))))
  choose B hb using fun l => d.projected_slice_bound π (v l) (D l) (hbase l)
  let C := ∑ l, B l
  let a := (d.model.centres.m * C).log2 + 1
  refine ⟨fun j => d.graphCost j + a, d.small_graphCost.add (d.smallIndex_const a), ?_⟩
  filter_upwards [eventually_all.mpr hb, π.model_descends d] with j hj hP
  choose q hq htest using slices j
  let Q : d.graphFixed π j → ℕ := fun x => ∑ i, q i x
  have hQ : Parallelogram Q := by
    intro x y
    unfold Q
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hq i x y
  have hz : ∀ x, Q x = 0 → Constant π x.val := by
    intro x hx
    obtain ⟨E, hE, g, hg⟩ := cover x.val
    exact d.constant_of_sum_zero π j q x E g hg (fun i => htest i E hE g x hg) hx
  refine ⟨separates Q hQ hz, fun l => ?_⟩
  let z := (v l).val (d.projected (π.model c) j)
  have hfix : z ∈ d.graphFixed π j := by
    obtain ⟨P, hP⟩ := hP
    intro σ
    dsimp only [z]
    rw [← hP]
    exact (LogBound.Projection.represented_commutes (v l).property σ.val _).trans
      (congrArg (v l).val (action_base _ _ P σ))
  obtain ⟨g, hg, hdeg⟩ := hj l
  change root Q z ≤ _
  rw [root_eq Q z hfix]
  apply sqrt_sum_le (fun i => q i ⟨z, hfix⟩) (B := C) _ Nat.lt_log2_self.le
  intro i
  have ht := htest i (D l) (hD l) g ⟨z, hfix⟩ hg
  exact (hdeg i _ ht.1).trans (Nat.mul_le_mul_right _
    (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)))

namespace HeightNorm

section Quadratic

variable {M : Type} [AddCommGroup M] {q : M → ℝ}
  (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)

include hq

private theorem at_zero : q 0 = 0 := by
  have e := hq 0 0
  simp only [add_zero, sub_zero] at e
  linarith

private theorem at_neg (x : M) : q (-x) = q x := by
  have e := hq 0 x
  rw [zero_add, zero_sub, at_zero hq] at e
  linarith

private theorem line_nat (x y : M) (m : ℕ) :
    q (m • x + y) = m ^ 2 * q x + m * (q (x + y) - q x - q y) + q y := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more m ih ih' =>
    have e := hq ((m + 1) • x + y) x
    rw [show (m + 1) • x + y + x = (m + 2) • x + y by
      rw [show m + 2 = m + 1 + 1 from rfl, succ_nsmul x (n := m + 1)]; abel,
      show (m + 1) • x + y - x = m • x + y by rw [succ_nsmul]; abel] at e
    rw [ih, ih'] at e
    push_cast at e ⊢
    linarith

private theorem line (x y : M) (m : ℤ) :
    q (m • x + y) = m ^ 2 * q x + m * (q (x + y) - q x - q y) + q y := by
  cases m with
  | ofNat n => simpa using line_nat hq x y n
  | negSucc n =>
    have e := hq y x
    have E := line_nat hq (-x) y (n + 1)
    rw [at_neg hq, add_comm (-x), ← sub_eq_add_neg,
      show q (y - x) = 2 * q y + 2 * q x - q (y + x) by linarith, add_comm y x] at E
    rw [negSucc_zsmul, ← smul_neg, E, Int.negSucc_eq]
    push_cast
    ring

private theorem scale (x : M) (m : ℤ) : q (m • x) = m ^ 2 * q x := by
  simpa [at_zero hq] using line hq x 0 m

private theorem sqrt_scale (x : M) (m : ℤ) :
    Real.sqrt (q (m • x)) = |(m : ℝ)| * Real.sqrt (q x) := by
  rw [scale hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

variable (h0 : ∀ x, 0 ≤ q x)

include h0

-- The integral quadratic polynomial is nonnegative, hence so is its real extension.
private theorem discrim_nonpos (x y : M) :
    (q (x + y) - q x - q y) ^ 2 ≤ 4 * q x * q y := by
  set a := q x
  set b := q (x + y) - q x - q y
  set c := q y
  have hz (m n : ℤ) : 0 ≤ m ^ 2 * a + m * n * b + n ^ 2 * c := by
    have e := h0 (m • x + n • y)
    rw [line hq, add_comm x, line hq y x, add_comm y x, scale hq] at e
    simp only [a, b, c]
    linarith
  have hr (r : ℝ) : 0 ≤ a * (r * r) + b * r + c := by
    refine isClosed_property (p := fun r : ℝ => 0 ≤ a * (r * r) + b * r + c)
      Rat.denseRange_cast (isClosed_le continuous_const (by fun_prop)) (fun r => ?_) r
    have hd : (0 : ℝ) < (r.den : ℝ) ^ 2 := by positivity
    have e := hz r.num r.den
    have hr : ((r : ℝ)) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
    rw [hr]
    have : a * (r.num / r.den * (r.num / r.den)) + b * (r.num / r.den) + c =
        ((r.num : ℝ) ^ 2 * a + r.num * (r.den : ℤ) * b + ((r.den : ℤ) : ℝ) ^ 2 * c) /
          (r.den : ℝ) ^ 2 := by
      field_simp
      push_cast
      ring
    rw [this]
    exact div_nonneg (by exact_mod_cast e) hd.le
  have := discrim_le_zero hr
  rw [discrim] at this
  linarith

private theorem sqrt_add_le (x y : M) :
    Real.sqrt (q (x + y)) ≤ Real.sqrt (q x) + Real.sqrt (q y) := by
  have hx := h0 x
  have hy := h0 y
  have he : q (x + y) - q x - q y ≤ 2 * Real.sqrt (q x) * Real.sqrt (q y) := by
    have hd := discrim_nonpos hq h0 x y
    calc q (x + y) - q x - q y ≤ |q (x + y) - q x - q y| := le_abs_self _
      _ = Real.sqrt ((q (x + y) - q x - q y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (4 * q x * q y) := Real.sqrt_le_sqrt hd
      _ = 2 * Real.sqrt (q x) * Real.sqrt (q y) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith

end Quadratic

/-- Points fixed by every element of the group. -/
def fixedSubgroup {Γ M : Type} [Group Γ] [AddCommGroup M] (ρ : Γ →* AddMonoid.End M) :
    AddSubgroup M where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  neg_mem' := by
    intro x hx g
    rw [map_neg, hx g]

variable {Γ M : Type} [Group Γ] [AddCommGroup M] {ρ : Γ →* AddMonoid.End M}

/-- A multiple of the square root of `q` on the fixed subgroup, extended by zero. -/
private def root (q : fixedSubgroup ρ → ℝ) (K : ℝ) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ fixedSubgroup ρ then K * Real.sqrt (q ⟨x, hx⟩) else 0

private theorem root_eq (q : fixedSubgroup ρ → ℝ) (K : ℝ) (x : M) (hx : x ∈ fixedSubgroup ρ) :
    root q K x = K * Real.sqrt (q ⟨x, hx⟩) := by
  classical
  exact dite_eq_left hx

private theorem root_of_notMem (q : fixedSubgroup ρ → ℝ) (K : ℝ) (x : M)
    (hx : x ∉ fixedSubgroup ρ) : root q K x = 0 := by
  classical
  exact dite_eq_right hx

/-- The seminorm attached to a nonnegative function with the parallelogram law. -/
private def separates (q : fixedSubgroup ρ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (h0 : ∀ x, 0 ≤ q x)
    {P Q : M → Prop} (hs : ∀ x : fixedSubgroup ρ, P x.val → K * Real.sqrt (q x) < 1 → Q x.val) :
    Separates ρ P Q where
  val := root q K
  zero := by
    rw [root_eq q K 0 (fixedSubgroup ρ).zero_mem]
    change K * Real.sqrt (q 0) = 0
    rw [at_zero hq, Real.sqrt_zero, mul_zero]
  nonneg x hx := by
    rw [root_eq q K x hx]
    positivity
  add x y hx hy := by
    rw [root_eq q K _ ((fixedSubgroup ρ).add_mem hx hy), root_eq q K x hx, root_eq q K y hy,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (sqrt_add_le hq h0 ⟨x, hx⟩ ⟨y, hy⟩) hK
  scale x hx m := by
    rw [root_eq q K _ ((fixedSubgroup ρ).zsmul_mem hx m), root_eq q K x hx]
    change K * Real.sqrt (q (m • ⟨x, hx⟩)) = _
    rw [sqrt_scale hq]
    ring
  short x hx hp h := by
    rw [root_eq q K x hx] at h
    exact hs ⟨x, hx⟩ hp h

end HeightNorm

open HeightNorm

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
/-- A fixed constant point is defined over the algebraic closure of the
target's field of definition in the fixed field. Present it in a chart
and use the fixed-field criterion on the coordinates. -/
theorem exists_point_of_fixed (π : Projector G p) (L : IntermediateField π.F ℂ_[p])
    {x : π.A.Point ℂ_[p]} (hx : ∀ g, action π.A L g x = x) (hc : Constant π x) :
    ∃ y : π.A.Point ↥(L ⊓ algebraicClosure π.F ℂ_[p]),
      π.A.map (L ⊓ algebraicClosure π.F ℂ_[p]).val y = x := by
  obtain ⟨y₀, rfl⟩ := hc
  obtain ⟨C, f, rfl⟩ := AV.exists_chart y₀
  let g := (algebraicClosure π.F ℂ_[p]).val.comp f
  rw [C.map_point] at hx ⊢
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := π.F) (A := C.R)
  refine Chart.descend g hs _ fun i => IntermediateField.mem_inf.mpr ⟨?_, (f i).property⟩
  apply (OAI.NumberTheory.Transcendence.Fields.fixed_iff_mem L (g i)).mp
  intro σ
  let τ := σ.restrictScalars π.F
  have ht : τ ∈ L.fixingSubgroup :=
    (L.mem_fixingSubgroup_iff τ).mpr fun z hz => σ.commutes ⟨z, hz⟩
  have he : π.A.map τ.toAlgHom (C.point g) = C.point g := hx ⟨τ, ht⟩
  rw [C.map_point] at he
  exact DFunLike.congr_fun (C.point_injective he) (i : C.R)

section Disjoint

variable {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω] {m n : ℕ}

/-- A polynomial relation in independent elements, with coefficients in a
linearly independent family of algebraic elements, is trivial. -/
private theorem eq_zero_of_sum_aeval_mul (K : IntermediateField K₀ Ω)
    [Algebra.IsAlgebraic K₀ K] {x : Fin m → Ω} (hx : AlgebraicIndependent K₀ x)
    {b : Fin n → K} (hb : LinearIndependent K₀ b) (P : Fin n → MvPolynomial (Fin m) K₀)
    (h : ∑ i, MvPolynomial.aeval x (P i) * (b i : Ω) = 0) (i : Fin n) : P i = 0 := by
  have hK : AlgebraicIndependent K x := hx.extendScalars K
  let Q : MvPolynomial (Fin m) K :=
    ∑ i, MvPolynomial.C (b i) * MvPolynomial.map (algebraMap K₀ K) (P i)
  have hQ : Q = 0 := by
    apply hK.eq_zero_of_aeval_eq_zero
    simp only [Q, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap]
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  ext μ
  have hc := congrArg (MvPolynomial.coeff μ) hQ
  simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hc
  refine Fintype.linearIndependent_iff.mp hb (fun i => MvPolynomial.coeff μ (P i)) ?_ i
  rw [show (0 : K) = MvPolynomial.coeff μ (0 : MvPolynomial (Fin m) K) by simp, ← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]

/-- An algebraic extension is linearly disjoint from a purely transcendental one. -/
private theorem linearIndependent_adjoin (K : IntermediateField K₀ Ω)
    [Algebra.IsAlgebraic K₀ K] {x : Fin m → Ω} (hx : AlgebraicIndependent K₀ x)
    {b : Fin n → K} (hb : LinearIndependent K₀ b) :
    LinearIndependent (IntermediateField.adjoin K₀ (Set.range x)) fun i => (b i : Ω) := by
  have hden (e : IntermediateField.adjoin K₀ (Set.range x)) :
      ∃ s : Ω, s ∈ Algebra.adjoin K₀ (Set.range x) ∧ s ≠ 0 ∧
        s * e ∈ Algebra.adjoin K₀ (Set.range x) := by
    obtain ⟨r, hr, s, hs, he⟩ := IntermediateField.mem_adjoin_iff_div.mp e.property
    by_cases h0 : s = 0
    · refine ⟨1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
      rw [he, h0, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨s, hs, h0, ?_⟩
      rw [he, mul_div_cancel₀ _ h0]
      exact hr
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose s hs hs0 hsg using fun i => hden (g i)
  have hD : ∏ i, s i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hs0 i
  have hDg (i) : (∏ i, s i) * g i ∈ Algebra.adjoin K₀ (Set.range x) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun j _ => hs j) (hsg i)
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at hDg
  choose P hP using hDg
  have hsum : ∑ i, MvPolynomial.aeval x (P i) * (b i : Ω) = 0 := by
    have := congrArg ((∏ i, s i) * ·) hg
    simp only [Finset.mul_sum, mul_zero, Algebra.smul_def] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP i, mul_assoc]
    rfl
  intro i
  have hi := hP i
  rw [eq_zero_of_sum_aeval_mul K hx hb P hsum i, map_zero] at hi
  exact Subtype.ext ((mul_eq_zero.mp hi.symm).resolve_left hD)

/-- The degree of an algebraic extension is at most the degree of any finite
extension of a purely transcendental extension which contains it. -/
private theorem finrank_le_of_subset (K : IntermediateField K₀ Ω)
    [Algebra.IsAlgebraic K₀ K] {x : Fin m → Ω} (hx : AlgebraicIndependent K₀ x)
    (M : IntermediateField (IntermediateField.adjoin K₀ (Set.range x)) Ω)
    [FiniteDimensional (IntermediateField.adjoin K₀ (Set.range x)) M]
    (hKM : (K : Set Ω) ⊆ M) :
    FiniteDimensional K₀ K ∧
      Module.finrank K₀ K ≤ Module.finrank (IntermediateField.adjoin K₀ (Set.range x)) M := by
  have hr : Module.rank K₀ K ≤ Module.finrank (IntermediateField.adjoin K₀ (Set.range x)) M := by
    apply rank_le
    intro s hs
    let b : Fin s.card → K := fun i => s.equivFin.symm i
    have hb : LinearIndependent K₀ b := hs.comp _ s.equivFin.symm.injective
    let b' : Fin s.card → M := fun i => ⟨b i, hKM (b i).property⟩
    have hl : LinearIndependent (IntermediateField.adjoin K₀ (Set.range x)) b' :=
      LinearIndependent.of_comp M.val.toLinearMap (linearIndependent_adjoin K hx hb)
    simpa using hl.fintype_card_le_finrank
  exact ⟨Module.rank_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0),
    Module.finrank_le_of_rank_le hr⟩

end Disjoint

/-- **Open.** Proposition 11.1 (`prop:kummer2`), the degree bound on the
field of constants needed for (11.2) `eq:qform6`. Write `E` for the field
generated by the independent parameters over the target's field `F` and `L`
for the arithmetic graph field. The algebraic closure `k_L` of `F` in `L` is
linearly disjoint from the regular extension `E/F` (Lang, *Algebra*, VIII §4).
Hence `[k_L : F] = [k_L E : E] ≤ [L : E]`. The latter is at most the degree of
the constants times `H ^ N` (`Centres.graph_degree`), and this product is at
most `2 ^ projectionCost`. -/
theorem finrank_constants_le (π : Projector G p) (j : ℕ) :
    FiniteDimensional π.F ↥(d.arithmetic (π.model c) j ⊓ algebraicClosure π.F ℂ_[p]) ∧
      Module.finrank π.F ↥(d.arithmetic (π.model c) j ⊓ algebraicClosure π.F ℂ_[p]) ≤
        2 ^ d.projectionCost (π.model c) j := by
  let π' := π.model c
  let s := d.model.centres
  let E := IntermediateField.adjoin π.F (Set.range s.base)
  let M₁ := IntermediateField.adjoin E (π'.constants : Set ℂ_[p])
  let M₂ := IntermediateField.adjoin E (Set.range (s.point j))
  have : FiniteDimensional π.F π'.constants := π'.finiteConstants
  have : Module.Free E M₁ := Module.Free.of_divisionRing E M₁
  have : Algebra.IsAlgebraic π.F π'.constants := Algebra.IsAlgebraic.of_finite π.F _
  have h₁ : Module.rank E M₁ ≤ Module.finrank π.F π'.constants := by
    rw [Module.finrank_eq_rank]
    exact IntermediateField.adjoin_rank_le_of_isAlgebraic_right E π'.constants
  have : FiniteDimensional E M₁ :=
    Module.rank_lt_aleph0_iff.mp (h₁.trans_lt Cardinal.natCast_lt_aleph0)
  have : FiniteDimensional E M₂ := s.graph_finite π.F j
  have h₂ : Module.finrank E M₂ ≤ 2 ^ d.graphCost j := by
    unfold graphCost
    rw [pow_mul]
    exact (s.graph_degree π.F j).trans
      (Nat.pow_le_pow_left (Nat.lt_log2_self (n := s.family.H j)).le _)
  have h₃ : Module.finrank π.F π'.constants ≤
      2 ^ ((Module.finrank π.F π'.constants).log2 + 1) := Nat.lt_log2_self.le
  have hM : Module.finrank E ↥(M₁ ⊔ M₂) ≤ 2 ^ d.projectionCost π' j := by
    refine (IntermediateField.finrank_sup_le M₁ M₂).trans ?_
    unfold projectionCost
    rw [add_assoc, pow_add, Nat.mul_comm (2 ^ d.graphCost j)]
    exact Nat.mul_le_mul ((Module.finrank_le_of_rank_le h₁).trans h₃) h₂
  have hL : d.arithmetic π' j ≤ (M₁ ⊔ M₂).restrictScalars π.F := by
    refine sup_le (fun z hz => ?_) (fun z hz => ?_)
    · exact (le_sup_left : M₁ ≤ M₁ ⊔ M₂) (IntermediateField.subset_adjoin E _ hz)
    · exact (le_sup_right : M₂ ≤ M₁ ⊔ M₂) hz
  have : Algebra.IsAlgebraic π.F ↥(d.arithmetic π' j ⊓ algebraicClosure π.F ℂ_[p]) :=
    ⟨fun z => IntermediateField.isAlgebraic_iff.mpr
      (mem_algebraicClosure_iff.mp (inf_le_right (a := d.arithmetic π' j) z.property))⟩
  obtain ⟨hf, hd⟩ := finrank_le_of_subset _ (s.independent π.F) (M₁ ⊔ M₂)
    fun z hz => hL (inf_le_left (b := algebraicClosure π.F ℂ_[p]) hz)
  exact ⟨hf, hd.trans hM⟩

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, specialization
at roots of unity. At each level take a place of `ℂ_[p]` over the specialization
of the independent parameters at roots of unity, with values in the algebraic
numbers (Chevalley's extension theorem). By the valuative criterion of properness
it gives a reduction homomorphism on all points, which fixes the constants. The
fixed endomorphisms are given by fixed formulas on fixed charts, so their values
at the projected point have height `O(H)` after reduction
(`exists_specialization`). -/
theorem specialization (π : Projector G p) {t : ℕ}
    (v : Fin t → LogBound.Projection.ring π.A ℂ_[p]) :
    ∃ (N : ℕ) (C : Fin N → AV.Chart π.A) (s : ∀ l, Finset (C l).R),
      (∀ l, Algebra.adjoin π.F (s l : Set (C l).R) = ⊤) ∧
      ∃ b : ℕ → ℕ, d.SmallIndex b ∧ ∀ᶠ j in atTop,
        ∃ σ : fixedSubgroup (action π.A (d.arithmetic (π.model c) j)) →+ π.A.Point ℂ_[p],
          (∀ x, Constant π (σ x)) ∧ (∀ x, Constant π x.val → σ x = x.val) ∧
          ∀ i (z : fixedSubgroup (action π.A (d.arithmetic (π.model c) j))),
            z.val = (v i).val (d.projected (π.model c) j) →
            ∃ (l : Fin N) (g : (C l).R →ₐ[π.F] ℂ_[p]), (C l).point g = σ z ∧
              (∀ r, IsAlgebraic ℚ (g r)) ∧
              OAI.NumberTheory.Transcendence.Arith.affineHeight (fun r : s l => g r) ≤
                2 ^ b j := by
  obtain ⟨N, C, s, hs, b, hb, h⟩ := d.exists_specialization π v
  refine ⟨N, C, s, hs, b, hb, ?_⟩
  filter_upwards [h] with j ⟨σ, hc, hid, hh⟩
  refine ⟨σ.comp (fixedSubgroup _).subtype, fun x => hc x, fun x hx => hid x hx,
    fun i z hz => ?_⟩
  obtain ⟨l, g, hg, ha, hl⟩ := hh i
  exact ⟨l, g, hg.trans (congrArg σ hz.symm), ha, hl⟩

set_option maxHeartbeats 400000 in
/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, arithmetic
term. Take the square root of the canonical height after specialization at
a lift of the low-height point. Normalize by Masser's lower bound for
nontorsion constants. A degree bound is needed only on the field of
constants. -/
theorem arithmetic_weight (ci : ClassicalInputs) (π : Projector G p) :
    d.Weight π (Constant π) Kummer.torsion := by
  classical
  intro t v
  obtain ⟨h, hh, c₀, hc₀, κ, hm⟩ := Standard.exists_isHeight_masser π.A
  obtain ⟨N, C, s, hs, b, hb, hspec⟩ := d.specialization π v
  choose B hB using fun l => hh.le_weil (C l) (s l) (hs l)
  obtain ⟨a₀, ha₀⟩ := pow_unbounded_of_one_lt (1 / c₀) (one_lt_two (α := ℝ))
  obtain ⟨a₁, ha₁⟩ := pow_unbounded_of_one_lt (2 * ∑ l, |B l|) (one_lt_two (α := ℝ))
  let e := d.projectionCost (π.model c)
  refine ⟨fun j => e j * κ + (a₀ + a₁) + b j,
    (((d.small_projectionCost _).mul_const κ).add (d.smallIndex_const _)).add hb, ?_⟩
  filter_upwards [hspec] with j ⟨σ, hσc, hσid, hσb⟩
  let q : fixedSubgroup (action π.A (d.arithmetic (π.model c) j)) → ℝ := fun x => h (σ x)
  have hqe : ∀ x, q x = h (σ x) := fun _ => rfl
  have hq0 : ∀ x, 0 ≤ q x := fun x => hh.nonneg _ (hσc x)
  have hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y := fun x y => by
    simp only [q, map_add, map_sub]
    exact hh.parallelogram _ _ (hσc x) (hσc y)
  let M : ℝ := 2 ^ (e j * κ + a₀)
  have hM : 1 ≤ M := one_le_pow₀ one_le_two
  have bound : ∀ (z : π.A.Point ℂ_[p])
      (hz : z ∈ fixedSubgroup (action π.A (d.arithmetic (π.model c) j))) (l : Fin N)
      (g : (C l).R →ₐ[π.F] ℂ_[p]), (C l).point g = σ ⟨z, hz⟩ →
        (∀ r, IsAlgebraic ℚ (g r)) →
        OAI.NumberTheory.Transcendence.Arith.affineHeight (fun r : s l => g r) ≤ 2 ^ b j →
      root q M z ≤ 2 ^ (e j * κ + (a₀ + a₁) + b j) := by
    intro z hz l g hg halg hht
    rw [root_eq q M z hz]
    have hBl : B l ≤ ∑ l, |B l| := (le_abs_self _).trans
      (Finset.single_le_sum (fun l _ => abs_nonneg (B l)) (Finset.mem_univ l))
    have hB0 : 0 ≤ ∑ l, |B l| := Finset.sum_nonneg fun l _ => abs_nonneg (B l)
    have hA := OAI.NumberTheory.Transcendence.Arith.affineHeight_nonneg
      (fun r : s l => g r)
    have hb1 : (1 : ℝ) ≤ 2 ^ b j := one_le_pow₀ one_le_two
    have h1 : q ⟨z, hz⟩ ≤ 2 ^ (a₁ + b j) := by
      rw [hqe, ← hg]
      calc h ((C l).point g) ≤ B l * (1 + _) := hB l g halg
        _ ≤ (∑ l, |B l|) * (1 + 2 ^ b j) :=
          mul_le_mul hBl (by linarith) (by linarith) hB0
        _ ≤ (∑ l, |B l|) * (2 * 2 ^ b j) :=
          mul_le_mul_of_nonneg_left (by linarith) hB0
        _ = (2 * ∑ l, |B l|) * 2 ^ b j := by ring
        _ ≤ 2 ^ a₁ * 2 ^ b j := mul_le_mul_of_nonneg_right ha₁.le (by positivity)
        _ = 2 ^ (a₁ + b j) := (pow_add _ _ _).symm
    have h2 : Real.sqrt (q ⟨z, hz⟩) ≤ 2 ^ (a₁ + b j) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, h1.trans ?_⟩
      exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero
    calc M * Real.sqrt (q ⟨z, hz⟩) ≤ M * 2 ^ (a₁ + b j) :=
          mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hM)
      _ = 2 ^ (e j * κ + (a₀ + a₁) + b j) := by
        simp only [M, ← pow_add]
        congr 1
        ring
  refine ⟨separates q (K := M) (by positivity) hq hq0 fun ⟨x, hx⟩ hc hlt => ?_, fun i => ?_⟩
  · -- A nontorsion constant has normalized height at least one.
    by_contra hnt
    obtain ⟨y, hy⟩ := exists_point_of_fixed π (d.arithmetic (π.model c) j) hx hc
    obtain ⟨hfin, hdeg⟩ := d.finrank_constants_le π j
    have hnt' : ¬IsOfFinAddOrder
        (π.A.map (d.arithmetic (π.model c) j ⊓ algebraicClosure π.F ℂ_[p]).val y) := by
      rw [hy, isOfFinAddOrder_iff_nsmul_eq_zero]
      exact hnt
    have hmas := hm _ y hnt'
    rw [hy] at hmas
    have hqx : q ⟨x, hx⟩ = h x := by
      rw [hqe, hσid ⟨x, hx⟩ hc]
    rw [hqx] at hlt
    have hx0 : 0 ≤ h x := hh.nonneg x hc
    have hD : (Module.finrank π.F
        ↥(d.arithmetic (π.model c) j ⊓ algebraicClosure π.F ℂ_[p]) : ℝ) ^ κ ≤
          2 ^ (e j * κ) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdeg) κ
    have h1 : 1 ≤ M * h x := by
      have hc' : 1 ≤ 2 ^ a₀ * c₀ := by
        rw [one_div, inv_lt_iff_one_lt_mul₀ hc₀] at ha₀
        linarith
      calc (1 : ℝ) ≤ 2 ^ a₀ * c₀ := hc'
        _ ≤ 2 ^ a₀ * (2 ^ (e j * κ) * h x) :=
          mul_le_mul_of_nonneg_left (hmas.trans
            (mul_le_mul_of_nonneg_right hD hx0)) (by positivity)
        _ = M * h x := by simp only [M, pow_add]; ring
    have hM0 : 0 ≤ M := zero_le_one.trans hM
    rcases le_total (h x) 1 with h' | h'
    · have hle : h x ≤ Real.sqrt (h x) := by
        calc h x = Real.sqrt (h x) * Real.sqrt (h x) := (Real.mul_self_sqrt hx0).symm
          _ ≤ Real.sqrt (h x) * 1 :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr h') (Real.sqrt_nonneg _)
          _ = Real.sqrt (h x) := mul_one _
      exact absurd (h1.trans (mul_le_mul_of_nonneg_left hle hM0)) (not_le.mpr hlt)
    · have hge : 1 ≤ Real.sqrt (h x) := Real.one_le_sqrt.mpr h'
      exact absurd (hM.trans (le_mul_of_one_le_right hM0 hge)) (not_le.mpr hlt)
  · -- The bound on the fixed list of endomorphisms.
    change root q M _ ≤ 2 ^ (e j * κ + (a₀ + a₁) + b j)
    obtain ⟨z, hz⟩ : ∃ z, (v i).val (d.projected (π.model c) j) = z := ⟨_, rfl⟩
    rw [hz]
    by_cases hx : z ∈ fixedSubgroup (action π.A (d.arithmetic (π.model c) j))
    · let w : fixedSubgroup (action π.A (d.arithmetic (π.model c) j)) := ⟨z, hx⟩
      have hw : w.val = (v i).val (d.projected (π.model c) j) := hz.symm
      have key := hσb i w
      obtain ⟨l, g, hg, halg, hht⟩ := key hw
      exact bound z hx l g hg halg hht
    · rw [root_of_notMem q M z hx]
      positivity

theorem heights (ci : ClassicalInputs) : d.Heights :=
  d.heights_of_each fun π => d.height_at_of_weights ci.logarithm.integral π
    (d.geometric_weight ci π) (d.arithmetic_weight ci π)

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
