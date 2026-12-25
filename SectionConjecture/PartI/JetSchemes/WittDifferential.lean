import SectionConjecture.PartI.JetSchemes.WittAddition
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.WittVector.Complete

/-! # Witt vectors modulo p and the divided differential -/

namespace SectionConjecture.LocalCover
noncomputable section
open TrivSqZeroExt

variable (p : ℕ) [Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] [CharP F p]

local notation "W₂" => TruncatedWittVector p 2

/-- The divided differential satisfies the Leibniz rule twisted by Frobenius. -/
theorem wittDiff_mul (d : Derivation k F F) (x y : W₂ F) :
    wittDiff p d (x * y) =
      x.coeff 0 ^ p * wittDiff p d y + y.coeff 0 ^ p * wittDiff p d x := by
  have hd (a : F) : d (a ^ p) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have h (a : F) : a ^ (p - 1) * a = a ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have hz : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
    simp only [← wittZero_apply p, map_mul]
  simp only [wittDiff, hz, truncatedWittVector_mul_coeff_one, CharP.cast_eq_zero, zero_mul,
    add_zero, map_add, Derivation.leibniz, hd, smul_eq_mul, mul_zero, zero_add, mul_pow]
  linear_combination
    y.coeff 0 ^ (p - 1) * d (y.coeff 0) * h (x.coeff 0) +
    x.coeff 0 ^ (p - 1) * d (x.coeff 0) * h (y.coeff 0)

/-- The Frobenius and its divided differential as a point over the dual numbers. -/
def wittDiffHom (d : Derivation k F F) : W₂ F →+* DualNumber F where
  toFun x := ⟨x.coeff 0 ^ p, wittDiff p d x⟩
  map_zero' := by
    apply TrivSqZeroExt.ext
    · simp [zero_pow (Fact.out : p.Prime).ne_zero]
    · simp [wittDiff]
  map_one' := by
    rw [← _root_.map_one (truncatedTeichmuller p F)]
    apply TrivSqZeroExt.ext
    · exact one_pow p
    · change (1 : F) ^ (p - 1) * d 1 + d 0 = 0
      simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change (x + y).coeff 0 ^ p = x.coeff 0 ^ p + y.coeff 0 ^ p
      rw [← wittZero_apply p, map_add, add_pow_char, wittZero_apply, wittZero_apply]
    · exact wittDiff_add p d x y
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change (x * y).coeff 0 ^ p = x.coeff 0 ^ p * y.coeff 0 ^ p
      rw [← wittZero_apply p, map_mul, mul_pow, wittZero_apply, wittZero_apply]
    · change wittDiff p d (x * y) = x.coeff 0 ^ p * wittDiff p d y + wittDiff p d x * y.coeff 0 ^ p
      rw [wittDiff_mul, mul_comm (wittDiff p d x)]

variable (R : Type) [CommRing R]

/-- Witt vectors of length two modulo p. -/
abbrev wittMod := (W₂ R) ⧸ Ideal.span {(p : W₂ R)}

/-- The quotient map on length-two Witt vectors. -/
def wittModMk : W₂ R →+* wittMod p R := Ideal.Quotient.mk _

/-- Each class has a Witt representative. -/
theorem wittModMk_surjective : Function.Surjective (wittModMk p R) :=
  Ideal.Quotient.mk_surjective

/-- The quotient kills p. -/
theorem wittModMk_p : wittModMk p R p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- First coordinate on Witt vectors modulo p. -/
def wittModRed [CharP R p] : wittMod p R →+* R :=
  Ideal.Quotient.lift _ (wittZero p R) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul])

/-- Reduction of a representative is its zeroth Witt coordinate. -/
theorem wittModRed_mk [CharP R p] (x : W₂ R) :
    wittModRed p R (wittModMk p R x) = x.coeff 0 :=
  wittZero_apply p x

/-- The divided differential descends modulo p. -/
def wittModDiffHom (d : Derivation k F F) : wittMod p F →+* DualNumber F :=
  Ideal.Quotient.lift _ (wittDiffHom p d) (by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, ← map_natCast (inlHom F F), CharP.cast_eq_zero, map_zero, zero_mul])

section Constants
variable [CharP k p] [PerfectField k]

/-- Over a perfect field each class is represented by a Teichmüller vector. -/
theorem wittModMk_eq_teich (x : W₂ k) :
    wittModMk p k x = wittModMk p k (truncatedTeichmuller p k (x.coeff 0)) := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p 2 k x
  have h : a - WittVector.teichmuller p (a.coeff 0) ∈ RingHom.ker WittVector.constantCoeff := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    rfl
  rw [WittVector.ker_constantCoeff] at h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp h
  have he := congrArg (fun z ↦ wittModMk p k (WittVector.truncate 2 z)) hb
  simp only [map_sub, map_mul, map_natCast, show (p : wittMod p k) = 0 by
    rw [← map_natCast (wittModMk p k), wittModMk_p], zero_mul, sub_eq_zero] at he
  exact he

end Constants

end
end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover
noncomputable section

variable (p : ℕ) [Fact p.Prime] {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

local notation "W₂" => TruncatedWittVector p 2

/-- Change the coefficient ring of Witt vectors modulo p. -/
def wittModMap (f : R →+* S) : wittMod p R →+* wittMod p S :=
  Ideal.Quotient.lift _ ((wittModMk p S).comp (truncatedWittMap p f))
    (by
      intro x hx
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_mul, RingHom.comp_apply, map_natCast (truncatedWittMap p f), wittModMk_p, zero_mul])

/-- Change of coefficients on a representative. -/
theorem wittModMap_mk (f : R →+* S) (x : W₂ R) :
    wittModMap p f (wittModMk p R x) = wittModMk p S (truncatedWittMap p f x) := rfl

/-- Change of coefficients respects composition. -/
theorem wittModMap_comp (f : R →+* S) (g : S →+* T) :
    (wittModMap p g).comp (wittModMap p f) = wittModMap p (g.comp f) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := wittModMk_surjective p R x
  rw [RingHom.comp_apply, wittModMap_mk, wittModMap_mk, wittModMap_mk]
  congr 1
  apply TruncatedWittVector.ext
  intro i
  simp only [truncatedWittMap_coeff, RingHom.comp_apply]

variable [CharP R p]

/-- Every element lifts to a Witt vector modulo p. -/
theorem wittModRed_surjective : Function.Surjective (wittModRed p R) :=
  fun x ↦ ⟨wittModMk p R (truncatedTeichmuller p R x), wittModRed_mk p R _⟩

/-- The first coordinate is natural in the coefficient ring. -/
theorem wittModRed_map [CharP S p] (f : R →+* S) :
    (wittModRed p S).comp (wittModMap p f) = f.comp (wittModRed p R) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := wittModMk_surjective p R x
  simp only [RingHom.comp_apply, wittModMap_mk, wittModRed_mk, truncatedWittMap_coeff]

variable (k : Type) [Field k] [CharP k p] [PerfectField k]

/-- Over a perfect field the first coordinate gives an isomorphism modulo p. -/
def wittModEquiv : wittMod p k ≃+* k :=
  RingEquiv.ofBijective (wittModRed p k) ⟨by
    intro x y he
    obtain ⟨x, rfl⟩ := wittModMk_surjective p k x
    obtain ⟨y, rfl⟩ := wittModMk_surjective p k y
    rw [wittModRed_mk, wittModRed_mk] at he
    rw [wittModMk_eq_teich p x, wittModMk_eq_teich p y, he], wittModRed_surjective p⟩

end
end SectionConjecture.LocalCover
