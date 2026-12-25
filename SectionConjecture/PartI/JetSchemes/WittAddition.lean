import SectionConjecture.PartI.JetPoints
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.WittVector.Identities

/-! # Addition and the divided differential of length-two Witt vectors

The second ghost identity can be divided by p over a polynomial ring over the integers.
Both formulas descend to characteristic p by evaluation.
-/

namespace SectionConjecture.LocalCover

noncomputable section

variable (p : ℕ) [Fact p.Prime] {k F : Type} [Field k] [Field F] [Algebra k F] [CharP F p]

local notation "W₂" => TruncatedWittVector p 2

/-- The divided differential `x₀ ^ (p - 1) dx₀ + dx₁` on length-two Witt vectors. -/
def wittDiff (d : Derivation k F F) (x : W₂ F) : F :=
  x.coeff 0 ^ (p - 1) * d (x.coeff 0) + d (x.coeff 1)

section Additivity

omit [CharP F p]

/-- Additivity of the second ghost component, written in coordinates. -/
private theorem witt_add_ghost {R : Type} [CommRing R] (a b : WittVector p R) :
    (p : R) * (a + b).coeff 1 + (a.coeff 0 + b.coeff 0) ^ p =
      ((p : R) * a.coeff 1 + a.coeff 0 ^ p) + ((p : R) * b.coeff 1 + b.coeff 0 ^ p) := by
  have h := map_add (WittVector.ghostComponent (p := p) 1 : WittVector p R →+* R) a b
  simp only [WittVector.ghostComponent_apply, wittPolynomial_one] at h
  simpa only [map_add, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X,
    WittVector.add_coeff_zero] using h

/-- Over a ring in which `p` is cancellable, differentiate the ghost identity and divide by `p`. -/
private theorem derivation_witt_add {R A : Type} [CommRing R] [CommRing A]
    [IsLeftCancelMulZero A] [Algebra R A] (hp : (p : A) ≠ 0) (D : Derivation R A A)
    (a b : WittVector p A) :
    (a.coeff 0 + b.coeff 0) ^ (p - 1) * (D (a.coeff 0) + D (b.coeff 0)) + D ((a + b).coeff 1) =
      (a.coeff 0 ^ (p - 1) * D (a.coeff 0) + D (a.coeff 1)) +
        (b.coeff 0 ^ (p - 1) * D (b.coeff 0) + D (b.coeff 1)) := by
  have h := congrArg (⇑D) (witt_add_ghost p a b)
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast,
    smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero] at h
  apply mul_left_cancel₀ hp
  linear_combination h

/-- The derivation `X i ↦ X (d i)` lifts `d` along the evaluation map `X i ↦ i`. -/
private theorem eval_mkDerivation {R : Type} [CommRing R] (φ₀ : R →+* F)
    (d : Derivation k F F) (h₀ : ∀ r, d (φ₀ r) = 0) (z : MvPolynomial F R) :
    MvPolynomial.eval₂Hom φ₀ id
        ((MvPolynomial.mkDerivation R fun i : F ↦ MvPolynomial.X (d i) :
          Derivation R (MvPolynomial F R) (MvPolynomial F R)) z) =
      d (MvPolynomial.eval₂Hom φ₀ id z) := by
  induction z using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.eval₂Hom_C, h₀]
  | add z w hz hw => simp only [map_add, hz, hw]
  | mul_X z i hz =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      MvPolynomial.mkDerivation_X, MvPolynomial.eval₂Hom_X', id_eq, hz]

private theorem wittDiff_truncate (d : Derivation k F F) (x : WittVector p F) :
    wittDiff p d (WittVector.truncate 2 x) =
      x.coeff 0 ^ (p - 1) * d (x.coeff 0) + d (x.coeff 1) := by
  have h₀ : (WittVector.truncate 2 x : W₂ F).coeff 0 = x.coeff 0 :=
    WittVector.coeff_truncate (n := 2) x 0
  have h₁ : (WittVector.truncate 2 x : W₂ F).coeff 1 = x.coeff 1 :=
    WittVector.coeff_truncate (n := 2) x 1
  rw [wittDiff, h₀, h₁]

/-- Additivity descends along a surjection from a ring in which `p` is cancellable. -/
private theorem wittDiff_add_of_lift {R A : Type} [CommRing R] [CommRing A]
    [IsLeftCancelMulZero A] [Algebra R A] (hp : (p : A) ≠ 0) (D : Derivation R A A)
    (φ : A →+* F) (hφ : Function.Surjective φ) (d : Derivation k F F)
    (h : ∀ z, φ (D z) = d (φ z)) (x y : W₂ F) :
    wittDiff p d (x + y) = wittDiff p d x + wittDiff p d y := by
  have hs : Function.Surjective (WittVector.map φ : WittVector p A → WittVector p F) :=
    WittVector.map_surjective φ hφ
  obtain ⟨u, rfl⟩ := WittVector.truncate_surjective p 2 F x
  obtain ⟨v, rfl⟩ := WittVector.truncate_surjective p 2 F y
  obtain ⟨a, rfl⟩ := hs u
  obtain ⟨b, rfl⟩ := hs v
  have h₁ : (WittVector.map φ a + WittVector.map φ b).coeff 1 = φ ((a + b).coeff 1) := by
    rw [← map_add, WittVector.map_coeff]
  have key := congrArg (⇑φ) (derivation_witt_add p hp D a b)
  simp only [map_add, map_mul, map_pow, h] at key
  rw [← map_add, wittDiff_truncate, wittDiff_truncate, wittDiff_truncate]
  simp only [WittVector.add_coeff_zero, h₁, WittVector.map_coeff, map_add]
  exact key

/-- The divided differential on length-two Witt vectors is additive. -/
theorem wittDiff_add (d : Derivation k F F) (x y : W₂ F) :
    wittDiff p d (x + y) = wittDiff p d x + wittDiff p d y := by
  have key (R : Type) [CommRing R] [IsDomain R] (hp : (p : R) ≠ 0) (φ₀ : R →+* F)
      (h₀ : ∀ r, d (φ₀ r) = 0) :
      wittDiff p d (x + y) = wittDiff p d x + wittDiff p d y := by
    have hp' : (p : MvPolynomial F R) ≠ 0 := by
      rw [← map_natCast (MvPolynomial.C : R →+* MvPolynomial F R) p]
      exact MvPolynomial.C_ne_zero.mpr hp
    exact wittDiff_add_of_lift p hp'
      (MvPolynomial.mkDerivation R fun i : F ↦ MvPolynomial.X (d i))
      (MvPolynomial.eval₂Hom φ₀ id)
      (fun i ↦ ⟨MvPolynomial.X i, MvPolynomial.eval₂Hom_X' φ₀ id i⟩)
      d (eval_mkDerivation φ₀ d h₀) x y
  exact key ℤ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) (Int.castRingHom F)
    fun n ↦ d.map_intCast n

end Additivity

end

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

noncomputable section

variable (p : ℕ) [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

local notation "W₂" => TruncatedWittVector p 2

/-- The second coordinate contributed by adding two Teichmüller representatives. -/
def wittCarry (a b : R) : R := (truncatedTeichmuller p R a + truncatedTeichmuller p R b).coeff 1

/-- Where `p` is cancellable: compare with the sum of Teichmüller lifts and divide by `p`. -/
private theorem coeff_one_add_aux {A : Type} [CommRing A] [IsLeftCancelMulZero A]
    (hp : (p : A) ≠ 0) (a b : WittVector p A) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 +
      (WittVector.teichmuller p (a.coeff 0) + WittVector.teichmuller p (b.coeff 0)).coeff 1 := by
  have h1 := witt_add_ghost p a b
  have h2 := witt_add_ghost p (WittVector.teichmuller p (a.coeff 0))
    (WittVector.teichmuller p (b.coeff 0))
  have ha : (WittVector.teichmuller p (a.coeff 0)).coeff 1 = 0 := rfl
  have hb : (WittVector.teichmuller p (b.coeff 0)).coeff 1 = 0 := rfl
  simp only [WittVector.teichmuller_coeff_zero, ha, hb] at h2
  apply mul_left_cancel₀ hp
  linear_combination h1 - h2

/-- The formula descends along a surjection from a ring in which `p` is cancellable. -/
private theorem coeff_one_add_of_lift {A : Type} [CommRing A] [IsLeftCancelMulZero A]
    (hp : (p : A) ≠ 0) (φ : A →+* R) (hφ : Function.Surjective φ) (u v : WittVector p R) :
    (u + v).coeff 1 = u.coeff 1 + v.coeff 1 +
      (WittVector.teichmuller p (u.coeff 0) + WittVector.teichmuller p (v.coeff 0)).coeff 1 := by
  have hs : Function.Surjective (WittVector.map φ : WittVector p A → WittVector p R) :=
    WittVector.map_surjective φ hφ
  obtain ⟨a, rfl⟩ := hs u
  obtain ⟨b, rfl⟩ := hs v
  have h1 : (WittVector.map φ a + WittVector.map φ b).coeff 1 = φ ((a + b).coeff 1) := by
    rw [← map_add, WittVector.map_coeff]
  have h2 : (WittVector.teichmuller p ((WittVector.map φ a).coeff 0) +
        WittVector.teichmuller p ((WittVector.map φ b).coeff 0)).coeff 1 =
      φ ((WittVector.teichmuller p (a.coeff 0) + WittVector.teichmuller p (b.coeff 0)).coeff 1) := by
    rw [WittVector.map_coeff, WittVector.map_coeff, ← WittVector.map_teichmuller,
      ← WittVector.map_teichmuller,
      ← map_add (WittVector.map φ : WittVector p A →+* WittVector p R), WittVector.map_coeff]
  rw [h1, h2, WittVector.map_coeff, WittVector.map_coeff, coeff_one_add_aux p hp a b,
    map_add, map_add]

private theorem coeff_one_add_witt (a b : WittVector p R) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 +
      (WittVector.teichmuller p (a.coeff 0) + WittVector.teichmuller p (b.coeff 0)).coeff 1 := by
  have hp : (p : MvPolynomial R ℤ) ≠ 0 := by
    rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial R ℤ) p]
    exact MvPolynomial.C_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  exact coeff_one_add_of_lift p hp (MvPolynomial.eval₂Hom (Int.castRingHom R) id)
    (fun r ↦ ⟨MvPolynomial.X r, MvPolynomial.eval₂Hom_X' _ id r⟩) a b

private theorem wittCarry_eq (r s : R) :
    wittCarry p r s = (WittVector.teichmuller p r + WittVector.teichmuller p s).coeff 1 := by
  have h := WittVector.coeff_truncate (n := 2)
    (WittVector.teichmuller p r + WittVector.teichmuller p s) 1
  rw [map_add] at h
  exact h

/-- The second coordinate of a sum, including the contribution from its first coordinates. -/
theorem coeff_one_add (x y : W₂ R) :
    (x+y).coeff 1 = x.coeff 1 + y.coeff 1 + wittCarry p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨a, rfl⟩ := WittVector.truncate_surjective p 2 R x
  obtain ⟨b, rfl⟩ := WittVector.truncate_surjective p 2 R y
  rw [← map_add, wittCarry_eq]
  simp only [WittVector.coeff_truncate]
  exact coeff_one_add_witt p a b

/-- The carry in Witt addition commutes with change of coefficients. -/
theorem map_wittCarry (f : R →+* S) (a b : R) :
    f (wittCarry p a b) = wittCarry p (f a) (f b) := by
  rw [wittCarry_eq, wittCarry_eq, ← WittVector.map_coeff, map_add, WittVector.map_teichmuller,
    WittVector.map_teichmuller]

private theorem wittCarry_zero_right (r : R) : wittCarry p r 0 = 0 := by
  have h : (WittVector.teichmuller p r).coeff 1 = 0 := rfl
  rw [wittCarry_eq, WittVector.teichmuller_zero, add_zero, h]

/-- In characteristic p, adding p times a vector adds a p-th power to the second coordinate. -/
theorem coeff_one_add_p_mul [CharP R p] (x y : W₂ R) :
    (x + (p : W₂ R) * y).coeff 1 = x.coeff 1 + y.coeff 0 ^ p := by
  have hp0 : (p : W₂ R).coeff 0 = 0 := by
    rw [← wittZero_apply, map_natCast, CharP.cast_eq_zero R p]
  have hp1 : (p : W₂ R).coeff 1 = 1 := by
    have h := WittVector.coeff_truncate (n := 2) (p : WittVector p R) 1
    rw [map_natCast] at h
    exact h.trans (WittVector.coeff_p_one p R)
  have h0 : ((p : W₂ R) * y).coeff 0 = 0 := by
    rw [← wittZero_apply, map_mul, map_natCast, CharP.cast_eq_zero R p, zero_mul]
  have h1 : ((p : W₂ R) * y).coeff 1 = y.coeff 0 ^ p := by
    rw [truncatedWittVector_mul_coeff_one, hp0, hp1, CharP.cast_eq_zero R p,
      zero_pow (Fact.out : p.Prime).ne_zero]
    ring
  rw [coeff_one_add, h0, h1, wittCarry_zero_right, add_zero]

end

end SectionConjecture.LocalCover
