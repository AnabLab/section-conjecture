import Mathlib.FieldTheory.PurelyInseparable.Exponent
import TauCeti.FieldTheory.FunctionField.Frobenius
import SectionConjecture.Curves.FrobeniusTwist

/-!
# Purely inseparable extensions of function fields in one variable

Over perfect constants the least power of Frobenius that maps the top
field into the bottom field is already onto the bottom field. Thus these
extensions do not change the genus (Stichtenoth, *Algebraic Function
Fields and Codes*, §3.10).
-/

namespace SectionConjecture.Standard

open IntermediateField

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [PerfectField k]

/-- If a subfield contains the constants, a separating parameter and a fixed
power of Frobenius of every element, then it is the entire field. -/
private theorem surjective_of_separating_parameter (p n : ℕ) [ExpChar F p] [ExpChar k p]
    (φ : E →+* F) (hφ : ∀ x : F, x ^ p ^ n ∈ φ.fieldRange)
    (t : F) (ht : t ∈ φ.fieldRange) (hsep : Algebra.IsSeparable k⟮t⟯ F) :
    Function.Surjective φ := by
  have hk (x : k) : algebraMap k F x ∈ φ.fieldRange := by
    obtain ⟨y, rfl⟩ := (iterateFrobeniusEquiv k p n).surjective x
    rw [iterateFrobeniusEquiv_def, map_pow]
    exact hφ _
  let H : IntermediateField k F := φ.fieldRange.toIntermediateField hk
  have hle : k⟮t⟯ ≤ H := adjoin_simple_le_iff.mpr ht
  let : Algebra k⟮t⟯ H := (inclusion hle).toAlgebra
  have : IsScalarTower k⟮t⟯ H F := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsSeparable H F := Algebra.isSeparable_tower_top_of_isSeparable k⟮t⟯ H F
  have : IsPurelyInseparable H F := by
    refine (isPurelyInseparable_iff_pow_mem H p).mpr fun x ↦ ?_
    exact ⟨n, ⟨_, hφ x⟩, rfl⟩
  intro x
  obtain ⟨y, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable H F x
  exact RingHom.mem_fieldRange.mp y.2

variable [Algebra F E] [FiniteDimensional F E] [IsPurelyInseparable F E]

/-- A finite purely inseparable extension in one variable over a perfect field
is a Frobenius twist. Minimality of the exponent supplies a separating
parameter in the image of the iterated Frobenius. -/
theorem surjective_iterateFrobenius (hF : TauCeti.IsFunctionField k F)
    (p : ℕ) [ExpChar k p] [ExpChar F p] :
    Function.Surjective (IsPurelyInseparable.iterateFrobenius F E p le_rfl) := by
  let n := IsPurelyInseparable.exponent F E
  let φ := IsPurelyInseparable.iterateFrobenius F E p le_rfl
  have hm (x : F) : φ (algebraMap F E x) = x ^ p ^ n :=
    IsPurelyInseparable.iterateFrobenius_algebraMap E p le_rfl x
  by_cases hn : n = 0
  · exact fun x ↦ ⟨algebraMap F E x, (hm x).trans (by simp [hn])⟩
  rcases expChar_is_prime_or_one k p with hp | hp
  case inr => exact fun x ↦ ⟨algebraMap F E x, (hm x).trans (by simp [hp])⟩
  have : Fact p.Prime := ⟨hp⟩
  have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap F E).injective p
  obtain ⟨y, hy⟩ := IsPurelyInseparable.exponent_min' (K := F) (L := E) p
    (show n - 1 < n by omega)
  refine surjective_of_separating_parameter (k := k) p n φ
    (fun x ↦ RingHom.mem_fieldRange.mpr ⟨_, hm x⟩) (φ y)
    (RingHom.mem_fieldRange.mpr ⟨y, rfl⟩) (hF.isSeparable_adjoin_iff_D_ne_zero.mpr ?_)
  intro h
  obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp
    ((hF.D_eq_zero_iff_mem_fieldRange_frobenius p (φ y)).mp h)
  apply hy
  refine ⟨x, (frobenius E p).injective ?_⟩
  have he : algebraMap F E (φ y) = y ^ p ^ n :=
    IsPurelyInseparable.algebraMap_iterateFrobenius F p le_rfl y
  rw [frobenius_def, ← map_pow, ← frobenius_def, hx, he,
    frobenius_def, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]

/-- The genus is unchanged by a finite purely inseparable extension over
perfect constants (Stichtenoth, §3.10). -/
theorem genus_eq_of_isPurelyInseparable [Algebra k E] [IsScalarTower k F E]
    (hF : TauCeti.IsFunctionField k F) : TauCeti.genus k E = TauCeti.genus k F := by
  obtain ⟨p, _⟩ := ExpChar.exists k
  have : ExpChar F p := expChar_of_injective_algebraMap (algebraMap k F).injective p
  refine Curves.genus_eq_of_isFrobeniusTwist (p := p) (IsPurelyInseparable.exponent F E)
    (IsPurelyInseparable.exponent_def' F p) fun x ↦ ?_
  obtain ⟨y, rfl⟩ := surjective_iterateFrobenius (E := E) hF p x
  exact ⟨y, (IsPurelyInseparable.algebraMap_iterateFrobenius F p le_rfl y).symm⟩

end SectionConjecture.Standard
