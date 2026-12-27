import SectionConjecture.LogBound.PeriodFlags.GenericFrame
import SectionConjecture.LogBound.TorusCharts.PolynomialLine

/-!
# The Legendre sections in the generic list

In the last summand of the list of the generic frame put the moving
punctures for every torus coordinate. These elements already belong
to the flag field. Keep the tests for any other generation witnesses
in the middle summand.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Sections

noncomputable section

open PeriodFlags TorusCharts.GenericData MarkedCharts MvPolynomial
open scoped Classical

variable {F Ω K A J : Type} [Field F] [CharZero F] [Field Ω] [Field K]
    [Algebra K Ω] [CommRing A] {h d r : ℕ} {S : FlagData F h}

abbrev Index (h : ℕ) := Fin h × Fin 3

def pole (S : FlagData F h) (p : Index h) : F :=
  2 / (2 - (p.2.val + 1 : ℕ) * S.y p.1)

/-- No nonzero integer multiple of a chart coordinate is constant. -/
theorem nonconstant (S : FlagData F h) (p : Index h) (m : ℤ) :
    (p.2.val + 1 : ℕ) * S.y p.1 ≠ (m : F) := by
  intro he
  have hm := congrArg (S.δ p.1) he
  simp [Derivation.leibniz, S.δ_y] at hm
  norm_cast at hm

theorem equation (S : FlagData F h) (p : Index h) :
    (2 - (p.2.val + 1 : ℕ) * S.y p.1) * pole S p = 2 := by
  have hn : (2 : F) ≠ (p.2.val + 1 : ℕ) * S.y p.1 := by
    simpa only [Int.cast_ofNat] using (nonconstant S p 2).symm
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr hn)

theorem avoids (S : FlagData F h) (p : Index h) :
    pole S p ≠ 1 ∧ pole S p ≠ 2 ∧ pole S p ≠ -2 := by
  have he := equation S p
  refine ⟨fun e => nonconstant S p 0 ?_, fun e => nonconstant S p 1 ?_,
    fun e => nonconstant S p 3 ?_⟩
  · rw [e] at he
    rw [Int.cast_zero]
    linear_combination -he
  · rw [e] at he
    rw [Int.cast_one]
    linear_combination -he / 2
  · rw [e] at he
    rw [Int.cast_ofNat]
    linear_combination he / 2

/-- Include the constant sections as polynomials, without new field generators. -/
def sections (h : ℕ) (A : Type) [CommRing A] : Finset (MvPolynomial (Index h) A) :=
  insert 0 (insert 2 (insert (-2) (Finset.univ.image X)))

def tests (h : ℕ) (A : Type) [CommRing A] := lineTests (sections h A) 1

theorem finite (h : ℕ) (A : Type) [CommRing A] : (tests h A).Finite :=
  lineTests_finite _ _

variable (T : FrameData S d r) (σ : F →+* Ω) (xb : J → Ω)

def entries := genericList T σ xb (σ ∘ pole S)

theorem algebraic (hσ : ∀ z, IsAlgebraic K (σ z)) (hb : ∀ j, IsAlgebraic K (xb j))
    (i : ListIndex h d r J (Index h)) : IsAlgebraic K (entries T σ xb i) :=
  genericList_isAlgebraic T σ hσ hb (fun _ => hσ _) i

def place (h d r : ℕ) (J A : Type) [CommRing A] :=
  rename (R := A) (Sum.inr ∘ Sum.inr : Index h → ListIndex h d r J (Index h))

def listed (h d r : ℕ) (J A : Type) [CommRing A] :=
  (sections h A).image (place h d r J A)

theorem included (tb : Set (MvPolynomial J A)) :
    lineTests (listed h d r J A) 1 ⊆ genericTests d r tb (tests h A) := by
  have hp := lineTests_image (place h d r J A).toRingHom (sections h A) 1
  rw [map_one] at hp
  exact fun _ hx => .inr (hp hx)

theorem clear [CharZero Ω] (ρ : A →+* K) : generic ρ (entries T σ xb) 1 ∉
    generic ρ (entries T σ xb) '' (listed h d r J A : Set _) := by
  rintro ⟨z, hz, he⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  simp only [sections, Finset.mem_insert] at hp
  rcases hp with rfl|rfl|rfl|hp
  · rw [map_zero, map_zero, map_one] at he
    exact zero_ne_one he
  · rw [map_ofNat, map_ofNat, map_one] at he
    norm_num at he
  · rw [map_neg, map_ofNat, map_neg, map_ofNat, map_one] at he
    norm_num at he
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hp
    rw [place, rename_X, generic, eval₂Hom_X', map_one] at he
    exact (avoids S p).1 (σ.injective (he.trans (map_one σ).symm))

end
end SectionConjecture.LogBound.LegendreBlock.Sections
