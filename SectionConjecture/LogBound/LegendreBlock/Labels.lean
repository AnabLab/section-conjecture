import SectionConjecture.LogBound.LegendreBlock.Spread

/-!
# Labels of the sections at the zero fibre

Different coordinates cannot give the same moving puncture: the
coordinate derivations distinguish them. Thus the indicated labels
remain distinct in the ring of the spread.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Sections

noncomputable section

open PeriodFlags TorusCharts.GenericData MarkedCharts MvPolynomial
open scoped Classical

variable {F Ω K A J B : Type} [Field F] [CharZero F] [Field Ω] [CharZero Ω]
    [Field K] [Algebra K Ω] [CommRing A] [CommRing B] {h d r : ℕ} {S : FlagData F h}

theorem nonzero (S : FlagData F h) (p : Index h) : pole S p ≠ 0 := by
  intro hp
  have e := equation S p
  rw [hp, mul_zero] at e
  norm_num at e

theorem distinct (S : FlagData F h) : Function.Injective (pole S) := by
  intro p q he
  have eq := equation S p
  rw [he] at eq
  have H := sub_right_inj.mp (mul_right_cancel₀ (nonzero S q) (eq.trans (equation S q).symm))
  have δ := congrArg (S.δ p.1) H
  have hi : p.1 = q.1 := by
    by_contra hn
    simp [Derivation.leibniz, S.δ_y, hn] at δ
    norm_cast at δ
  simp [Derivation.leibniz, S.δ_y, hi] at δ
  exact Prod.ext hi (Fin.ext (by exact_mod_cast δ))

abbrev Tag (h : ℕ) := Option (Bool ⊕ Index h)

def value {D : Type} [CommRing D] (z : Index h → D) : Tag h → D
  | none => 0
  | some (.inl false) => 2
  | some (.inl true) => -2
  | some (.inr p) => z p

theorem map_value {D : Type} [CommRing D] (q : D →+* B) (z : Index h → D) (p : Tag h) :
    q (value z p) = value (q ∘ z) p := by
  rcases p with _|⟨(_|_)|p⟩ <;> simp only [value, map_zero, map_neg, map_ofNat, Function.comp_apply]

theorem value_injective (S : FlagData F h) : Function.Injective (value (pole S)) := by
  rintro (_|⟨(_|_)|i⟩) (_|⟨(_|_)|j⟩) he <;> try rfl
  all_goals norm_num [value] at he
  all_goals first
    | exact False.elim (nonzero S _ he)
    | exact False.elim (nonzero S _ he.symm)
    | exact False.elim ((avoids S _).2.1 he)
    | exact False.elim ((avoids S _).2.1 he.symm)
    | exact False.elim ((avoids S _).2.2 he)
    | exact False.elim ((avoids S _).2.2 he.symm)
    | rw [distinct S he]

variable {T : FrameData S d r} {σ : F →+* Ω} {xb : J → Ω}
    {ρ : A →+* K} {base : A →+* B}
    {e : B →+* markingField K (entries T σ xb)}
    {τ : Set (MvPolynomial (ListIndex h d r J (Index h)) A)}
    (v : Reading ρ (entries T σ xb) base e τ)
    (sub : lineTests (listed h d r J A) 1 ⊆ τ)

omit [CharZero Ω] in
theorem label_injective : Function.Injective (value (hole v)) := by
  intro p q he
  have he' := congrArg (Reading.ambient e) he
  rw [map_value, map_value, show Reading.ambient e ∘ hole v = σ ∘ pole S from
    funext (hole_eq v), ← map_value, ← map_value] at he'
  exact value_injective S (σ.injective he')

theorem label_range : Set.range (value (hole v)) = (line v sub).holes := by
  have H := holes v sub
  apply Set.Subset.antisymm
  · rintro _ ⟨(_|⟨(_|_)|p⟩), rfl⟩
    · exact H.cusp
    · exact H.pos
    · exact H.neg
    · exact hole_mem v sub p
  · intro b hb
    change b ∈ (listed h d r J A).image (eval₂Hom base v.coord) at hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    change z ∈ (sections h A).image (place h d r J A) at hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    simp only [sections, Finset.mem_insert] at hu
    rcases hu with rfl|rfl|rfl|hu
    · exact ⟨none, by rw [map_zero,map_zero]; rfl⟩
    · exact ⟨some (.inl false), by rw [map_ofNat,map_ofNat]; rfl⟩
    · exact ⟨some (.inl true), by rw [map_neg,map_neg,map_ofNat,map_ofNat]; rfl⟩
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨some (.inr p), by rw [place, rename_X, eval₂Hom_X']; rfl⟩

end
end SectionConjecture.LogBound.LegendreBlock.Sections
