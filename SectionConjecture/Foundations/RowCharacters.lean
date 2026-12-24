import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The character identity behind the isogeny relation (eq:splitisog)

Part of step B of the proof of Lemma 4.1 (`lem:splitgood`, #873, plan on #716),
splitlocal.tex l.157–173. Let `A` be a finite abelian group killed by `p^b` (in the draft
`A = L/p^b L`), and `W' ⊆ p^{b-1} A` a subgroup (the elements `p^{b-1} w`, `w ∈ W`). A *row* is
an additive map `χ : A → ℤ/p^b`. It is *selected* if it is nonzero on `W'`, i.e. if `χ mod p` is
nonzero on `W`. Let `R` be a set of representatives of the unit orbits `{u χ}` of the selected
rows. Write `[g]` for the image of `g ∈ A` under a monoid homomorphism `ρ` into a ring and
`|W'| E = |W'| − Σ_{w ∈ W'} [w]`. Then
`(Σ_{χ ∈ R} Σ_{g ∈ ker χ} [g]) · |W'| E = (|A| / p^b) · |W'| E`.

This is the draft's "Among characters selected by `E`, precisely the primitive powers of `χ` on
`L/p^bL` are trivial on this kernel, since orders less than `p^b` are excluded by `E`. They
contribute the order `p^{(c-1)b}` of the kernel. The lists partition the selected characters."
For `A = L/p^bL ≅ (ℤ/p^b)^c` the factor `|A| / p^b` is `p^{(c-1)b}`.

The proof is by Fourier analysis on `A`: an element of `ℤ[A]` vanishes if all complex characters
do (`eq_zero_of_forall_ev_eq_zero`). Every complex character of `A` is `ζ^{λ}` for a row `λ`
(`exists_row`). The character `ζ^λ` kills `ker χ` exactly when `λ` is a multiple of `χ`, and
it is nontrivial on `W'` exactly when `λ` is selected, which forces the multiple to be a unit.

* `IsSelected W' χ`, `IsOrbitReps W' R`: selected rows and sets of orbit representatives;
* `sum_ker_mul_projector`, `projector_mul_sum_ker`: the identity, in both orders.
-/

noncomputable section

namespace SectionConjecture.RowCharacters

open Finset

variable {A : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime] {b : ℕ}

/-! ### Rows -/

/-- A row `χ : A → ℤ/p^b` is **selected** by `W' ⊆ A` if it is nonzero on `W'`. For
`W' = p^{b-1} W` this says that `χ mod p` is nonzero on `W`. -/
def IsSelected (W' : AddSubgroup A) (χ : A →+ ZMod (p ^ b)) : Prop :=
  ∃ w ∈ W', χ w ≠ 0

/-- **`R` is a set of representatives of the unit orbits of the selected rows**: every row in `R`
is selected, every selected row is `u χ₀` for a unit `u` and some `χ₀ ∈ R`, and two rows of `R`
in one orbit are equal. -/
structure IsOrbitReps (W' : AddSubgroup A) (R : Finset (A →+ ZMod (p ^ b))) : Prop where
  selected : ∀ χ ∈ R, IsSelected W' χ
  exists_mem : ∀ χ : A →+ ZMod (p ^ b), IsSelected W' χ →
    ∃ χ₀ ∈ R, ∃ u : (ZMod (p ^ b))ˣ, ∀ a, χ a = u * χ₀ a
  eq_of_mem : ∀ χ₀ ∈ R, ∀ χ₁ ∈ R, ∀ u : (ZMod (p ^ b))ˣ, (∀ a, χ₁ a = u * χ₀ a) → χ₁ = χ₀

omit [AddCommGroup A] in
/-- An element `x` of `ℤ/p^b` with `p^{b-1} x ≠ 0` is a unit. -/
theorem isUnit_of_pow_mul_ne_zero (hb : 1 ≤ b) {x : ZMod (p ^ b)}
    (hx : (p : ZMod (p ^ b)) ^ (b - 1) * x ≠ 0) : IsUnit x := by
  have hp : p.Prime := Fact.out
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hb,
    Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rintro ⟨c, hc⟩
  apply hx
  rw [← ZMod.natCast_zmod_val x, hc, Nat.cast_mul, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hb, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- A selected row takes the value `1`. -/
theorem exists_eq_one (hb : 1 ≤ b) {W' : AddSubgroup A} (hW' : ∀ w ∈ W', ∃ a, w = p ^ (b - 1) • a)
    {χ : A →+ ZMod (p ^ b)} (hχ : IsSelected W' χ) : ∃ a₀, χ a₀ = 1 := by
  obtain ⟨w, hw, hχw⟩ := hχ
  obtain ⟨a, rfl⟩ := hW' w hw
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow] at hχw
  obtain ⟨u, hu⟩ := isUnit_of_pow_mul_ne_zero hb hχw
  refine ⟨(u⁻¹ : (ZMod (p ^ b))ˣ).val.val • a, ?_⟩
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, ← hu, Units.inv_mul]

/-- A row which vanishes on the kernel of a selected row `χ` is a multiple of `χ`. -/
theorem exists_eq_mul (hb : 1 ≤ b) {W' : AddSubgroup A} (hW' : ∀ w ∈ W', ∃ a, w = p ^ (b - 1) • a)
    {χ : A →+ ZMod (p ^ b)} (hχ : IsSelected W' χ) {l : A →+ ZMod (p ^ b)}
    (hl : ∀ g, χ g = 0 → l g = 0) : ∃ m : ZMod (p ^ b), ∀ a, l a = m * χ a := by
  obtain ⟨a₀, ha₀⟩ := exists_eq_one hb hW' hχ
  refine ⟨l a₀, fun a ↦ ?_⟩
  have h : χ (a - (χ a).val • a₀) = 0 := by
    rw [map_sub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, ha₀, mul_one, sub_self]
  have h' := hl _ h
  rw [map_sub, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, sub_eq_zero] at h'
  rw [h', mul_comm]

/-- If a multiple `m χ` is selected, then `m` is a unit. -/
theorem isUnit_of_isSelected_mul (hb : 1 ≤ b) {W' : AddSubgroup A}
    (hW' : ∀ w ∈ W', ∃ a, w = p ^ (b - 1) • a) {χ l : A →+ ZMod (p ^ b)} {m : ZMod (p ^ b)}
    (hl : ∀ a, l a = m * χ a) (hsel : IsSelected W' l) : IsUnit m := by
  obtain ⟨w, hw, hlw⟩ := hsel
  obtain ⟨a, rfl⟩ := hW' w hw
  apply isUnit_of_pow_mul_ne_zero hb
  intro h
  apply hlw
  rw [hl, map_nsmul, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, mul_comm m, h, zero_mul]

/-- **The kernel of a selected row has `|A| / p^b` elements**: a selected row is onto. -/
theorem card_ker_mul [Finite A] (hb : 1 ≤ b) {W' : AddSubgroup A}
    (hW' : ∀ w ∈ W', ∃ a, w = p ^ (b - 1) • a) {χ : A →+ ZMod (p ^ b)}
    (hχ : IsSelected W' χ) : Nat.card χ.ker * p ^ b = Nat.card A := by
  obtain ⟨a₀, ha₀⟩ := exists_eq_one hb hW' hχ
  have hsurj : Function.Surjective χ := fun x ↦
    ⟨x.val • a₀, by rw [map_nsmul, nsmul_eq_mul, ha₀, mul_one, ZMod.natCast_zmod_val]⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup χ.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective χ hsurj).toEquiv,
    Nat.card_zmod]

/-! ### Characters -/

variable (p b) in
/-- The complex character `a ↦ ζ^{l a}` of a row `l`, with `ζ = exp(2πi/p^b)`. -/
abbrev rowChar (l : A →+ ZMod (p ^ b)) : AddChar A ℂ :=
  ZMod.stdAddChar.compAddMonoidHom l

omit [AddCommGroup A] in
/-- `ζ = exp(2πi/p^b)` is a primitive `p^b`-th root of unity. -/
theorem isPrimitiveRoot_stdAddChar :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod (p ^ b))) (p ^ b) := by
  have h (l : ℕ) : ZMod.stdAddChar (1 : ZMod (p ^ b)) ^ l = ZMod.stdAddChar (l : ZMod (p ^ b)) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_one]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [h, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [h, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p ^ b))] at hl
    exact (ZMod.natCast_eq_zero_iff l (p ^ b)).mp (ZMod.injective_stdAddChar hl)

/-- **Every complex character of `A` comes from a row**, if `p^b` kills `A`. -/
theorem exists_row (hA : ∀ a : A, p ^ b • a = 0) (ψ : AddChar A ℂ) :
    ∃ l : A →+ ZMod (p ^ b), ψ = rowChar p b l := by
  have hex (a : A) : ∃ j : ZMod (p ^ b), ZMod.stdAddChar j = ψ a := by
    have h1 : ψ a ^ (p ^ b) = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, hA, AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := isPrimitiveRoot_stdAddChar.eq_pow_of_pow_eq_one h1
    exact ⟨i, by rw [← hi, ← AddChar.map_nsmul_eq_pow, nsmul_one]⟩
  choose f hf using hex
  let l : A →+ ZMod (p ^ b) :=
    { toFun := f
      map_zero' := ZMod.injective_stdAddChar (by
        rw [hf, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one])
      map_add' := fun x y ↦ ZMod.injective_stdAddChar (by
        rw [hf, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hf, hf]) }
  exact ⟨l, DFunLike.ext _ _ fun a ↦ (hf a).symm⟩

/-- `ζ^{l}` is trivial at `a` exactly when `l a = 0`. -/
theorem rowChar_eq_one_iff (l : A →+ ZMod (p ^ b)) (a : A) : rowChar p b l a = 1 ↔ l a = 0 := by
  rw [AddChar.compAddMonoidHom_apply, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p ^ b)),
    ZMod.injective_stdAddChar.eq_iff]

/-! ### Fourier analysis on the group ring -/

variable (A) in
/-- Evaluation of `ℤ[A]` at a complex character. -/
abbrev ev (ψ : AddChar A ℂ) : AddMonoidAlgebra ℤ A →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ A ψ.toMonoidHom

theorem ev_apply [Fintype A] (ψ : AddChar A ℂ) (x : AddMonoidAlgebra ℤ A) :
    ev A ψ x = ∑ a, (x.coeff a : ℂ) * ψ a := by
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype]
  · simp only [zsmul_eq_mul, AddChar.toMonoidHom_apply, toAdd_ofAdd]
  · intro a
    exact zero_smul _ _

/-- **Fourier inversion**: an element of `ℤ[A]` on which every complex character vanishes is
`0`. -/
theorem eq_zero_of_forall_ev_eq_zero [Finite A] {x : AddMonoidAlgebra ℤ A}
    (h : ∀ ψ : AddChar A ℂ, ev A ψ x = 0) : x = 0 := by
  classical
  cases nonempty_fintype A
  apply AddMonoidAlgebra.coeff_injective
  ext a₀
  have key : ∑ ψ : AddChar A ℂ, ψ (-a₀) * ev A ψ x = (Fintype.card A : ℂ) * x.coeff a₀ := by
    simp only [ev_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have (a : A) : ∑ ψ : AddChar A ℂ, ψ (-a₀) * ((x.coeff a : ℂ) * ψ a) =
        (x.coeff a : ℂ) * ∑ ψ : AddChar A ℂ, ψ (a + -a₀) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [AddChar.map_add_eq_mul]
      ring
    simp only [this, AddChar.sum_apply_eq_ite, add_neg_eq_zero, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp only [h, mul_zero, Finset.sum_const_zero] at key
  have hc : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have := (mul_eq_zero.mp key.symm).resolve_left hc
  simpa using this

open Classical in
variable (A) in
/-- `Σ_{x ∈ X} [x] ∈ ℤ[A]` for a subgroup `X` of the finite group `A`. -/
def gsum [Finite A] (X : AddSubgroup A) : AddMonoidAlgebra ℤ A :=
  haveI := Fintype.ofFinite A
  ∑ a ∈ univ.filter (· ∈ X), AddMonoidAlgebra.single a 1

open Classical in
/-- A character sums to `|X|` over a subgroup `X` on which it is trivial, and to `0` otherwise. -/
theorem ev_gsum [Finite A] (ψ : AddChar A ℂ) (X : AddSubgroup A) :
    ev A ψ (gsum A X) = if ∀ x ∈ X, ψ x = 1 then (Nat.card X : ℂ) else 0 := by
  let := Fintype.ofFinite A
  have hS : ev A ψ (gsum A X) = ∑ a ∈ univ.filter (· ∈ X), ψ a := by
    rw [gsum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [AddMonoidAlgebra.lift_single, one_smul, AddChar.toMonoidHom_apply, toAdd_ofAdd]
  rw [hS]
  split_ifs with htriv
  · rw [Finset.sum_congr rfl fun a ha ↦ htriv a (Finset.mem_filter.mp ha).2, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · push Not at htriv
    obtain ⟨x₀, hx₀, hψ⟩ := htriv
    refine eq_zero_of_mul_eq_self_left hψ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun a ↦ x₀ + a) (fun a ↦ -x₀ + a) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact X.add_mem hx₀ ha
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact X.add_mem (X.neg_mem hx₀) ha
    · intro a _
      exact neg_add_cancel_left x₀ a
    · intro a _
      exact add_neg_cancel_left x₀ a
    · intro a _
      rw [AddChar.map_add_eq_mul]

/-- **The identity in `ℤ[A]`**: `(Σ_{χ ∈ R} Σ_{ker χ} [g]) (|W'| − Σ_{W'} [w]) =
(|A| / p^b) (|W'| − Σ_{W'} [w])`. -/
theorem sum_gsum_ker_mul [Finite A] (hb : 1 ≤ b) (hA : ∀ a : A, p ^ b • a = 0)
    (W' : AddSubgroup A) (hW' : ∀ w ∈ W', ∃ a, w = p ^ (b - 1) • a)
    (R : Finset (A →+ ZMod (p ^ b))) (hR : IsOrbitReps W' R) :
    (∑ χ ∈ R, gsum A χ.ker) * ((Nat.card W' : AddMonoidAlgebra ℤ A) - gsum A W') =
      ((Nat.card A / p ^ b : ℕ) : AddMonoidAlgebra ℤ A) *
        ((Nat.card W' : AddMonoidAlgebra ℤ A) - gsum A W') := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_forall_ev_eq_zero
  intro ψ
  obtain ⟨l, rfl⟩ := exists_row hA ψ
  simp only [map_sub, map_mul, map_sum, map_natCast, ev_gsum, rowChar_eq_one_iff]
  by_cases hsel : IsSelected W' l
  · have hW : ¬ ∀ x ∈ W', l x = 0 := by
      obtain ⟨w, hw, hlw⟩ := hsel
      exact fun h ↦ hlw (h w hw)
    rw [ite_eq_right hW, sub_zero]
    obtain ⟨χ₀, hχ₀, u, hu⟩ := hR.exists_mem l hsel
    have hterm : ∀ χ ∈ R, (if ∀ x ∈ χ.ker, l x = 0 then (Nat.card χ.ker : ℂ) else 0) =
        if χ = χ₀ then ((Nat.card A / p ^ b : ℕ) : ℂ) else 0 := by
      intro χ hχ
      have hcard : Nat.card A / p ^ b = Nat.card χ.ker := by
        rw [← card_ker_mul hb hW' (hR.selected χ hχ),
          Nat.mul_div_cancel _ (pow_pos (Fact.out : p.Prime).pos b)]
      by_cases hχχ₀ : χ = χ₀
      · subst hχχ₀
        rw [ite_eq_left rfl, ite_eq_left, hcard]
        intro x hx
        rw [hu, AddMonoidHom.mem_ker.mp hx, mul_zero]
      · rw [ite_eq_right hχχ₀, ite_eq_right]
        intro hker
        obtain ⟨m, hm⟩ := exists_eq_mul hb hW' (hR.selected χ hχ)
          (l := l) fun g hg ↦ hker g (AddMonoidHom.mem_ker.mpr hg)
        obtain ⟨v, rfl⟩ := isUnit_of_isSelected_mul hb hW' hm hsel
        apply hχχ₀
        refine hR.eq_of_mem χ₀ hχ₀ χ hχ (v⁻¹ * u) fun a ↦ ?_
        rw [Units.val_mul, mul_assoc, ← hu, hm, ← mul_assoc, Units.inv_mul, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' R χ₀, ite_eq_left hχ₀, sub_self]
  · have hW : ∀ x ∈ W', l x = 0 := by
      intro x hx
      by_contra h
      exact hsel ⟨x, hx, h⟩
    rw [ite_eq_left hW, sub_self, mul_zero, mul_zero, sub_self]

/-! ### The identity for an action of `A` -/

section Action

variable {S : Type*} [Ring S] (ρ : Multiplicative A →* S)

theorem lift_gsum [Finite A] (X : AddSubgroup A) :
    AddMonoidAlgebra.lift ℤ S A ρ (gsum A X) = ∑ᶠ a ∈ (X : Set A), ρ (Multiplicative.ofAdd a) := by
  classical
  let := Fintype.ofFinite A
  rw [gsum, map_sum, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  refine Finset.sum_congr ?_ fun a _ ↦ ?_
  · ext a
    simp
  · rw [AddMonoidAlgebra.lift_single, one_smul]

/-- **The character identity of (eq:splitisog)**: for a set `R` of representatives of the unit
orbits of the rows `A → ℤ/p^b` which are nonzero on `W' ⊆ p^{b-1} A`,
`(Σ_{χ ∈ R} Σ_{g ∈ ker χ} [g]) · (|W'| − Σ_{w ∈ W'} [w]) = (|A| / p^b) · (|W'| − Σ_{w ∈ W'} [w])`
for every action `[·] = ρ` of `A` on a ring. -/
theorem sum_ker_mul_projector [Finite A] (hb : 1 ≤ b) (hA : ∀ a : A, p ^ b • a = 0)
    (W' : AddSubgroup A) (hW' : ∀ w ∈ W', ∃ a, w = p ^ (b - 1) • a)
    (R : Finset (A →+ ZMod (p ^ b))) (hR : IsOrbitReps W' R) :
    (∑ χ ∈ R, ∑ᶠ g ∈ (χ.ker : Set A), ρ (Multiplicative.ofAdd g)) *
        ((Nat.card W' : S) - ∑ᶠ w ∈ (W' : Set A), ρ (Multiplicative.ofAdd w)) =
      ((Nat.card A / p ^ b : ℕ) : S) *
        ((Nat.card W' : S) - ∑ᶠ w ∈ (W' : Set A), ρ (Multiplicative.ofAdd w)) := by
  have h := congrArg (AddMonoidAlgebra.lift ℤ S A ρ) (sum_gsum_ker_mul hb hA W' hW' R hR)
  simpa only [map_mul, map_sub, map_sum, map_natCast, lift_gsum] using h

/-- `sum_ker_mul_projector` with the factors in the other order: the image of `ℤ[A]` is
commutative. -/
theorem projector_mul_sum_ker [Finite A] (hb : 1 ≤ b) (hA : ∀ a : A, p ^ b • a = 0)
    (W' : AddSubgroup A) (hW' : ∀ w ∈ W', ∃ a, w = p ^ (b - 1) • a)
    (R : Finset (A →+ ZMod (p ^ b))) (hR : IsOrbitReps W' R) :
    ((Nat.card W' : S) - ∑ᶠ w ∈ (W' : Set A), ρ (Multiplicative.ofAdd w)) *
        (∑ χ ∈ R, ∑ᶠ g ∈ (χ.ker : Set A), ρ (Multiplicative.ofAdd g)) =
      ((Nat.card A / p ^ b : ℕ) : S) *
        ((Nat.card W' : S) - ∑ᶠ w ∈ (W' : Set A), ρ (Multiplicative.ofAdd w)) := by
  have h := congrArg (AddMonoidAlgebra.lift ℤ S A ρ)
    ((mul_comm _ _).trans (sum_gsum_ker_mul hb hA W' hW' R hR))
  simpa only [map_mul, map_sub, map_sum, map_natCast, lift_gsum] using h

end Action

end SectionConjecture.RowCharacters
