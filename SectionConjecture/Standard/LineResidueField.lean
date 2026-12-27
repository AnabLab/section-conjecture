import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Residue fields of valuations of a rational function field

Let `V` be a valuation ring of a field `Ω`, `C` an algebraically closed field in `Ω`, and `X ∈ Ω`.
The residues of the elements of `C(X) ∩ V` lie in the field generated over the residues of
`C ∩ V` by one element (`exists_residue_mem_closure`). This is the algebraically closed case of the
ruled residue theorem: J. Ohm, *The ruled residue theorem for simple transcendental extensions of
valued fields*, Proc. Amer. Math. Soc. 89 (1983), 16–18.

If some `α (X - β)` with `α, β ∈ C` lies in `V` and has a residue `ζ` that is not a residue of `C`,
then every `X - β'` is a constant times a unit whose residue is `1`, `-1` or `ζ - c`. Otherwise
every rational function of `X` is `c (X - β) ^ m` times a unit whose residue comes from `C`, and `c`
is an `m`-th power.
-/

namespace SectionConjecture.LineResidue

open IsLocalRing Polynomial

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)

/-- The elements of `V` whose residue lies in the subfield `S` of the residue field. -/
def lift (S : Subfield (ResidueField V)) : Subring Ω :=
  (S.toSubring.comap (residue V)).map V.subtype

variable {V} {S : Subfield (ResidueField V)}

/-- An element belongs to the lifted subring exactly when it lies in `V` and its residue is in
`S`. -/
theorem mem_lift {x : Ω} : x ∈ lift V S ↔ ∃ h : x ∈ V, residue V ⟨x, h⟩ ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

/-- The subring lifted from a residue subfield is contained in the valuation ring. -/
theorem mem_of_mem_lift {x : Ω} (h : x ∈ lift V S) : x ∈ V := (mem_lift.mp h).1

/-- Elements of the maximal ideal have residue `0`. -/
theorem mem_lift_of_lt {x : Ω} (h : V.valuation x < 1) : x ∈ lift V S := by
  refine mem_lift.mpr ⟨(V.valuation_le_one_iff x).mp h.le, ?_⟩
  rw [(residue_eq_zero_iff _).mpr ((V.valuation_lt_one_iff _).mpr h)]
  exact S.zero_mem

/-- The inverse of an element of value one with residue in `S` also has residue in `S`. -/
theorem inv_mem_lift {x : Ω} (h : x ∈ lift V S) (hx : V.valuation x = 1) : x⁻¹ ∈ lift V S := by
  obtain ⟨hV, hS⟩ := mem_lift.mp h
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hV' : x⁻¹ ∈ V := (V.valuation_le_one_iff _).mp (by simp [hx])
  refine mem_lift.mpr ⟨hV', ?_⟩
  have h1 : residue V ⟨x⁻¹, hV'⟩ * residue V ⟨x, hV⟩ = 1 := by
    rw [← map_mul, ← map_one (residue V)]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  rw [eq_inv_of_mul_eq_one_left h1]
  exact S.inv_mem hS

/-- The units of `V` whose residue lies in `S`, as a subgroup of `Ωˣ`. -/
def units (V : ValuationSubring Ω) (S : Subfield (ResidueField V)) : Subgroup Ωˣ where
  carrier := {x | (x : Ω) ∈ lift V S ∧ V.valuation (x : Ω) = 1}
  mul_mem' ha hb := ⟨by simpa using (lift V S).mul_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' h := ⟨by simpa using inv_mem_lift h.1 h.2, by simp [h.2]⟩

variable {C : Type*} [Field C] [Algebra C Ω]

/-- `x` is a constant times a power of `t` times a unit with residue in `S`. -/
def Monomial (C : Type*) [Field C] [Algebra C Ω] (V : ValuationSubring Ω)
    (S : Subfield (ResidueField V)) (t : Ωˣ) (x : Ωˣ) : Prop :=
  ∃ (c : Cˣ) (m : ℤ), ∃ u ∈ units V S, x = Units.map (algebraMap C Ω) c * t ^ m * u

/-- Products of constant multiples of powers of `t`, up to units with residue in `S`, have the
same form. -/
theorem Monomial.mul {t x y : Ωˣ} (hx : Monomial C V S t x) (hy : Monomial C V S t y) :
    Monomial C V S t (x * y) := by
  obtain ⟨c, m, u, hu, rfl⟩ := hx
  obtain ⟨d, n, w, hw, rfl⟩ := hy
  refine ⟨c * d, m + n, u * w, (units V S).mul_mem hu hw, ?_⟩
  rw [map_mul, zpow_add]
  ac_rfl

/-- Inverses preserve the form of a constant times a power of `t` times a unit with residue in
`S`. -/
theorem Monomial.inv {t x : Ωˣ} (hx : Monomial C V S t x) : Monomial C V S t x⁻¹ := by
  obtain ⟨c, m, u, hu, rfl⟩ := hx
  refine ⟨c⁻¹, -m, u⁻¹, (units V S).inv_mem hu, ?_⟩
  rw [map_inv, zpow_neg, mul_inv, mul_inv]

/-- A nonzero constant is a monomial of exponent zero in every parameter `t`. -/
theorem Monomial.const {t : Ωˣ} (c : Cˣ) : Monomial C V S t (Units.map (algebraMap C Ω) c) :=
  ⟨c, 0, 1, (units V S).one_mem, by simp⟩

/-- If all the factors `X - β` for `β` in a finite set are monomials in `t`, so is every nonzero
polynomial in `X` with roots in this set. -/
theorem Monomial.of_aeval [IsAlgClosed C] {t : Ωˣ} {X : Ω} (p : C[X]) (hp : aeval X p ≠ 0)
    (h : ∀ β ∈ p.roots, ∀ x : Ωˣ, (x : Ω) = X - algebraMap C Ω β → Monomial C V S t x)
    (x : Ωˣ) (hx : (x : Ω) = aeval X p) : Monomial C V S t x := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have key : ∀ s : Multiset C, (∀ β ∈ s, β ∈ p.roots) → ∀ y : Ωˣ,
      (y : Ω) = (s.map fun β => X - algebraMap C Ω β).prod → Monomial C V S t y := by
    intro s
    induction s using Multiset.induction with
    | empty =>
      intro _ y hy
      have : y = Units.map (algebraMap C Ω : C →* Ω) 1 := Units.ext (by simpa using hy)
      exact this ▸ .const 1
    | cons β s ih =>
      intro hs y hy
      rw [Multiset.map_cons, Multiset.prod_cons] at hy
      have h1 : X - algebraMap C Ω β ≠ 0 := left_ne_zero_of_mul (hy ▸ y.ne_zero)
      have h2 : (s.map fun β => X - algebraMap C Ω β).prod ≠ 0 :=
        right_ne_zero_of_mul (hy ▸ y.ne_zero)
      have : y = Units.mk0 _ h1 * Units.mk0 _ h2 := Units.ext hy
      rw [this]
      exact (h β (hs β (Multiset.mem_cons_self _ _)) _ rfl).mul
        (ih (fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)) _ rfl)
  have hfac : aeval X p =
      algebraMap C Ω p.leadingCoeff * (p.roots.map fun β => X - algebraMap C Ω β).prod := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    simp [map_multiset_prod, Multiset.map_map]
  rw [hfac] at hx
  have h2 : (p.roots.map fun β => X - algebraMap C Ω β).prod ≠ 0 :=
    right_ne_zero_of_mul (hx ▸ x.ne_zero)
  have : x = Units.map (algebraMap C Ω : C →* Ω) (Units.mk0 _ (leadingCoeff_ne_zero.mpr hp0)) *
      Units.mk0 _ h2 := Units.ext hx
  rw [this]
  exact (Monomial.const _).mul (key _ (fun _ h => h) _ rfl)

/-- A constant times a unit with residue in `S` that lies in `V` has residue in `S`. -/
theorem mem_lift_of_const_mul (hS : ∀ c : C, algebraMap C Ω c ∈ V → algebraMap C Ω c ∈ lift V S)
    {c : C} {u : Ωˣ} (hu : u ∈ units V S) (h : algebraMap C Ω c * u ∈ V) :
    algebraMap C Ω c * u ∈ lift V S := by
  refine (lift V S).mul_mem (hS c ?_) hu.1
  rw [← V.valuation_le_one_iff] at h ⊢
  rwa [map_mul, hu.2, mul_one] at h

/-- **The residue field of a rational function field over an algebraically closed field is
generated by one element.** The residues of `C(X) ∩ V` lie in `S(ζ)` for some `ζ`, where `S` is any
field that contains the residues of `C ∩ V`. -/
theorem exists_residue_mem_closure [IsAlgClosed C] (S : Subfield (ResidueField V))
    (hS : ∀ c : C, algebraMap C Ω c ∈ V → algebraMap C Ω c ∈ lift V S) (X : Ω) :
    ∃ ζ : ResidueField V, ∀ p q : C[X], aeval X p / aeval X q ∈ V →
      aeval X p / aeval X q ∈ lift V (Subfield.closure (S ∪ {ζ})) := by
  classical
  by_cases hA : ∃ α β : C, ∃ h : algebraMap C Ω α * (X - algebraMap C Ω β) ∈ V,
      residue V ⟨_, h⟩ ∉ S
  · obtain ⟨α, β, hz, hζ⟩ := hA
    set z := algebraMap C Ω α * (X - algebraMap C Ω β) with hzdef
    refine ⟨residue V ⟨z, hz⟩, fun p q hpq => ?_⟩
    set S' := Subfield.closure (S ∪ {residue V ⟨z, hz⟩}) with hS'
    have hSS' : S ≤ S' := fun x hx => Subfield.subset_closure (.inl hx)
    have hmono : lift V S ≤ lift V S' := fun x hx =>
      mem_lift.mpr ⟨(mem_lift.mp hx).1, hSS' (mem_lift.mp hx).2⟩
    have hz' : z ∈ lift V S' := mem_lift.mpr ⟨hz, Subfield.subset_closure (.inr rfl)⟩
    have hα : α ≠ 0 := by
      rintro rfl
      refine hζ ?_
      have : (⟨z, hz⟩ : V) = 0 := Subtype.ext (by simp [hzdef])
      rw [this, map_zero]
      exact S.zero_mem
    have hα' : algebraMap C Ω α ≠ 0 := by simpa using hα
    -- every linear factor is a constant times a unit
    have hlin (β' : C) (x : Ωˣ) (hx : (x : Ω) = X - algebraMap C Ω β') :
        Monomial C V S' 1 x := by
      set z₀ := α * (β' - β) with hz₀
      have hxz : (x : Ω) = algebraMap C Ω α⁻¹ * (z - algebraMap C Ω z₀) := by
        rw [hx, hzdef, hz₀]
        simp only [map_mul, map_sub, map_inv₀]
        field_simp
        ring
      by_cases h0 : algebraMap C Ω z₀ ∈ V
      · have hmem : z - algebraMap C Ω z₀ ∈ lift V S' :=
          (lift V S').sub_mem hz' (hmono (hS _ h0))
        have hne : V.valuation (z - algebraMap C Ω z₀) = 1 := by
          refine le_antisymm ((V.valuation_le_one_iff _).mpr (mem_of_mem_lift hmem)) ?_
          by_contra hlt
          have h1 := (residue_eq_zero_iff (⟨z, hz⟩ - ⟨_, h0⟩ : V)).mpr
            ((V.valuation_lt_one_iff _).mpr (not_le.mp hlt))
          rw [map_sub, sub_eq_zero] at h1
          exact hζ (h1 ▸ (mem_lift.mp (hS _ h0)).2)
        have hu0 : z - algebraMap C Ω z₀ ≠ 0 := by
          intro h
          simp [h] at hne
        refine ⟨Units.mk0 _ (inv_ne_zero hα), 0, Units.mk0 _ hu0, ⟨hmem, hne⟩, Units.ext ?_⟩
        simpa using hxz
      · have h0' : algebraMap C Ω z₀ ≠ 0 := fun h => h0 (h ▸ V.zero_mem)
        have hz₀0 : z₀ ≠ 0 := by simpa using h0'
        have hlt : 1 < V.valuation (algebraMap C Ω z₀) :=
          not_le.mp (mt (V.valuation_le_one_iff _).mp h0)
        have hsmall : V.valuation (z / algebraMap C Ω z₀) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hlt)]
          exact ((V.valuation_le_one_iff _).mpr hz).trans_lt hlt
        have hu : V.valuation (z / algebraMap C Ω z₀ - 1) = 1 := by
          rw [Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ hsmall]
        have hu0 : z / algebraMap C Ω z₀ - 1 ≠ 0 := by
          intro h
          simp [h] at hu
        refine ⟨Units.mk0 _ (mul_ne_zero (inv_ne_zero hα) hz₀0), 0, Units.mk0 _ hu0,
          ⟨(lift V S').sub_mem (mem_lift_of_lt hsmall) (lift V S').one_mem, hu⟩, Units.ext ?_⟩
        simp only [Units.val_mul, Units.coe_map, Units.val_mk0, zpow_zero, mul_one, map_mul,
          MonoidHom.coe_coe]
        rw [hxz]
        field_simp
    by_cases hp : aeval X p = 0
    · simp [hp]
    by_cases hq : aeval X q = 0
    · simp [hq]
    obtain ⟨c, m, u, hu, he⟩ :=
      (Monomial.of_aeval p hp (fun β _ => hlin β) (Units.mk0 _ hp) rfl).mul
        (Monomial.of_aeval q hq (fun β _ => hlin β) (Units.mk0 _ hq) rfl).inv
    have he' : aeval X p / aeval X q = algebraMap C Ω c * u := by
      simpa [div_eq_mul_inv] using congrArg Units.val he
    rw [he'] at hpq ⊢
    exact mem_lift_of_const_mul (fun c hc => hmono (hS c hc)) hu hpq
  · push Not at hA
    refine ⟨0, fun p q hpq => ?_⟩
    suffices h : aeval X p / aeval X q ∈ lift V S from
      mem_lift.mpr ⟨hpq, Subfield.subset_closure (.inl (mem_lift.mp h).2)⟩
    have hA' (α β : C) (h : algebraMap C Ω α * (X - algebraMap C Ω β) ∈ V) :
        algebraMap C Ω α * (X - algebraMap C Ω β) ∈ lift V S := mem_lift.mpr ⟨h, hA α β h⟩
    by_cases hp : aeval X p = 0
    · simp [hp]
    by_cases hq : aeval X q = 0
    · simp [hq]
    -- `X` is a constant
    by_cases hX : ∃ β, X = algebraMap C Ω β
    · obtain ⟨β, rfl⟩ := hX
      rw [aeval_algebraMap_apply, aeval_algebraMap_apply, ← map_div₀] at hpq ⊢
      exact hS _ hpq
    push Not at hX
    have hX' (β : C) : X - algebraMap C Ω β ≠ 0 := sub_ne_zero.mpr (hX β)
    -- the root closest to `X`
    let T : Finset C := insert 0 (p.roots + q.roots).toFinset
    obtain ⟨β, -, hβ⟩ := T.exists_min_image (fun β => V.valuation (X - algebraMap C Ω β))
      ⟨0, Finset.mem_insert_self _ _⟩
    have hlin (β' : C) (hβ' : β' ∈ T) (x : Ωˣ) (hx : (x : Ω) = X - algebraMap C Ω β') :
        Monomial C V S (Units.mk0 _ (hX' β)) x := by
      have hle := hβ β' hβ'
      by_cases hδ : β - β' = 0
      · refine ⟨1, 1, 1, (units V S).one_mem, Units.ext ?_⟩
        simp [hx, sub_eq_zero.mp hδ]
      have hδ' : algebraMap C Ω (β - β') ≠ 0 := (_root_.map_ne_zero _).mpr hδ
      have hsum : X - algebraMap C Ω β' = (X - algebraMap C Ω β) + algebraMap C Ω (β - β') := by
        rw [map_sub]
        ring
      by_cases h : V.valuation (X - algebraMap C Ω β) ≤ V.valuation (algebraMap C Ω (β - β'))
      · have h1 : algebraMap C Ω (β - β')⁻¹ * (X - algebraMap C Ω β) ∈ V := by
          rw [← V.valuation_le_one_iff, map_mul, map_inv₀, map_inv₀, inv_mul_eq_div]
          exact div_le_one_of_le₀ h zero_le
        have h2 := (lift V S).add_mem (hA' _ _ h1) (lift V S).one_mem
        have h3 : algebraMap C Ω (β - β')⁻¹ * (X - algebraMap C Ω β) + 1 =
            algebraMap C Ω (β - β')⁻¹ * (X - algebraMap C Ω β') := by
          rw [hsum, map_inv₀]
          field_simp
        rw [h3] at h2
        have hu : V.valuation (algebraMap C Ω (β - β')⁻¹ * (X - algebraMap C Ω β')) = 1 := by
          refine le_antisymm ((V.valuation_le_one_iff _).mpr (mem_of_mem_lift h2)) ?_
          by_contra hlt
          rw [not_le, map_mul, map_inv₀, map_inv₀, inv_mul_eq_div,
            div_lt_one₀ ((Valuation.pos_iff _).mpr hδ')] at hlt
          have h4 : V.valuation (algebraMap C Ω (β - β')) ≤
              V.valuation (X - algebraMap C Ω β') := by
            have : algebraMap C Ω (β - β') =
                (X - algebraMap C Ω β') - (X - algebraMap C Ω β) := by
              rw [map_sub]
              ring
            rw [this]
            exact (Valuation.map_sub _ _ _).trans (max_le le_rfl hle)
          exact absurd h4 (not_le.mpr hlt)
        have h5 : algebraMap C Ω (β - β')⁻¹ ≠ 0 :=
          (_root_.map_ne_zero _).mpr (inv_ne_zero hδ)
        refine ⟨Units.mk0 _ hδ, 0, Units.mk0 _ (mul_ne_zero h5 (hX' β')),
          ⟨h2, hu⟩, Units.ext ?_⟩
        simp only [Units.val_mul, Units.coe_map, Units.val_mk0, zpow_zero, mul_one,
          MonoidHom.coe_coe]
        rw [hx, map_inv₀, mul_inv_cancel_left₀ hδ']
      · have hsmall : V.valuation (algebraMap C Ω (β - β') / (X - algebraMap C Ω β)) < 1 := by
          rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr (hX' β))]
          exact not_le.mp h
        have hu := Valuation.map_one_add_of_lt _ hsmall
        have hu0 : 1 + algebraMap C Ω (β - β') / (X - algebraMap C Ω β) ≠ 0 := by
          intro h
          rw [h, map_zero] at hu
          exact zero_ne_one hu
        refine ⟨1, 1, Units.mk0 _ hu0,
          ⟨(lift V S).add_mem (lift V S).one_mem (mem_lift_of_lt hsmall), hu⟩, Units.ext ?_⟩
        simp only [map_one, one_mul, Units.val_mul, Units.val_mk0, zpow_one]
        rw [hx, hsum, mul_add, mul_one, mul_div_cancel₀ _ (hX' β)]
    have hT (r : C[X]) (hr : r = p ∨ r = q) (β' : C) (h : β' ∈ r.roots) : β' ∈ T := by
      refine Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr ?_))
      rcases hr with rfl | rfl
      exacts [.inl h, .inr h]
    obtain ⟨c, m, u, hu, he⟩ :=
      (Monomial.of_aeval p hp (fun β h => hlin β (hT p (.inl rfl) β h)) (Units.mk0 _ hp) rfl).mul
        (Monomial.of_aeval q hq (fun β h => hlin β (hT q (.inr rfl) β h)) (Units.mk0 _ hq) rfl).inv
    have he' : aeval X p / aeval X q =
        algebraMap C Ω c * (X - algebraMap C Ω β) ^ m * u := by
      simpa [div_eq_mul_inv] using congrArg Units.val he
    rw [he'] at hpq ⊢
    rcases ((V.valuation_le_one_iff _).mpr hpq).lt_or_eq with hlt | heq
    · exact mem_lift_of_lt hlt
    refine (lift V S).mul_mem ?_ hu.1
    rw [map_mul, hu.2, mul_one] at heq
    -- a unit `c (X - β) ^ n` with `n > 0` is a power of `γ (X - β)`
    have hpow (n : ℕ) (hn : n ≠ 0) (d : C)
        (h : V.valuation (algebraMap C Ω d * (X - algebraMap C Ω β) ^ n) = 1) :
        algebraMap C Ω d * (X - algebraMap C Ω β) ^ n ∈ lift V S := by
      obtain ⟨γ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.pos_of_ne_zero hn)
      rw [map_pow, ← mul_pow] at h ⊢
      refine (lift V S).pow_mem (hA' γ β ((V.valuation_le_one_iff _).mp ?_)) n
      rw [map_pow] at h
      exact (pow_le_one_iff hn).mp h.le
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [zpow_natCast] at heq ⊢
      rcases eq_or_ne n 0 with rfl | hn
      · rw [pow_zero, mul_one] at heq ⊢
        exact hS _ ((V.valuation_le_one_iff _).mp heq.le)
      · exact hpow n hn _ heq
    · rcases eq_or_ne n 0 with rfl | hn
      · simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at heq ⊢
        exact hS _ ((V.valuation_le_one_iff _).mp heq.le)
      · have hinv : algebraMap C Ω c * (X - algebraMap C Ω β) ^ (-(n : ℤ)) =
            (algebraMap C Ω (c⁻¹ : Cˣ) * (X - algebraMap C Ω β) ^ n)⁻¹ := by
          rw [zpow_neg, zpow_natCast, mul_inv, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
        rw [hinv, map_inv₀, inv_eq_one] at heq
        rw [hinv]
        exact inv_mem_lift (hpow n hn _ heq) heq

end SectionConjecture.LineResidue
