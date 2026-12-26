import Mathlib.GroupTheory.CosetCover
import SectionConjecture.Standard.HenselianPowerRoots
import SectionConjecture.Standard.PadicFiniteExtension

/-!
# Symbols on the units of a deeply ramified valued field

Let `V` be a valuation ring of a field `K` of characteristic `0` such that `|p| < 1`, the group
`Kˣ / Kˣᵖ` is finite and every value in `[|p|, 1)` is a `p`-th power in the value group.

* Every element of `V` is a `p`-th power modulo `p` (`exists_eq_pow_add_mul`), by B. H. Neumann's
  lemma on coverings by cosets (`frobenius_surjective_of_finiteIndex`). So the completion of `V`
  is like the valuation ring of a perfectoid field, but the rank of `V` is arbitrary here.
* Hence every unit is a `p`-th power times some `1 + p π z` with `z ∈ V`, where `|p| = |π| ^ p`
  (`exists_eq_pow_mul_one_add`).
* If `V` is henselian, every symbol on `Kˣ` with values in a group killed by `p` is trivial on the
  units (`symbol_eq_one_of_units`).

In the perfectoid case all symbols vanish because `K` has the Galois group of a field of
characteristic `p` (tilting). The argument here is elementary.
-/

open IsLocalRing
open scoped Pointwise

namespace SectionConjecture.Standard

/-- Let `Q` be a local ring of characteristic `p` with finitely many classes of units modulo `p`-th
powers, in which every nonunit is a unit times the `p`-th power of a nonunit. Then every element
of `Q` is a `p`-th power.

By B. H. Neumann's lemma the subring `Q ^ p` has finite index in `Q`, since `Q` is covered by
finitely many translates of the `u Q ^ p`. So it contains an ideal `I` of finite index. A nonunit
is a unit times `y ^ (p ^ k)` with `y` a nonunit, for every `k`, so it lies in `I`; and the finite
field `Q / I`, if it is not zero, is perfect. -/
theorem frobenius_surjective_of_finiteIndex {p : ℕ} [Fact p.Prime] {Q : Type*} [CommRing Q]
    [IsLocalRing Q] [CharP Q p] [(powMonoidHom p : Qˣ →* Qˣ).range.FiniteIndex]
    (h : ∀ x : Q, ¬ IsUnit x → ∃ (u : Qˣ) (y : Q), ¬ IsUnit y ∧ x = u * y ^ p) :
    Function.Surjective (frobenius Q p) := by
  have hp : p.Prime := Fact.out
  let H : AddSubgroup Q := (frobenius Q p).range.toAddSubgroup
  have hH (x : Q) : x ∈ H ↔ ∃ y, y ^ p = x := Iff.rfl
  let P := (powMonoidHom p : Qˣ →* Qˣ).range
  let uH (u : Qˣ) : AddSubgroup Q := H.map (AddMonoidHom.mulLeft (u : Q))
  -- `Q` is covered by finitely many cosets
  have hfin : H.FiniteIndex := by
    have : Fintype (Qˣ ⧸ P) := Fintype.ofFinite _
    have hcov : ⋃ i ∈ (Finset.univ : Finset ((Qˣ ⧸ P) × Bool)),
        (if i.2 then (0 : Q) else -1) +ᵥ (uH i.1.out : Set Q) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      have key (v : Qˣ) : (v : Q) ∈ uH (v : Qˣ ⧸ P).out := by
        obtain ⟨⟨_, w, rfl⟩, hw⟩ := QuotientGroup.mk_out_eq_mul P v
        refine ⟨((w⁻¹ : Qˣ) : Q) ^ p, (hH _).2 ⟨_, rfl⟩, ?_⟩
        rw [hw]
        change ((v * w ^ p : Qˣ) : Q) * ((w⁻¹ : Qˣ) : Q) ^ p = v
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel_right]
      by_cases hx : IsUnit x
      · obtain ⟨v, rfl⟩ := hx
        refine Set.mem_iUnion₂.2 ⟨((v : Qˣ ⧸ P), true), Finset.mem_univ _, ?_⟩
        simpa using key v
      · obtain ⟨v, hv⟩ : IsUnit (1 + x) := by
          rcases isUnit_or_isUnit_of_add_one (a := 1 + x) (b := -x) (by ring) with h | h
          · exact h
          · exact absurd ((IsUnit.neg_iff x).1 h) hx
        refine Set.mem_iUnion₂.2 ⟨((v : Qˣ ⧸ P), false), Finset.mem_univ _, ?_⟩
        refine ⟨1 + x, hv ▸ key v, ?_⟩
        simp
    obtain ⟨⟨u, b⟩, -, hu⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hcov
    have hcomap : (uH u.out).comap (AddMonoidHom.mulLeft (u.out : Q)) = H :=
      AddSubgroup.comap_map_eq_self_of_injective (u.out.isUnit.mul_right_injective) H
    rw [← hcomap]
    infer_instance
  -- the largest ideal in `Q ^ p`
  let I : Ideal Q :=
    { carrier := {x | ∀ q, x * q ∈ H}
      add_mem' := fun hx hy q ↦ by rw [add_mul]; exact H.add_mem (hx q) (hy q)
      zero_mem' := fun q ↦ by rw [zero_mul]; exact H.zero_mem
      smul_mem' := fun c x hx q ↦ by
        rw [smul_eq_mul, mul_comm c, mul_assoc]; exact hx _ }
  have hI (x : Q) : x ∈ I ↔ ∀ q, x * q ∈ H := Iff.rfl
  have hIH {x : Q} (hx : x ∈ I) : x ∈ H := by simpa using hx 1
  have hHH {x y : Q} (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H := by
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩
  have : Finite (Q ⧸ I) := by
    have : Finite (Q ⧸ H) := inferInstance
    -- `x` acts on `Q / Q ^ p` if `x ∈ Q ^ p`
    let J : AddSubgroup Q := H ⊓ ⨅ q : Q ⧸ H, H.comap (AddMonoidHom.mulRight q.out)
    have h1 : (⨅ q : Q ⧸ H, H.comap (AddMonoidHom.mulRight q.out)).FiniteIndex :=
      AddSubgroup.finiteIndex_iInf fun q ↦ inferInstance
    have hJ : J.FiniteIndex := inferInstance
    have hJI : J ≤ Submodule.toAddSubgroup I := by
      rintro x ⟨hx, hx'⟩ q
      obtain ⟨⟨r, hr⟩, hr'⟩ := QuotientAddGroup.mk_out_eq_add H q
      have h1 : x * (q : Q ⧸ H).out ∈ H := (AddSubgroup.mem_iInf.1 hx') q
      rw [hr', mul_add] at h1
      exact (H.add_mem_cancel_right (hHH hx hr)).1 h1
    have : (Submodule.toAddSubgroup I).FiniteIndex := AddSubgroup.finiteIndex_of_le hJI
    exact (inferInstance : Finite (Q ⧸ Submodule.toAddSubgroup I))
  -- nonunits lie in `I`
  have hnon (x : Q) (hx : ¬ IsUnit x) : x ∈ I := by
    have hpow (k : ℕ) : ∀ x : Q, ¬ IsUnit x → ∃ (u : Qˣ) (y : Q), ¬ IsUnit y ∧
        x = u * y ^ (p ^ k) := by
      induction k with
      | zero => exact fun x hx ↦ ⟨1, x, hx, by simp⟩
      | succ k ih =>
        intro x hx
        obtain ⟨u, y, hy, rfl⟩ := ih x hx
        obtain ⟨v, z, hz, rfl⟩ := h y hy
        exact ⟨u * v ^ (p ^ k), z, hz, by push_cast; ring⟩
    obtain ⟨u, y, hy, rfl⟩ := hpow (Nat.card (Q ⧸ I)) x hx
    refine I.mul_mem_left _ ?_
    obtain ⟨i, j, hij, hy'⟩ : ∃ i j : Fin (Nat.card (Q ⧸ I) + 1), i < j ∧
        (Ideal.Quotient.mk I y) ^ (i : ℕ) = Ideal.Quotient.mk I y ^ (j : ℕ) := by
      have : Fintype (Q ⧸ I) := Fintype.ofFinite _
      obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (Nat.card (Q ⧸ I) + 1) ↦ Ideal.Quotient.mk I y ^ (i : ℕ))
        (by rw [Fintype.card_fin, Nat.card_eq_fintype_card]; omega)
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, he⟩
      · exact ⟨j, i, h, he.symm⟩
    have h1 : y ^ (i : ℕ) * (1 - y ^ ((j : ℕ) - i)) ∈ I := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (Fin.lt_def.1 hij).le,
        ← Ideal.Quotient.eq, map_pow, map_pow]
      exact hy'
    have hu : IsUnit (1 - y ^ ((j : ℕ) - i)) := by
      rcases isUnit_or_isUnit_of_add_one (a := 1 - y ^ ((j : ℕ) - i)) (b := y ^ ((j : ℕ) - i))
        (by ring) with h | h
      · exact h
      · exact absurd ((isUnit_pow_iff (Nat.sub_ne_zero_of_lt (Fin.lt_def.1 hij))).1 h) hy
    have h2 : y ^ (i : ℕ) ∈ I := (Ideal.mul_unit_mem_iff_mem I hu).1 h1
    refine I.pow_mem_of_pow_mem h2 ((Nat.lt_succ_iff.1 i.2).trans ?_)
    exact (Nat.lt_pow_self hp.one_lt).le
  intro x
  by_cases hI1 : (1 : Q) ∈ I
  · obtain ⟨y, hy⟩ := hIH (I.mul_mem_left x hI1)
    exact ⟨y, by simpa using hy⟩
  · have hmax : I = maximalIdeal Q := by
      refine le_antisymm (le_maximalIdeal fun h ↦ hI1 (h ▸ Submodule.mem_top)) fun x hx ↦ hnon x hx
    have : I.IsMaximal := hmax ▸ maximalIdeal.isMaximal Q
    let : Field (Q ⧸ I) := Ideal.Quotient.field I
    have : CharP (Q ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
      rw [← map_natCast (Ideal.Quotient.mk I), CharP.cast_eq_zero, map_zero])
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1
      (frobenius_inj (Q ⧸ I) p)) (Ideal.Quotient.mk I x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : x - y ^ p ∈ H := hIH (by rw [← Ideal.Quotient.eq, map_pow]; exact hy.symm)
    have h2 := H.add_mem h1 ((hH _).2 ⟨y, rfl⟩)
    rw [sub_add_cancel] at h2
    exact h2

/-- If the units of a local ring `R` have finitely many classes modulo `p`-th powers, so do those of
a nonzero quotient. -/
theorem finiteIndex_range_pow_of_surjective {R Q : Type*} [CommRing R] [IsLocalRing R] [CommRing Q]
    [Nontrivial Q] (f : R →+* Q) (hf : Function.Surjective f) (p : ℕ)
    [(powMonoidHom p : Rˣ →* Rˣ).range.FiniteIndex] :
    (powMonoidHom p : Qˣ →* Qˣ).range.FiniteIndex := by
  have hs := IsLocalRing.surjective_units_map_of_local_ringHom f hf
    (.of_surjective f hf)
  have h3 := Subgroup.finiteIndex_of_le (H := (powMonoidHom p : Rˣ →* Rˣ).range)
    (K := (powMonoidHom p : Qˣ →* Qˣ).range.comap (Units.map f.toMonoidHom)) (by
      rintro _ ⟨y, rfl⟩
      exact ⟨Units.map f.toMonoidHom y, (map_pow _ y p).symm⟩)
  exact ⟨by rw [← Subgroup.index_comap_of_surjective _ hs]; exact h3.index_ne_zero⟩

section Valued

variable {K : Type*} [Field K] {V : ValuationSubring K} {p : ℕ}

/-- If every value in `[|p|, 1)` is a `p`-th power and `Kˣ / Kˣᵖ` is finite, then every element of
`V` is a `p`-th power modulo `p`. -/
theorem exists_eq_pow_add_mul (hp : p.Prime) (hp0 : (p : K) ≠ 0) (hpV : V.valuation (p : K) < 1)
    [(powMonoidHom p : Kˣ →* Kˣ).range.FiniteIndex]
    (h : ∀ x : K, V.valuation (p : K) ≤ V.valuation x → V.valuation x < 1 →
      ∃ y : K, V.valuation x = V.valuation y ^ p) (a : V) : ∃ b c : V, a = b ^ p + p * c := by
  have := Fact.mk hp
  have hpu : ¬ IsUnit (p : V) := fun hu ↦ by
    have := (V.valuation_eq_one_iff _).1 hu
    exact hpV.ne (by simpa using this)
  let I : Ideal V := Ideal.span {(p : V)}
  have hI : I ≠ ⊤ := fun hI ↦ hpu (Ideal.span_singleton_eq_top.1 hI)
  have : Nontrivial (V ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (V ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hpI : ((p : ℕ) : V ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have : CharP (V ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 hpI
  have hlocal : IsLocalHom (Ideal.Quotient.mk I) :=
    .of_surjective _ Ideal.Quotient.mk_surjective
  -- finitely many classes of units
  have h1 : (powMonoidHom p : Vˣ →* Vˣ).range.FiniteIndex := by
    refine Subgroup.finiteIndex_of_le
      (H := (powMonoidHom p : Kˣ →* Kˣ).range.comap (Units.map V.subtype.toMonoidHom)) ?_
    rintro u ⟨y, hy⟩
    have hy' : (y : K) ^ p = (u : V) := congrArg Units.val hy
    have hyv : V.valuation (y : K) = 1 := by
      have h2 := (V.valuation_eq_one_iff _).1 u.isUnit
      rw [← hy', map_pow] at h2
      exact (pow_eq_one_iff.1 h2).resolve_right hp.ne_zero
    have hyV : (y : K) ∈ V := (V.valuation_le_one_iff _).1 hyv.le
    obtain ⟨w, hw⟩ := (V.valuation_eq_one_iff ⟨(y : K), hyV⟩).2 hyv
    refine ⟨w, Units.ext (Subtype.ext ?_)⟩
    change ((w : V) : K) ^ p = _
    rw [hw]
    exact hy'
  have h2 := finiteIndex_range_pow_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective p
  have hsurj := frobenius_surjective_of_finiteIndex (p := p) (Q := V ⧸ I) fun x hx ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx1 : V.valuation (x : K) < 1 := by
      refine lt_of_le_of_ne ((V.valuation_le_one_iff _).2 x.2) fun h3 ↦ hx ?_
      exact ((V.valuation_eq_one_iff x).2 h3).map _
    rcases le_or_gt (V.valuation (p : K)) (V.valuation (x : K)) with h3 | h3
    · obtain ⟨y, hy⟩ := h x h3 hx1
      have hx0 : V.valuation (x : K) ≠ 0 := (((Valuation.pos_iff _).2 hp0).trans_le h3).ne'
      have hy1 : V.valuation y < 1 := by
        rw [hy] at hx1
        exact (pow_lt_one_iff hp.ne_zero).1 hx1
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [hy, map_zero, zero_pow hp.ne_zero] at hx0
        exact hx0 rfl
      have hu : V.valuation ((x : K) / y ^ p) = 1 := by
        rw [map_div₀, map_pow, ← hy, div_self hx0]
      obtain ⟨u, hu'⟩ := (V.valuation_eq_one_iff
        ⟨(x : K) / y ^ p, (V.valuation_le_one_iff _).1 hu.le⟩).2 hu
      let y' : V := ⟨y, (V.valuation_le_one_iff _).1 hy1.le⟩
      refine ⟨Units.map (Ideal.Quotient.mk I).toMonoidHom u, Ideal.Quotient.mk I y',
        fun h4 ↦ ?_, ?_⟩
      · exact hy1.ne ((V.valuation_eq_one_iff y').1 (isUnit_of_map_unit _ _ h4))
      · have : x = u * y' ^ p := by
          refine Subtype.ext ?_
          rw [hu']
          exact (div_mul_cancel₀ _ (pow_ne_zero _ hy0)).symm
        conv_lhs => rw [this, map_mul, map_pow]
        rfl
    · refine ⟨1, 0, not_isUnit_zero, ?_⟩
      rw [zero_pow hp.ne_zero, mul_zero]
      refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ?_)
      refine ⟨⟨(x : K) / p, (V.valuation_le_one_iff _).1 ?_⟩, Subtype.ext ?_⟩
      · rw [map_div₀]
        exact div_le_one_of_le₀ h3.le zero_le
      · exact (mul_div_cancel₀ _ hp0).symm
  obtain ⟨b, hb⟩ := hsurj (Ideal.Quotient.mk I a)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h3 : a - b ^ p ∈ I := by rw [← Ideal.Quotient.eq, map_pow]; exact hb.symm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h3
  exact ⟨b, c, by rw [← hc]; ring⟩

/-- Under the same hypotheses, let `|p| = |π| ^ p`. Then every unit of `V` is, up to a `p`-th power,
of the form `1 + p π z` with `z ∈ V`. -/
theorem exists_eq_pow_mul_one_add (hp : p.Prime) (hp0 : (p : K) ≠ 0)
    (hpV : V.valuation (p : K) < 1) [(powMonoidHom p : Kˣ →* Kˣ).range.FiniteIndex]
    (h : ∀ x : K, V.valuation (p : K) ≤ V.valuation x → V.valuation x < 1 →
      ∃ y : K, V.valuation x = V.valuation y ^ p) :
    ∃ π ∈ maximalIdeal V, ∀ b : Vˣ, ∃ (c : Vˣ) (z : V), (b : V) = c ^ p * (1 + p * π * z) := by
  have hdec := exists_eq_pow_add_mul hp hp0 hpV h
  obtain ⟨π₀, hπ₀⟩ := h p le_rfl hpV
  have hπ1 : V.valuation π₀ < 1 := (pow_lt_one_iff hp.ne_zero).1 (hπ₀ ▸ hpV)
  have hπ0 : π₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hp.ne_zero, map_eq_zero] at hπ₀
    exact hp0 hπ₀
  let π : V := ⟨π₀, (V.valuation_le_one_iff _).1 hπ1.le⟩
  have hπm : π ∈ maximalIdeal V := (mem_maximalIdeal _).2 fun hu ↦
    hπ1.ne ((V.valuation_eq_one_iff π).1 hu)
  have hpm : (p : V) ∈ maximalIdeal V := (mem_maximalIdeal _).2 fun hu ↦
    hpV.ne (by simpa using (V.valuation_eq_one_iff _).1 hu)
  obtain ⟨u, hu⟩ : ∃ u : V, (p : V) = π ^ p * u := by
    refine ⟨⟨(p : K) / π₀ ^ p, (V.valuation_le_one_iff _).1 ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, map_pow, ← hπ₀, div_self ((_root_.map_ne_zero _).2 hp0)]
    · exact (mul_div_cancel₀ _ (pow_ne_zero _ hπ0)).symm
  have hunit {x : V} (hx : x ∈ maximalIdeal V) : IsUnit (1 + x) := by
    by_contra h1
    have h2 := sub_mem ((mem_maximalIdeal _).2 h1) hx
    rw [add_sub_cancel_right] at h2
    exact (mem_maximalIdeal _).1 h2 isUnit_one
  refine ⟨π, hπm, fun b ↦ ?_⟩
  -- first step: `b = c ^ p (1 + p z)`
  obtain ⟨c, d, hcd⟩ := hdec b
  have hc : IsUnit c := by
    by_contra h1
    refine (mem_maximalIdeal _).1 (?_ : (b : V) ∈ maximalIdeal V) b.isUnit
    rw [hcd]
    exact add_mem (Ideal.pow_mem_of_mem _ ((mem_maximalIdeal _).2 h1) _ hp.pos)
      (Ideal.mul_mem_right _ _ hpm)
  obtain ⟨c, rfl⟩ := hc
  -- second step
  obtain ⟨w, w', hw⟩ := hdec (u * (d * ((c⁻¹ ^ p : Vˣ) : V)))
  obtain ⟨r, hr⟩ := (Commute.all (1 : V) (π * w)).exists_add_pow_prime_eq hp
  obtain ⟨g, hg⟩ := hunit (Ideal.mul_mem_right w _ hπm)
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.succ_pred_prime hp).symm⟩
  refine ⟨c * g, (π ^ m * w' - w * r) * ((g⁻¹ ^ (m + 1) : Vˣ) : V), ?_⟩
  have hc1 : (c : V) ^ (m + 1) * ((c⁻¹ ^ (m + 1) : Vˣ) : V) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
      Units.val_one]
  have hg1 : (g : V) ^ (m + 1) * ((g⁻¹ ^ (m + 1) : Vˣ) : V) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
      Units.val_one]
  rw [← hg] at hr
  generalize ((c⁻¹ ^ (m + 1) : Vˣ) : V) = c' at *
  generalize ((g⁻¹ ^ (m + 1) : Vˣ) : V) = g' at *
  rw [hcd, Units.val_mul, mul_pow]
  generalize ((m + 1 : ℕ) : V) = P at *
  linear_combination -(c : V) ^ (m + 1) * P * π * (π ^ m * w' - w * r) * hg1 -
    (c : V) ^ (m + 1) * hr + (c : V) ^ (m + 1) * π ^ (m + 1) * hw + d * hu -
    d * π ^ (m + 1) * u * hc1

/-- **The units are isotropic.** Under the same hypotheses, let `V` be henselian. Then every
symbol with values in a group killed by `p`, that is, every bilinear map
`s : Kˣ × Kˣ → A` with `s (a, 1 - a) = 1`, is trivial on units of `V`.

For `x, y ∈ p π V` with `x ≠ 0` put `t = x (1 + y)` and `1 + w = (1 + t) / (1 + x)`, so
`w = x y / (1 + x) ∈ p² π² V` and `1 + w` is a `p`-th power by Hensel's lemma. The relations
`s (1 + t, -t) = 1` and `s (1 + x, -x) = 1` give `s (1 + x, 1 + y) = 1`. -/
theorem symbol_eq_one_of_units [HenselianLocalRing V] (hp : p.Prime) (hp0 : (p : K) ≠ 0)
    (hpV : V.valuation (p : K) < 1) [(powMonoidHom p : Kˣ →* Kˣ).range.FiniteIndex]
    (h : ∀ x : K, V.valuation (p : K) ≤ V.valuation x → V.valuation x < 1 →
      ∃ y : K, V.valuation x = V.valuation y ^ p) {A : Type*} [CommGroup A]
    (hA : ∀ a : A, a ^ p = 1) (s : Kˣ →* Kˣ →* A)
    (hs : ∀ a b : Kˣ, (a : K) + b = 1 → s a b = 1) (a b : Vˣ) :
    s (Units.map V.subtype.toMonoidHom a) (Units.map V.subtype.toMonoidHom b) = 1 := by
  obtain ⟨π, hπ, hdec⟩ := exists_eq_pow_mul_one_add hp hp0 hpV h
  have hpl (x y : Kˣ) : s (x ^ p) y = 1 := by
    rw [map_pow, MonoidHom.pow_apply, hA]
  obtain ⟨c, x, hx⟩ := hdec a
  obtain ⟨d, y, hy⟩ := hdec b
  let ι : Vˣ →* Kˣ := Units.map V.subtype.toMonoidHom
  obtain ⟨a', ha'⟩ : ∃ a' : Vˣ, (a' : V) = 1 + p * π * x :=
    isUnit_of_mul_isUnit_right (hx ▸ a.isUnit)
  obtain ⟨b', hb'⟩ : ∃ b' : Vˣ, (b' : V) = 1 + p * π * y :=
    isUnit_of_mul_isUnit_right (hy ▸ b.isUnit)
  have ha : a = c ^ p * a' := Units.ext (by rw [hx, ← ha']; push_cast; rfl)
  have hb : b = d ^ p * b' := Units.ext (by rw [hy, ← hb']; push_cast; rfl)
  change s (ι a) (ι b) = 1
  have hred : s (ι a) (ι b) = s (ι a') (ι b') := by
    simp only [ha, hb, map_mul, map_pow, MonoidHom.mul_apply, MonoidHom.pow_apply, hA, one_mul]
  rw [hred]
  by_cases hx0 : (p * π * x : V) = 0
  · rw [hx0, add_zero] at ha'
    rw [show a' = 1 from Units.ext ha', map_one, map_one, MonoidHom.one_apply]
  have hX0 : ((p * π * x : V) : K) ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
  let X : Kˣ := Units.mk0 ((p * π * x : V) : K) hX0
  -- `1 + w` is a `p`-th power
  obtain ⟨t, ht⟩ := exists_pow_eq_one_add_sq_mul (R := V) (ℓ := p) hp.two_le
    (c := π * (π * x * y * ((a'⁻¹ : Vˣ) : V))) (Ideal.mul_mem_right _ _ hπ)
  have hw : (a' : V) * t ^ p = 1 + p * π * x * b' := by
    have h1 : (a' : V) * ((a'⁻¹ : Vˣ) : V) = 1 := a'.mul_inv
    rw [ht, hb']
    linear_combination (p ^ 2 * π * π * x * y) * h1 + ha'
  have htu : IsUnit t := by
    have h1 : IsUnit (t ^ p) := by
      rw [ht]
      by_contra h1
      have h2 := sub_mem ((mem_maximalIdeal _).2 h1) (Ideal.mul_mem_left (maximalIdeal V)
        ((p : V) ^ 2) (Ideal.mul_mem_right (π * x * y * ((a'⁻¹ : Vˣ) : V)) _ hπ))
      rw [add_sub_cancel_right] at h2
      exact (mem_maximalIdeal _).1 h2 isUnit_one
    exact (isUnit_pow_iff hp.ne_zero).1 h1
  obtain ⟨t, rfl⟩ := htu
  have h1 : s (ι a') (-X) = 1 := hs _ _ (by
    change ((a' : V) : K) + -((p * π * x : V) : K) = 1
    rw [ha']
    push_cast
    ring)
  have h2 : s (ι a' * ι t ^ p) (-X * ι b') = 1 := hs _ _ (by
    change ((a' : V) : K) * ((t : V) : K) ^ p + -((p * π * x : V) : K) * ((b' : V) : K) = 1
    have := congrArg Subtype.val hw
    push_cast at this ⊢
    rw [this]
    ring)
  rw [map_mul s, MonoidHom.mul_apply, hpl, mul_one, map_mul, h1, one_mul] at h2
  exact h2

end Valued

end SectionConjecture.Standard
