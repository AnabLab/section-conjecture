import SectionConjecture.PartI.FreeCover

/-!
# Horizontal sections of Riemann–Roch spaces

For the descent argument of Corollary 9.4 (`cor:full`), use evaluation at
places over the natural numbers in the parameter line. The kernels of these
evaluations are stable under the coefficient derivations. A vector of minimal
evaluation support can be normalized to be horizontal. Induction on dimension
then gives a spanning set of horizontal functions.
-/
namespace SectionConjecture.FreeCoverRigidity

open WeilCurves.FunctionField

/-- The nonunits of a valuation subring are closed under addition. -/
theorem add_mem_nonunits {N : Type*} [Field N] (A : ValuationSubring N) {x y : N}
    (hx : x ∈ A.nonunits) (hy : y ∈ A.nonunits) : x + y ∈ A.nonunits :=
  add_mem hx hy

/-- The nonunits of a valuation subring are closed under negation. -/
theorem neg_mem_nonunits {N : Type*} [Field N] (A : ValuationSubring N) {x : N}
    (hx : x ∈ A.nonunits) : -x ∈ A.nonunits :=
  neg_mem hx

/-- Multiplication by an element of a valuation subring preserves its nonunits. -/
theorem mul_mem_nonunits {N : Type*} [Field N] (A : ValuationSubring N) {a x : N}
    (ha : a ∈ A) (hx : x ∈ A.nonunits) : a * x ∈ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  rw [map_mul]
  calc A.valuation a * A.valuation x ≤ 1 * A.valuation x :=
        mul_le_mul_of_nonneg_right ((A.valuation_le_one_iff a).mpr ha) zero_le
    _ = A.valuation x := one_mul _
    _ < 1 := hx

/-- Zero belongs to the nonunits of a valuation subring. -/
theorem zero_mem_nonunits' {N : Type*} [Field N] (A : ValuationSubring N) : (0 : N) ∈ A.nonunits :=
  A.nonunits.zero_mem

/-- A derivation preserving a place and killing an element `u` of positive order preserves the
maximal ideal (Corollary 9.4, `cor:full`). For the least `m` with `m * ord w ≥ ord u`,
applying the derivation to `w^m / u` gives `ord (D w) ≥ ord u − (m − 1) * ord w > 0`. -/
theorem ord_derivation_pos {K C N : Type*} [CommRing K] [Field C] [PerfectField C] [Field N]
    [CharZero N] [Algebra K N] [Algebra C N] [IsFunctionField C N]
    (P : WeilCurves.FunctionField.Place C N) (D : Derivation K N N)
    (hD : ∀ x ∈ P.1, D x ∈ P.1) {u : N} (hu0 : u ≠ 0)
    (hu : 0 < P.ord u) (hDu : D u = 0) {w : N} (hw : 0 < P.ord w) (hDw : D w ≠ 0) :
    0 < P.ord (D w) := by
  have hw0 : w ≠ 0 := (P.ord_pos_iff.mp hw).1
  have hex : ∃ m : ℕ, P.ord u ≤ m * P.ord w :=
    ⟨(P.ord u).toNat, by
      nlinarith [Int.self_le_toNat (P.ord u), Nat.cast_nonneg (α := ℤ) (P.ord u).toNat]⟩
  set m := Nat.find hex with hm_def
  have hm : P.ord u ≤ m * P.ord w := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm; simp at hm; omega
    · exact h0
  have hlt : ((m - 1 : ℕ) : ℤ) * P.ord w < P.ord u := by
    exact lt_of_not_ge (Nat.find_min hex (show m - 1 < m by omega))
  have hm0 : (m : N) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hord_m : P.ord (m : N) = 0 := P.ord_natCast m
  have hx : w ^ m * u⁻¹ ∈ P.1 := by
    refine P.mem_of_ord_nonneg ?_
    rw [P.ord_mul (pow_ne_zero _ hw0) (inv_ne_zero hu0), P.ord_pow, P.ord_inv]
    linarith
  have hDinv : D u⁻¹ = 0 := by simp [Derivation.leibniz_inv, hDu]
  have hDx := hD _ hx
  rw [Derivation.leibniz, hDinv, smul_zero, zero_add, Derivation.leibniz_pow] at hDx
  simp only [smul_eq_mul, nsmul_eq_mul] at hDx
  have hne' : (m : N) * (w ^ (m - 1) * D w) ≠ 0 :=
    mul_ne_zero hm0 (mul_ne_zero (pow_ne_zero _ hw0) hDw)
  rcases (P.mem_iff_ord_nonneg).mp hDx with h | h
  · exact absurd h (mul_ne_zero (inv_ne_zero hu0) hne')
  rw [P.ord_mul (inv_ne_zero hu0) hne', P.ord_mul hm0 (mul_ne_zero (pow_ne_zero _ hw0) hDw),
    P.ord_mul (pow_ne_zero _ hw0) hDw, P.ord_inv, P.ord_pow, hord_m] at h
  linarith

/-- A derivation preserving a place and killing a nonzero nonunit preserves its nonunits. -/
theorem derivation_mem_nonunits {K C N : Type*} [CommRing K] [Field C] [PerfectField C]
    [Field N] [CharZero N] [Algebra K N] [Algebra C N] [IsFunctionField C N]
    (P : WeilCurves.FunctionField.Place C N) (D : Derivation K N N)
    (hD : ∀ x ∈ P.1, D x ∈ P.1) {u : N} (hu : u ∈ P.1.nonunits)
    (hu0 : u ≠ 0) (hDu : D u = 0) {w : N} (hw : w ∈ P.1.nonunits) : D w ∈ P.1.nonunits := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [D.map_zero]
    exact zero_mem_nonunits' _
  rcases eq_or_ne (D w) 0 with h | h
  · rw [h]
    exact zero_mem_nonunits' _
  exact ((P.ord_pos_iff).mp (ord_derivation_pos P D hD hu0 ((P.ord_pos_iff).mpr ⟨hu0, hu⟩)
    hDu ((P.ord_pos_iff).mpr ⟨hw0, hw⟩) h)).2

/-- **Descent of a differential subspace** (Corollary 9.4, `cor:full`). If maps `D i` of a
finite-dimensional space `V` preserve the hyperplanes `ev j = 0`, send `ev j = 1` into
`ev j = 0`, and the `ev j` are jointly injective, then `V` is spanned by horizontal vectors.
A nonzero vector of minimal support, normalized to `ev j = 1`, is horizontal. The kernel of
that evaluation has smaller dimension and remains stable. -/
theorem top_le_span_horizontal {C V ι : Type*} [Field C] [AddCommGroup V] [Module C V]
    [FiniteDimensional C V] {m : ℕ} (D : ι → V → V) (ev : Fin m → V →ₗ[C] C)
    (hinj : ∀ x : V, (∀ j, ev j x = 0) → x = 0)
    (h0 : ∀ i j x, ev j x = 0 → ev j (D i x) = 0)
    (h1 : ∀ i j x, ev j x = 1 → ev j (D i x) = 0) :
    (⊤ : Submodule C V) ≤ Submodule.span C {x | ∀ i, D i x = 0} := by
  classical
  set H : Set V := {x | ∀ i, D i x = 0}
  let supp : V → Finset (Fin m) := fun x => Finset.univ.filter fun j => ev j x ≠ 0
  suffices key : ∀ n : ℕ, ∀ U : Submodule C V, (∀ i, ∀ x ∈ U, D i x ∈ U) →
      Module.finrank C U = n → U ≤ Submodule.span C H from
    key _ ⊤ (fun _ _ _ => Submodule.mem_top) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU hn
  by_cases hbot : U = ⊥
  · rw [hbot]
    exact bot_le
  have hex : ∃ s : ℕ, ∃ x ∈ U, x ≠ 0 ∧ (supp x).card = s := by
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨_, x, hxU, hx0, rfl⟩
  obtain ⟨x, hxU, hx0, hxs⟩ := Nat.find_spec hex
  have hmin : ∀ y ∈ U, y ≠ 0 → Nat.find hex ≤ (supp y).card := fun y hyU hy0 =>
    Nat.find_min' hex ⟨y, hyU, hy0, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, ev j x ≠ 0 := by
    by_contra! h
    exact hx0 (hinj x h)
  set x' := (ev j x)⁻¹ • x with hx'
  have hx'U : x' ∈ U := U.smul_mem _ hxU
  have hx'j : ev j x' = 1 := by rw [hx', map_smul, smul_eq_mul, inv_mul_cancel₀ hj]
  have hsupp' : ∀ l, ev l x' = 0 ↔ ev l x = 0 := fun l => by
    rw [hx', map_smul, smul_eq_mul, mul_eq_zero, inv_eq_zero]; simp [hj]
  have hx'H : x' ∈ H := by
    intro i
    by_contra hne
    have hsub : supp (D i x') ⊂ supp x := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨j, ?_, ?_⟩
      · intro l hl
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact fun hxl => hl (h0 i l x' ((hsupp' l).mpr hxl))
      · simp [supp, hj]
      · simp [supp, h1 i j x' hx'j]
    have h₁ := hmin _ (hU i x' hx'U) hne
    have h₂ := Finset.card_lt_card hsub
    omega
  let U' : Submodule C V := U ⊓ LinearMap.ker (ev j)
  have hU' : ∀ i, ∀ y ∈ U', D i y ∈ U' := fun i y hy =>
    ⟨hU i y hy.1, h0 i j y (LinearMap.mem_ker.mp hy.2)⟩
  have hlt : U' < U := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    have h' : x' ∈ U' := heq ▸ hx'U
    have h'' := LinearMap.mem_ker.mp h'.2
    rw [hx'j] at h''
    exact one_ne_zero h''
  have hrank : Module.finrank C U' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have ih' := ih _ hrank U' hU' rfl
  intro y hy
  have hdecomp : y = ev j y • x' + (y - ev j y • x') := by abel
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hx'H))
    (ih' ⟨U.sub_mem hy (U.smul_mem _ hx'U), ?_⟩)
  apply LinearMap.mem_ker.mpr
  rw [map_sub, map_smul, hx'j, smul_eq_mul, mul_one, sub_self]

/-- Over algebraically closed constants, the residue of an integral element comes from a constant. -/
theorem exists_sub_mem_nonunits {C N : Type*} [Field C] [IsAlgClosed C] [PerfectField C]
    [Field N] [Algebra C N] [IsFunctionField C N] (P : WeilCurves.FunctionField.Place C N) {x : N} (hx : x ∈ P.1) :
    ∃ c : C, x - algebraMap C N c ∈ P.1.nonunits := by
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C) (K := P.ResidueField)).2 (P.residue ⟨x, hx⟩)
  refine ⟨c, ?_⟩
  have hm : (⟨x, hx⟩ - P.baseHom c : P.1) ∈ IsLocalRing.maximalIdeal P.1 := by
    rw [← P.residue_eq_zero_iff, map_sub, ← hc, WeilCurves.FunctionField.Place.algebraMap_residueField, sub_self]
  exact (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal).mpr ⟨_, hm⟩

/-- Clearing the poles where `z` is integral by a polynomial in `z` (Corollary 9.4). -/
theorem exists_polynomial_mul_mem {C N : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    [Field N] [Algebra C N] [IsFunctionField C N] {z : N} (hz : Transcendental C z) (y : N) :
    ∃ p : Polynomial C, p ≠ 0 ∧ ∀ P : WeilCurves.FunctionField.Place C N, z ∈ P.1 → Polynomial.aeval z p * y ∈ P.1 := by
  classical
  choose! t ht using fun (P : WeilCurves.FunctionField.Place C N) (h : z ∈ P.1) => exists_sub_mem_nonunits P h
  have hne (c : C) : z - algebraMap C N c ≠ 0 := fun h =>
    hz (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap c)
  set S := (WeilCurves.FunctionField.Place.finite_setOf_ord_ne_zero (k := C) y).toFinset.filter fun P => z ∈ P.1
  refine ⟨∏ P ∈ S, (Polynomial.X - Polynomial.C (t P)) ^ (P.ord y).natAbs,
    Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _), ?_⟩
  intro Q hzQ
  simp only [map_prod, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have hrest : ∀ T : Finset (WeilCurves.FunctionField.Place C N),
      ∏ P ∈ T, (z - algebraMap C N (t P)) ^ (P.ord y).natAbs ∈ Q.1 := fun T =>
    prod_mem fun P _ => pow_mem (sub_mem hzQ (Q.algebraMap_mem _)) _
  by_cases hQ : Q ∈ S
  · rw [← Finset.mul_prod_erase S _ hQ, mul_right_comm]
    refine mul_mem ?_ (hrest _)
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have h1 : 1 ≤ Q.ord (z - algebraMap C N (t Q)) :=
      (Q.ord_pos_iff).mpr ⟨hne _, ht Q hzQ⟩
    refine Q.mem_of_ord_nonneg ?_
    rw [Q.ord_mul (pow_ne_zero _ (hne _)) hy0, Q.ord_pow, Int.natCast_natAbs]
    nlinarith [mul_nonneg (abs_nonneg (Q.ord y)) (sub_nonneg.mpr h1), neg_abs_le (Q.ord y)]
  · have hy : y ∈ Q.1 := by
      by_contra hyQ
      exact hQ (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        ((Q.ord_neg_iff).mpr hyQ).ne, hzQ⟩)
    exact mul_mem (hrest _) hy

/-- If the poles of an element are supported on the poles of a function, a multiple of
its polar divisor bounds those poles. -/
theorem exists_mem_L_polar {C N : Type*} [Field C] [PerfectField C] [Field N] [Algebra C N]
    [IsFunctionField C N] {z y : N}
    (hy : ∀ P : WeilCurves.FunctionField.Place C N, z ∈ P.1 → y ∈ P.1) :
    ∃ r : ℕ, y ∈ WeilCurves.FunctionField.Divisor.L ((r : ℤ) • WeilCurves.FunctionField.Divisor.polarDivisor C z) := by
  classical
  set S := (WeilCurves.FunctionField.Place.finite_setOf_ord_ne_zero (k := C) y).toFinset
  refine ⟨∑ P ∈ S, (P.ord y).natAbs, WeilCurves.FunctionField.Divisor.mem_L.mpr (Or.inr fun P => ?_)⟩
  simp only [Finsupp.smul_apply, smul_eq_mul, WeilCurves.FunctionField.Divisor.polarDivisor_apply]
  rcases le_or_gt 0 (P.ord z) with hz | hz
  · rw [max_eq_left (by omega), mul_zero, neg_zero]
    rcases (P.mem_iff_ord_nonneg).mp (hy P (P.mem_of_ord_nonneg hz)) with h | h
    · simp [h]
    · exact h
  · rw [max_eq_right (by omega), mul_neg, neg_neg]
    set R : ℤ := ((∑ Q ∈ S, (Q.ord y).natAbs : ℕ) : ℤ)
    have hR0 : 0 ≤ R := Nat.cast_nonneg _
    have hr : ((P.ord y).natAbs : ℤ) ≤ R := by
      by_cases hP : P ∈ S
      · exact Int.ofNat_le.mpr (Finset.single_le_sum (f := fun Q => (Q.ord y).natAbs)
          (fun _ _ => Nat.zero_le _) hP)
      · have : P.ord y = 0 := by_contra fun h => hP ((Set.Finite.mem_toFinset _).mpr h)
        simp [this, hR0]
    have habs : -((P.ord y).natAbs : ℤ) ≤ P.ord y := by
      rw [Int.natCast_natAbs]; exact neg_abs_le _
    nlinarith [mul_le_mul_of_nonneg_left (show P.ord z ≤ -1 by omega) hR0]

/-- A derivation preserving all places and killing a function preserves the
Riemann–Roch space of every multiple of its polar divisor. -/
theorem derivation_mem_L_polar {K C N : Type*} [CommRing K] [Field C] [PerfectField C]
    [Field N] [Algebra K N] [Algebra C N] [IsFunctionField C N] (D : Derivation K N N)
    (hplace : ∀ P : WeilCurves.FunctionField.Place C N, ∀ x ∈ P.1, D x ∈ P.1) {z : N} (hz0 : z ≠ 0) (hDz : D z = 0)
    (r : ℕ) {x : N} (hx : x ∈ WeilCurves.FunctionField.Divisor.L ((r : ℤ) • WeilCurves.FunctionField.Divisor.polarDivisor C z)) :
    D x ∈ WeilCurves.FunctionField.Divisor.L ((r : ℤ) • WeilCurves.FunctionField.Divisor.polarDivisor C z) := by
  rw [WeilCurves.FunctionField.Divisor.mem_L] at hx ⊢
  rcases hx with rfl | hx
  · exact Or.inl D.map_zero
  rcases eq_or_ne (D x) 0 with h | h
  · exact Or.inl h
  have hx0 : x ≠ 0 := by rintro rfl; exact h D.map_zero
  refine Or.inr fun P => ?_
  have hxP := hx P
  simp only [Finsupp.smul_apply, smul_eq_mul, WeilCurves.FunctionField.Divisor.polarDivisor_apply] at hxP ⊢
  rcases le_or_gt 0 (P.ord z) with hz | hz
  · rw [max_eq_left (by omega), mul_zero, neg_zero] at hxP ⊢
    rcases (P.mem_iff_ord_nonneg).mp (hplace P x (P.mem_of_ord_nonneg hxP)) with h' | h'
    · exact absurd h' h
    · exact h'
  · rw [max_eq_right (by omega), mul_neg, neg_neg] at hxP ⊢
    set u := (z ^ r)⁻¹
    have hu0 : u ≠ 0 := inv_ne_zero (pow_ne_zero _ hz0)
    have hDu : D u = 0 := by simp [u, Derivation.leibniz_inv, Derivation.leibniz_pow, hDz]
    have hmem : x * u ∈ P.1 :=
      P.mem_of_ord_nonneg (by rw [P.ord_mul hx0 hu0, P.ord_inv, P.ord_pow]; linarith)
    have hD := hplace P _ hmem
    rw [Derivation.leibniz, hDu, smul_zero, zero_add, smul_eq_mul] at hD
    rcases (P.mem_iff_ord_nonneg).mp hD with h' | h'
    · exact absurd ((mul_eq_zero.mp h').resolve_left hu0) h
    · rw [P.ord_mul hu0 h, P.ord_inv, P.ord_pow] at h'; linarith

/-- A transcendental function has distinct places above the first M natural numbers. -/
theorem exists_places_sub_natCast {C N : Type*} [Field C] [PerfectField C] [CharZero C]
    [Field N] [Algebra C N] [IsFunctionField C N] {z : N} (hz : Transcendental C z) (M : ℕ) :
    ∃ P : Fin M → WeilCurves.FunctionField.Place C N, Function.Injective P ∧
      ∀ n : Fin M, z - ((n : ℕ) : N) ∈ (P n).1.nonunits ∧ z ∈ (P n).1 := by
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap C N).injective
  have halg (n : ℕ) : IsAlgebraic C ((n : ℕ) : N) := by
    rw [← map_natCast (algebraMap C N) n]; exact isAlgebraic_algebraMap _
  have htr (n : ℕ) : Transcendental C (z - (n : N)) := fun h => hz (by simpa using h.add (halg n))
  choose P hP using fun n : Fin M => WeilCurves.FunctionField.Place.exists_ord_pos (htr n)
  have hnu (n : Fin M) : z - ((n : ℕ) : N) ∈ (P n).1.nonunits := ((P n).ord_pos_iff.mp (hP n)).2
  have hzP (n : Fin M) : z ∈ (P n).1 := by
    have h1 : z - ((n : ℕ) : N) ∈ (P n).1 := (P n).mem_of_ord_nonneg (hP n).le
    simpa using add_mem h1 ((P n).mem_of_isAlgebraic (halg n))
  refine ⟨P, fun n m hnm => ?_, fun n => ⟨hnu n, hzP n⟩⟩
  by_contra hne
  have h1 : z - ((m : ℕ) : N) ∈ (P n).1.nonunits := by rw [hnm]; exact hnu m
  have h2 : ((m : ℕ) : N) - ((n : ℕ) : N) ∈ (P n).1.nonunits := by
    have := add_mem_nonunits _ (hnu n) (neg_mem_nonunits _ h1)
    convert this using 1; ring
  have h0 : ((m : ℕ) : N) - ((n : ℕ) : N) ≠ 0 := by
    rw [sub_ne_zero, Ne, Nat.cast_inj]; exact fun h => hne (Fin.ext h).symm
  have hpos := ((P n).ord_pos_iff).mpr ⟨h0, h2⟩
  rw [(P n).ord_eq_zero_of_isAlgebraic ((halg _).sub (halg _))] at hpos
  exact lt_irrefl _ hpos

/-- A function in a Riemann–Roch space vanishing at enough distinct places outside its
divisor has to be zero. -/
theorem eq_zero_of_forall_mem_nonunits {C N : Type*} [Field C] [PerfectField C] [Field N]
    [Algebra C N] [IsFunctionField C N] {A : WeilCurves.FunctionField.Divisor C N} {M : ℕ} (P : Fin M → WeilCurves.FunctionField.Place C N)
    (hP : Function.Injective P) (hA : ∀ n, A (P n) = 0) (hM : A.deg < M)
    {x : N} (hx : x ∈ WeilCurves.FunctionField.Divisor.L A) (hxP : ∀ n, x ∈ (P n).1.nonunits) : x = 0 := by
  classical
  by_contra hx0
  set Z : WeilCurves.FunctionField.Divisor C N := ∑ n, Finsupp.single (P n) (1 : ℤ)
  have hZapp (Q : WeilCurves.FunctionField.Place C N) : Z Q = ∑ n, if P n = Q then (1 : ℤ) else 0 := by
    simp only [Z, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  have hmem : x ∈ WeilCurves.FunctionField.Divisor.L (A - Z) := by
    refine WeilCurves.FunctionField.Divisor.mem_L.mpr (Or.inr fun Q => ?_)
    simp only [Finsupp.coe_sub, Pi.sub_apply, neg_sub]
    by_cases hQ : ∃ n, P n = Q
    · obtain ⟨m, rfl⟩ := hQ
      rw [hZapp, hA]
      simp only [hP.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have := ((P m).ord_pos_iff).mpr ⟨hx0, hxP m⟩
      omega
    · push Not at hQ
      rw [hZapp]
      simp only [hQ, ite_false, Finset.sum_const_zero, zero_sub]
      rcases WeilCurves.FunctionField.Divisor.mem_L.mp hx with h | h
      · exact absurd h hx0
      · exact h Q
  have hdeg : (A - Z).deg < 0 := by
    have hZdeg : Z.deg = ∑ n, ((P n).deg : ℤ) := by
      rw [← WeilCurves.FunctionField.Divisor.degHom_apply]
      change WeilCurves.FunctionField.Divisor.degHom (∑ n, Finsupp.single (P n) (1 : ℤ)) = _
      rw [map_sum]
      simp only [WeilCurves.FunctionField.Divisor.degHom_apply,
        WeilCurves.FunctionField.Divisor.deg_single, one_mul]
    have : (M : ℤ) ≤ Z.deg := by
      rw [hZdeg]
      calc (M : ℤ) = ∑ _n : Fin M, (1 : ℤ) := by simp
        _ ≤ ∑ n, ((P n).deg : ℤ) := Finset.sum_le_sum fun n _ => by
          exact_mod_cast (P n).deg_pos
    rw [WeilCurves.FunctionField.Divisor.deg_sub]; linarith
  have h := WeilCurves.FunctionField.Divisor.L_eq_bot_of_deg_neg hdeg
  rw [h, Submodule.mem_bot] at hmem
  exact hx0 hmem

set_option maxHeartbeats 400000 in
/-- **Descent by horizontal derivations** (Corollary 9.4, `cor:full`, compare Stacks 0A49). If
derivations of a function field `N/C` kill a transcendental `z` and preserve
every place, then `N` is generated over `C` by the horizontal elements. -/
theorem mem_closure_of_derivations {K C N ι : Type*} [CommRing K] [Field C] [IsAlgClosed C]
    [CharZero C] [Field N] [Algebra K N] [Algebra C N] [IsFunctionField C N]
    (D : ι → Derivation K N N)
    {z : N} (hz : Transcendental C z) (hDz : ∀ j, D j z = 0)
    (hplace : ∀ j, ∀ P : WeilCurves.FunctionField.Place C N, ∀ x ∈ P.1, D j x ∈ P.1) (y : N) :
    y ∈ Subfield.closure (Set.range (algebraMap C N) ∪ {x | ∀ j, D j x = 0}) := by
  classical
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap C N).injective
  set F := Subfield.closure (Set.range (algebraMap C N) ∪ {x : N | ∀ j, D j x = 0})
  have hCF (c : C) : algebraMap C N c ∈ F := Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hHF {x : N} (hx : ∀ j, D j x = 0) : x ∈ F := Subfield.subset_closure (Or.inr hx)
  have hz0 : z ≠ 0 := ne_zero_of_transcendental hz
  let Fm : Submodule C N :=
    { carrier := F, add_mem' := F.add_mem, zero_mem' := F.zero_mem
      smul_mem' := fun c x hx => by rw [Algebra.smul_def]; exact F.mul_mem (hCF c) hx }
  -- 1. clear the poles where `z` is integral
  obtain ⟨p, hp0, hp⟩ := exists_polynomial_mul_mem hz y
  set f := Polynomial.aeval z p with hf
  have hf0 : f ≠ 0 := fun h => hz ⟨p, hp0, h⟩
  have hfF : f ∈ F := by
    rw [hf, Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def]; exact F.mul_mem (hCF _) (F.pow_mem (hHF hDz) _)
  suffices h : f * y ∈ F by
    have := F.mul_mem (F.inv_mem hfF) h
    rwa [← mul_assoc, inv_mul_cancel₀ hf0, one_mul] at this
  -- 2. the `D`-stable Riemann–Roch space `L(r·(z)_∞)`
  obtain ⟨r, hr⟩ := exists_mem_L_polar hp
  set A : WeilCurves.FunctionField.Divisor C N := (r : ℤ) • WeilCurves.FunctionField.Divisor.polarDivisor C z
  set L := WeilCurves.FunctionField.Divisor.L A
  have hstab (j : ι) (x : N) (hx : x ∈ L) : D j x ∈ L :=
    derivation_mem_L_polar (D j) (hplace j) hz0 (hDz j) r hx
  -- 3. evaluations at places above `z = 0, …, M - 1`
  set M := A.deg.toNat + 1
  obtain ⟨P, hPinj, hP⟩ := exists_places_sub_natCast hz M
  have hA (n : Fin M) : A (P n) = 0 := by
    have hz' : 0 ≤ (P n).ord z := by
      rcases ((P n).mem_iff_ord_nonneg).mp (hP n).2 with h | h
      · exact absurd h hz0
      · exact h
    simp only [A, Finsupp.smul_apply, smul_eq_mul, WeilCurves.FunctionField.Divisor.polarDivisor_apply]
    rw [max_eq_left (by omega), mul_zero]
  have hLP (n : Fin M) (x : L) : (x : N) ∈ (P n).1 := by
    rcases WeilCurves.FunctionField.Divisor.mem_L.mp x.2 with h | h
    · rw [h]; exact zero_mem _
    · have := h (P n); rw [hA n, neg_zero] at this; exact (P n).mem_of_ord_nonneg this
  choose ev₀ hev₀ using fun (n : Fin M) (x : L) => exists_sub_mem_nonunits (P n) (hLP n x)
  have huniq (n : Fin M) {x : N} {c c' : C} (hc : x - algebraMap C N c ∈ (P n).1.nonunits)
      (hc' : x - algebraMap C N c' ∈ (P n).1.nonunits) : c = c' := by
    by_contra hne
    have h : algebraMap C N (c' - c) ∈ (P n).1.nonunits := by
      have := add_mem_nonunits _ hc (neg_mem_nonunits _ hc')
      convert this using 1; rw [map_sub]; ring
    have h0 : algebraMap C N (c' - c) ≠ 0 :=
      (map_ne_zero (algebraMap C N)).mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hpos := ((P n).ord_pos_iff).mpr ⟨h0, h⟩
    rw [(P n).ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap _)] at hpos
    exact lt_irrefl _ hpos
  let ev : Fin M → L →ₗ[C] C := fun n =>
    { toFun := ev₀ n
      map_add' := fun x x' => huniq n (hev₀ n (x + x')) (by
        have := add_mem_nonunits _ (hev₀ n x) (hev₀ n x')
        convert this using 1; push_cast [Submodule.coe_add, map_add]; ring)
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact huniq n (hev₀ n (c • x)) (by
          have := mul_mem_nonunits _ ((P n).algebraMap_mem c) (hev₀ n x)
          convert this using 1
          simp only [Submodule.coe_smul, Algebra.smul_def, map_mul]; ring) }
  have hDm (j : ι) (n : Fin M) {w : N} (hw : w ∈ (P n).1.nonunits) :
      D j w ∈ (P n).1.nonunits := by
    have hu0 : z - ((n : ℕ) : N) ≠ 0 := fun h => hz (by
      rw [sub_eq_zero.mp h, ← map_natCast (algebraMap C N)]; exact isAlgebraic_algebraMap _)
    exact derivation_mem_nonunits (P n) (D j) (hplace j (P n)) (hP n).1 hu0
      (by rw [map_sub, hDz j, Derivation.map_natCast, sub_zero]) hw
  let D' : ι → L → L := fun j x => ⟨D j x, hstab j x x.2⟩
  have hev0 (n : Fin M) (x : L) (hx : ev₀ n x = 0) : (x : N) ∈ (P n).1.nonunits := by
    have := hev₀ n x; rwa [hx, map_zero, sub_zero] at this
  have h0 (j : ι) (n : Fin M) (x : L) (hx : ev n x = 0) : ev n (D' j x) = 0 := by
    refine huniq n (hev₀ n (D' j x)) ?_
    rw [map_zero, sub_zero]; exact hDm j n (hev0 n x hx)
  have h1 (j : ι) (n : Fin M) (x : L) (hx : ev n x = 1) : ev n (D' j x) = 0 := by
    have hxm : (x : N) - 1 ∈ (P n).1.nonunits := by
      have := hev₀ n x; change ev₀ n x = 1 at hx; rwa [hx, map_one] at this
    refine huniq n (hev₀ n (D' j x)) ?_
    rw [map_zero, sub_zero]
    have := hDm j n hxm
    rwa [map_sub, Derivation.map_one_eq_zero, sub_zero] at this
  have hinj (x : L) (hx : ∀ n, ev n x = 0) : x = 0 := by
    apply Subtype.ext
    refine eq_zero_of_forall_mem_nonunits P hPinj hA ?_ x.2 fun n => hev0 n x (hx n)
    have := Int.self_le_toNat A.deg; push_cast [M]; omega
  -- 4. descent, 5. the span lies in `F`
  have hy' : (⟨f * y, hr⟩ : L) ∈ Submodule.span C {x : L | ∀ j, D' j x = 0} :=
    top_le_span_horizontal D' ev hinj h0 h1 Submodule.mem_top
  have hle : Submodule.span C {x : L | ∀ j, D' j x = 0} ≤ Fm.comap L.subtype :=
    Submodule.span_le.mpr fun x hx => hHF fun j => congrArg Subtype.val (hx j)
  exact hle hy'

end SectionConjecture.FreeCoverRigidity
