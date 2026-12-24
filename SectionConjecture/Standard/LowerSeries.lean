import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Group
import SectionConjecture.Foundations.UniformGroups
import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries
import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Span
import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Graded.Pow

/-!
# Power maps on the lower p-series of a powerful group

We use the graded pieces of TauCeti's lower p-series, numbered starting at zero.
For a finitely generated powerful pro-p group we prove surjectivity of the power
operator on these pieces, then lift compatible roots by compactness. This identifies
the terms with the closed power subgroups. In the torsion-free case each power map
on the graded pieces is also injective, so each step has the same index.

See Dixon, du Sautoy, Mann and Segal, *Analytic pro-p Groups*, 2nd edition,
Theorems 3.6 and 4.5.
-/

namespace SectionConjecture

/-- The project’s pro-`p` hypothesis supplies the quotient condition used by the TauCeti API. -/
theorem IsProP.toTauCeti {p : ℕ} {P : Type*} [Group P] [TopologicalSpace P]
    (hP : IsProP p P) : TauCeti.IsProP p P :=
  TauCeti.isProP_iff.mpr hP.2.2.2

/-- A subgroup is dense precisely when its topological closure is the whole group. -/
theorem topologicalClosure_eq_top_iff_dense {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] (H : Subgroup P) : H.topologicalClosure = ⊤ ↔ Dense (H : Set P) := by
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, ← Subgroup.coe_top]
  exact SetLike.coe_injective.eq_iff.symm

/-- A finite set generating a dense subgroup gives TauCeti's finite generation. -/
theorem IsTopologicallyFG.toTauCeti {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] (h : IsTopologicallyFG P) :
    TauCeti.IsTopologicallyFinitelyGenerated P := by
  obtain ⟨s, hs, hd⟩ := h
  exact hs.isTopologicallyFinitelyGenerated ((topologicalClosure_eq_top_iff_dense _).2 hd)

namespace Standard

open TauCeti

/-- The lower `p`-central series of a pro-`p` group separates points from the identity. -/
theorem eq_one_of_mem_lowerSeries (p : ℕ) [Fact p.Prime] (P : Type*) [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] (hP : SectionConjecture.IsProP p P) {x : P}
    (hx : ∀ n, x ∈ pLowerCentralSeries p P n) : x = 1 := by
  let : CompactSpace P := hP.1
  let : T2Space P := hP.2.1
  let : TotallyDisconnectedSpace P := hP.2.2.1
  have hmem : x ∈ ⨅ n, pLowerCentralSeries p P n := Subgroup.mem_iInf.mpr hx
  rw [hP.toTauCeti.iInf_pLowerCentralSeries_eq_bot (Fact.out : p.Prime)] at hmem
  exact Subgroup.mem_bot.mp hmem

open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

omit [Fact p.Prime] in
/-- In a powerful pro-2 group the degree-zero bracket vanishes, since
the fourth powers are already in the second step of the lower 2-series. -/
theorem gradedBracket_zero_of_powerful_two (hP : IsPowerful p P) (h : p = 2)
    (x y : gradedPiece p P 0) : gradedBracket p P 0 0 x y = 0 := by
  obtain ⟨a, rfl⟩ := gradedMk_surjective 0 x
  obtain ⟨b, rfl⟩ := gradedMk_surjective 0 y
  rw [gradedBracket_gradedMk, gradedMk_eq_zero_iff]
  have hcomm := hP.2
  rw [ite_eq_left h] at hcomm
  have hle : powerSubgroup P 4 ≤ pLowerCentralSeries p P 2 := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_)
      (isClosed_pLowerCentralSeries _)
    rintro _ ⟨g, rfl⟩
    rw [show (4 : ℕ) = p * p by rw [h], pow_mul]
    exact pow_mem_pLowerCentralSeries
      (pow_mem_pLowerCentralSeries (mem_pLowerCentralSeries_zero p g))
  exact hle (hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))

/-- The power map is additive in all degrees, including at the prime two. -/
theorem gradedPow_add_of_powerful (hP : IsPowerful p P) (n : ℕ)
    (x y : gradedPiece p P n) :
    gradedPow p P n (x + y) = gradedPow p P n x + gradedPow p P n y := by
  cases n with
  | succ n => exact gradedPow_add_of_one_le (Nat.succ_pos n) x y
  | zero =>
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | h
    · rw [gradedPow_add_zero_of_two h, gradedBracket_zero_of_powerful_two hP h, add_zero]
    · exact gradedPow_add_zero_of_odd h x y

/-- Power commutes with bracketing by a degree-zero element in a powerful group. -/
theorem gradedPow_bracket_of_powerful (hP : IsPowerful p P) (n : ℕ)
    (x : gradedPiece p P n) (y : gradedPiece p P 0) :
    gradedPow p P (n + 1) (gradedBracket p P n 0 x y) =
      gradedBracket p P (n + 1) 0 (gradedPow p P n x) y := by
  cases n with
  | succ n => exact gradedPow_gradedBracket_left_zero (Nat.succ_pos n) x y
  | zero =>
    rcases (Fact.out : p.Prime).eq_two_or_odd' with h | h
    · rw [gradedPow_gradedBracket_zero_zero, gradedBracket_zero_of_powerful_two hP h]
      simp
    · exact gradedPow_gradedBracket_left_zero_of_odd h x y

private noncomputable def powerLinear (hP : IsPowerful p P) (n : ℕ) :
    gradedPiece p P n →ₗ[ZMod p] gradedPiece p P (n + 1) :=
  AddMonoidHom.toZModLinearMap p ⟨⟨gradedPow p P n, gradedPow_zero n⟩,
    gradedPow_add_of_powerful hP n⟩

private theorem bracket_mem_range_zero (hP : IsPowerful p P)
    (ho : IsOpen (pLowerCentralSeries p P 2 : Set P))
    (x y : gradedPiece p P 0) :
    gradedBracket p P 0 0 x y ∈ LinearMap.range (powerLinear hP 0) := by
  rcases (Fact.out : p.Prime).eq_two_or_odd' with h | h
  · rw [gradedBracket_zero_of_powerful_two hP h]
    exact Submodule.zero_mem _
  obtain ⟨a, rfl⟩ := gradedMk_surjective 0 x
  obtain ⟨b, rfl⟩ := gradedMk_surjective 0 y
  rw [gradedBracket_gradedMk]
  let f := (gradedPieceInclusion p P 1).comp (powerLinear hP 0).toAddMonoidHom
  let R : Subgroup P := (AddMonoidHom.toMultiplicative f).range.comap
    (QuotientGroup.mk' (pLowerCentralSeries p P 2))
  have infR : pLowerCentralSeries p P 2 ≤ R := by
    intro g hg
    apply Subgroup.mem_comap.mpr
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hg]
    exact Subgroup.one_mem _
  have hpR : powerSubgroup P p ≤ R := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr ?_)
      (R.isClosed_of_isOpen (Subgroup.isOpen_mono infR ho))
    rintro _ ⟨g, rfl⟩
    refine ⟨Multiplicative.ofAdd (gradedMkZero p P g), ?_⟩
    change (gradedPieceInclusion p P 1 (gradedPow p P 0 (gradedMkZero p P g))).toMul = _
    rw [gradedPow_gradedMkZero, gradedPieceInclusion_gradedMk]
    rfl
  have hcomm := hP.2
  have hne : p ≠ 2 := by
    obtain ⟨k, hk⟩ := h
    omega
  rw [ite_eq_right hne] at hcomm
  have hc : ⁅(a : P), (b : P)⁆ ∈ R := hpR (hcomm
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
  obtain ⟨z, hz⟩ := hc
  refine ⟨z.toAdd, gradedPieceInclusion_injective 1 ?_⟩
  rw [gradedPieceInclusion_gradedMk]
  exact congrArg Multiplicative.toAdd hz

/-- In a finitely generated powerful group each power map on the lower p-series
surjects onto the next graded piece (DDMS, Theorem 3.6). -/
theorem gradedPow_surjective_of_powerful (hP : IsPowerful p P)
    (hgen : TauCeti.IsTopologicallyFinitelyGenerated P) (n : ℕ) :
    Function.Surjective (gradedPow p P n) := by
  let : CompactSpace P := hP.1.1
  let : T2Space P := hP.1.2.1
  let : TotallyDisconnectedSpace P := hP.1.2.2.1
  have ho := hgen.isOpen_pLowerCentralSeries (Fact.out : p.Prime)
  induction n with
  | zero =>
    change Function.Surjective (powerLinear hP 0)
    exact LinearMap.range_eq_top.mp
      (eq_top_of_forall_gradedPow_mem_of_forall_gradedBracket_mem (ho 2)
        (fun x ↦ ⟨x, rfl⟩) (bracket_mem_range_zero hP (ho 2)))
  | succ n ih =>
    change Function.Surjective (powerLinear hP (n + 1))
    apply LinearMap.range_eq_top.mp
    refine eq_top_of_forall_gradedPow_mem_of_forall_gradedBracket_mem (ho _) (fun x ↦ ⟨x, rfl⟩) ?_
    intro x y
    obtain ⟨a, rfl⟩ := ih x
    exact ⟨gradedBracket p P n 0 a y, gradedPow_bracket_of_powerful hP n a y⟩

private theorem bracket_eq_zero_of_two (hP : IsPowerful p P) (h : p = 2)
    (hs : ∀ n, Function.Surjective (gradedPow p P n))
    (n : ℕ) (x : gradedPiece p P n) (y : gradedPiece p P 0) :
    gradedBracket p P n 0 x y = 0 := by
  induction n with
  | zero => exact gradedBracket_zero_of_powerful_two hP h x y
  | succ n ih =>
    obtain ⟨a, rfl⟩ := hs n x
    rw [← gradedPow_bracket_of_powerful hP, ih a, gradedPow_zero]

/-- Changing a representative by an element of level j + 1 changes its p-th
power by the p-th power of the correction, modulo level j+3. -/
theorem mul_pow_correction (hP : IsPowerful p P)
    (hs : ∀ n, Function.Surjective (gradedPow p P n))
    (j : ℕ) (a z : P) (hz : z ∈ pLowerCentralSeries p P (j + 1)) :
    ((a * z) ^ p)⁻¹ * (a ^ p * z ^ p) ∈ pLowerCentralSeries p P (j + 1 + 1 + 1) := by
  have hc := commutator_mem_pLowerCentralSeries_succ hz a
  apply QuotientGroup.eq.mp
  rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_pow,
    QuotientGroup.mk_pow, Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
      (commute_mk_of_mem_pLowerCentralSeries hc a)
      (commute_mk_of_mem_pLowerCentralSeries hc z), mul_eq_left]
  simp only [← QuotientGroup.mk'_apply, ← map_commutatorElement, ← map_pow]
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  rcases (Fact.out : p.Prime).eq_two_or_odd' with h | h
  · have hb := bracket_eq_zero_of_two hP h hs (j + 1)
      (gradedMk p P (j + 1) ⟨z, hz⟩) (gradedMk p P 0 ⟨a, mem_pLowerCentralSeries_zero p a⟩)
    rw [gradedBracket_gradedMk, gradedMk_eq_zero_iff] at hb
    exact Subgroup.pow_mem _ hb _
  · have hlt : 2 < p := by
      have := (Fact.out : p.Prime).two_le
      obtain ⟨m, hm⟩ := h
      omega
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).dvd_choose_self (by decide) hlt
    rw [hk, pow_mul]
    exact Subgroup.pow_mem _ (pow_mem_pLowerCentralSeries hc) _

/-- Lift a root in a prescribed lower-series coset by successive corrections in the
associated graded group, then use compactness to obtain an exact root. -/
theorem exists_pow_eq_of_powerful (hP : IsPowerful p P)
    (hgen : TauCeti.IsTopologicallyFinitelyGenerated P)
    (n : ℕ) (x y : P) (hy : (x ^ p)⁻¹ * y ∈ pLowerCentralSeries p P (n + 1 + 1)) :
    ∃ t : P, t ^ p = y ∧ x⁻¹ * t ∈ pLowerCentralSeries p P (n + 1) := by
  let : CompactSpace P := hP.1.1
  have hs := gradedPow_surjective_of_powerful hP hgen
  let T (m : ℕ) : Set P := {t | x⁻¹ * t ∈ pLowerCentralSeries p P (n + 1) ∧
    (t ^ p)⁻¹ * y ∈ pLowerCentralSeries p P (n + m + 1 + 1)}
  have hclosed (m : ℕ) : IsClosed (T m) := by
    change IsClosed ((fun t : P ↦ x⁻¹ * t) ⁻¹' (pLowerCentralSeries p P (n + 1) : Set P) ∩
      (fun t : P ↦ (t ^ p)⁻¹ * y) ⁻¹' (pLowerCentralSeries p P (n + m + 1 + 1) : Set P))
    exact ((isClosed_pLowerCentralSeries _).preimage (continuous_const.mul continuous_id)).inter
      ((isClosed_pLowerCentralSeries _).preimage ((continuous_id.pow p).inv.mul continuous_const))
  have hdesc (m : ℕ) : T (m + 1) ⊆ T m := by
    intro t ht
    exact ⟨ht.1, pLowerCentralSeries_antitone (by omega) ht.2⟩
  have hnonempty (m : ℕ) : (T m).Nonempty := by
    induction m with
    | zero =>
      exact ⟨x, by simp, hy⟩
    | succ m ih =>
      obtain ⟨t, htx, hty⟩ := ih
      let j := n + m
      let v : pLowerCentralSeries p P (j + 1 + 1) := ⟨(t ^ p)⁻¹ * y, hty⟩
      obtain ⟨u, hu⟩ := hs (j + 1) (gradedMk p P (j + 1 + 1) v)
      obtain ⟨z, rfl⟩ := gradedMk_surjective (j + 1) u
      rw [gradedPow_gradedMk] at hu
      have hz : ((z : P) ^ p)⁻¹ * ((t ^ p)⁻¹ * y) ∈
          pLowerCentralSeries p P (j + 1 + 1 + 1) :=
        QuotientGroup.eq.mp (gradedMk_eq_gradedMk_iff.mp hu)
      refine ⟨t * z, ?_, ?_⟩
      · rw [← mul_assoc]
        exact mul_mem htx (pLowerCentralSeries_antitone (by dsimp [j]; omega) z.property)
      · change ((t * (z : P)) ^ p)⁻¹ * y ∈ pLowerCentralSeries p P (j + 1 + 1 + 1)
        have hprod : ((t * (z : P)) ^ p)⁻¹ * y =
            (((t * (z : P)) ^ p)⁻¹ * (t ^ p * (z : P) ^ p)) *
              (((z : P) ^ p)⁻¹ * ((t ^ p)⁻¹ * y)) := by group
        rw [hprod]
        exact mul_mem (mul_pow_correction hP hs j t z z.property) hz
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    hdesc hnonempty (hclosed 0).isCompact hclosed
  have ht' := Set.mem_iInter.mp ht
  have he : (t ^ p)⁻¹ * y = 1 := eq_one_of_mem_lowerSeries p P hP.1 fun j ↦
    pLowerCentralSeries_antitone (by omega) (ht' j).2
  exact ⟨t, inv_mul_eq_one.mp he, (ht' 0).1⟩

/-- In a finitely generated powerful pro-`p` group, each element of the
`n`-th term of the lower `p`-series is a single `p^n`-th power. -/
theorem exists_pow_eq_of_mem_pLowerCentralSeries
    (hP : IsPowerful p P) (hgen : TauCeti.IsTopologicallyFinitelyGenerated P)
    (n : ℕ) {y : P} (hy : y ∈ pLowerCentralSeries p P n) : ∃ t : P, t ^ (p ^ n) = y := by
  have hs := gradedPow_surjective_of_powerful hP hgen
  induction n generalizing y with
  | zero => exact ⟨y, by rw [pow_zero, pow_one]⟩
  | succ n ih =>
      obtain ⟨z, hz⟩ := hs n (gradedMk p P (n + 1) ⟨y, hy⟩)
      obtain ⟨x, rfl⟩ := gradedMk_surjective n z
      rw [gradedPow_gradedMk] at hz
      have hxy : ((x : P) ^ p)⁻¹ * y ∈ pLowerCentralSeries p P (n + 1 + 1) :=
        QuotientGroup.eq.mp (gradedMk_eq_gradedMk_iff.mp hz)
      obtain ⟨t, ht, hxt⟩ := exists_pow_eq_of_powerful hP hgen n x y hxy
      have htn : t ∈ pLowerCentralSeries p P n := by
        have hxt' := pLowerCentralSeries_succ_le n hxt
        simpa only [mul_inv_cancel_left] using (pLowerCentralSeries p P n).mul_mem x.property hxt'
      obtain ⟨r, hr⟩ := ih htn
      exact ⟨r, by rw [pow_succ p n, pow_mul, hr, ht]⟩

/-- The lower `p`-series of a finitely generated powerful pro-`p` group
agrees with the filtration by closed power subgroups. -/
theorem pLowerCentralSeries_eq_powerSubgroup
    (hP : IsPowerful p P) (hgen : TauCeti.IsTopologicallyFinitelyGenerated P)
    (n : ℕ) : pLowerCentralSeries p P n = powerSubgroup P (p ^ n) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨t, ht⟩ := exists_pow_eq_of_mem_pLowerCentralSeries hP hgen n hy
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨t, ht⟩)
  · apply Subgroup.topologicalClosure_minimal _ _ (isClosed_pLowerCentralSeries n)
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    change x ^ (p ^ n) ∈ pLowerCentralSeries p P n
    simpa only [Nat.zero_add] using
      pow_pow_mem_pLowerCentralSeries (mem_pLowerCentralSeries_zero p x) n

/-- A graded class killed by the power operator is zero when it has a torsion representative
and the underlying group is torsion-free. Additivity then gives injectivity. -/
theorem gradedPow_injective_of_isUniform (hP : IsUniform p P) (n : ℕ) :
    Function.Injective (gradedPow p P n) := by
  let : IsMulTorsionFree P := hP.2.2
  have hp := (Fact.out : p.Prime)
  refine (injective_iff_map_eq_zero (powerLinear hP.1 n)).mpr fun a ha ↦ ?_
  obtain ⟨x, rfl⟩ := gradedMk_surjective n a
  change gradedPow p P n (gradedMk p P n x) = 0 at ha
  rw [gradedPow_gradedMk, gradedMk_eq_zero_iff] at ha
  obtain ⟨t, ht, hxt⟩ := exists_pow_eq_of_powerful hP.1 hP.2.1.toTauCeti n x 1 (by
    rw [mul_one]
    exact Subgroup.inv_mem _ ha)
  have ht1 := (pow_eq_one_iff_left hp.ne_zero).mp ht
  rw [ht1, mul_one] at hxt
  exact gradedMk_eq_zero_iff.mpr (by
    simpa only [inv_inv] using (pLowerCentralSeries p P (n + 1)).inv_mem hxt)

omit [Fact p.Prime] in
/-- The cardinality of a graded piece is the relative index of two consecutive terms. -/
theorem natCard_gradedPiece_eq_relIndex (n : ℕ) :
    Nat.card (gradedPiece p P n) =
      (pLowerCentralSeries p P (n + 1)).relIndex (pLowerCentralSeries p P n) :=
  rfl

omit [Fact p.Prime] in
/-- If the graded power maps are bijective, all successive relative indices equal the
first index. Their product gives the index of the n-th term. -/
theorem pLowerCentralSeries_index_eq_pow_of_gradedPow_bijective
    (hpow : ∀ n : ℕ, Function.Bijective (gradedPow p P n)) (n : ℕ) :
    (pLowerCentralSeries p P n).index = (pLowerCentralSeries p P 1).index ^ n := by
  have hcard (k : ℕ) :
      Nat.card (gradedPiece p P k) = (pLowerCentralSeries p P 1).index := by
    induction k with
    | zero => exact Nat.card_congr (gradedPieceZeroEquiv p P).toEquiv
    | succ k ih =>
      exact (Nat.card_congr (Equiv.ofBijective _ (hpow k))).symm.trans ih
  induction n with
  | zero => rw [pLowerCentralSeries_zero, Subgroup.index_top, pow_zero]
  | succ n ih =>
    calc
      (pLowerCentralSeries p P (n + 1)).index =
          Nat.card (gradedPiece p P n) * (pLowerCentralSeries p P n).index :=
        (Subgroup.relIndex_mul_index (pLowerCentralSeries_succ_le n)).symm
      _ = (pLowerCentralSeries p P 1).index ^ (n + 1) := by
        rw [hcard, ih, pow_succ']

end Standard

end SectionConjecture
