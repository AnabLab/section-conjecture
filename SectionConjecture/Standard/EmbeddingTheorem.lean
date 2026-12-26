import SectionConjecture.Standard.RingCompactness
import SectionConjecture.Standard.SimpleEmbedding
import SectionConjecture.Standard.ValuationRingFormula

/-!
# An embedding theorem for Henselian fields with a coarsening of residue characteristic zero

Let `W` be a Henselian valuation ring of a field `L` of characteristic zero, with `|p| < 1`, and let
`D` be a formula that defines a valuation ring with the same properties in each elementary extension
of the field `N`. An `Approximation` is a map `a : W → N` that is a homomorphism of rings modulo `p ^ n`
for all `n`. It induces a homomorphism between the residue fields of `W[1/p]` and of the corresponding
valuation ring in each elementary extension `M` of `N`.

We show (`Approximation.exists_ringHom`) that there is an embedding `φ` of `L` in an elementary
extension of `N` with `φ(b) ≡ a(b)` modulo all powers of `p`, for all `b ∈ W`. This is the embedding
theorem of Ax–Kochen and Ershov for the coarse valuations; see L. van den Dries, *Lectures on the
model theory of valued fields*, LNM 2111, §5, for the case of residue characteristic zero. Instead of
one saturated extension we use the compactness theorem in each step: a subfield `F` of `L` is
`Embeddable` if it has such an embedding in some elementary extension, and we take a maximal
embeddable `F` with divisible value group.
-/

namespace SectionConjecture.Standard

open PartialEmbedding Polynomial

/-- Let `ψ : W → k` be a homomorphism to a field with `ψ(p) ≠ 0`. It extends to `W[1/p]`. -/
theorem exists_coarse_lift {L k : Type*} [Field L] [Field k] {W : ValuationSubring L} {ϖ : L}
    (hϖ : ϖ ∈ W) (ψ : W →+* k) (h0 : ψ ⟨ϖ, hϖ⟩ ≠ 0) :
    ∃ ψ' : coarse W ϖ hϖ →+* k, ∀ b : W, ψ' ⟨b, le_coarse hϖ b.2⟩ = ψ b := by
  let P := ψ ⟨ϖ, hϖ⟩
  have hP : ∀ (n : ℕ) (b : L) (h : b ∈ W) (h' : ϖ ^ n * b ∈ W), ψ ⟨_, h'⟩ = P ^ n * ψ ⟨b, h⟩ := by
    intro n b h h'
    rw [← map_pow, ← map_mul]
    rfl
  let g : coarse W ϖ hϖ → k := fun b ↦ ψ ⟨_, b.2.choose_spec⟩ / P ^ b.2.choose
  have hg : ∀ (b : coarse W ϖ hϖ) (n : ℕ) (h : ϖ ^ n * (b : L) ∈ W), g b = ψ ⟨_, h⟩ / P ^ n := by
    intro b n h
    rw [div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0), mul_comm, mul_comm (ψ _)]
    have h1 : ϖ ^ n * (ϖ ^ b.2.choose * (b : L)) ∈ W := mul_mem (pow_mem hϖ _) b.2.choose_spec
    rw [← hP n _ b.2.choose_spec h1, ← hP b.2.choose _ h (by rwa [mul_left_comm])]
    exact congrArg ψ (Subtype.ext (mul_left_comm _ _ _))
  have hg' : ∀ b : W, g ⟨b, le_coarse hϖ b.2⟩ = ψ b := fun b ↦ by
    have h : ϖ ^ 0 * (b : L) = b := by simp
    refine (hg ⟨b, _⟩ 0 (by rw [h]; exact b.2)).trans ?_
    exact (congrArg₂ (· / ·) (congrArg ψ (Subtype.ext h)) (pow_zero P)).trans (div_one _)
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hg'⟩
  · exact (hg' 1).trans (map_one ψ)
  · intro x y
    obtain ⟨n, hn⟩ := x.2
    obtain ⟨m, hm⟩ := y.2
    have h1 : ϖ ^ n * (x : L) * (ϖ ^ m * y) = ϖ ^ (n + m) * (x * y) := by ring
    refine (hg (x * y) (n + m) (h1 ▸ mul_mem hn hm)).trans ?_
    rw [hg x n hn, hg y m hm, div_mul_div_comm, ← pow_add, ← map_mul]
    exact congrArg (ψ · / _) (Subtype.ext h1.symm)
  · exact (hg' 0).trans (map_zero ψ)
  · intro x y
    obtain ⟨n, hn⟩ := x.2
    obtain ⟨m, hm⟩ := y.2
    have h2 := mul_mem (pow_mem hϖ m) hn
    have h3 := mul_mem (pow_mem hϖ n) hm
    have h1 : ϖ ^ m * (ϖ ^ n * (x : L)) + ϖ ^ n * (ϖ ^ m * y) = ϖ ^ (n + m) * (x + y) := by ring
    refine (hg (x + y) (n + m) (h1 ▸ add_mem h2 h3)).trans ?_
    rw [hg x n hn, hg y m hm, div_add_div _ _ (pow_ne_zero _ h0) (pow_ne_zero _ h0), ← pow_add]
    congr 1
    rw [mul_comm (ψ _), ← hP _ _ hn h2, ← hP _ _ hm h3, ← map_add]
    exact congrArg ψ (Subtype.ext h1.symm)

/-- The coarse valuation compares two elements strictly if the fine one does so by all powers
of `p`. -/
theorem valuation_coarse_lt_iff {L : Type*} [Field L] {W : ValuationSubring L} {ϖ : L} (hϖ : ϖ ∈ W)
    (h0 : ϖ ≠ 0) (h1 : W.valuation ϖ < 1) {x y : L} (hy : y ≠ 0) :
    (coarse W ϖ hϖ).valuation x < (coarse W ϖ hϖ).valuation y ↔
      ∀ n : ℕ, W.valuation x ≤ W.valuation (ϖ ^ n * y) := by
  rw [← div_lt_one₀ ((Valuation.pos_iff _).mpr hy), ← map_div₀,
    valuation_coarse_lt_one_iff hϖ h0 h1]
  refine forall_congr' fun n ↦ ?_
  have h2 : ϖ ^ n * y ≠ 0 := mul_ne_zero (pow_ne_zero _ h0) hy
  rw [← W.valuation_le_one_iff, div_div, map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr
    (by rwa [mul_comm])), mul_comm y]

/-- A formula `D` that defines a Henselian valuation ring in every elementary extension of `N`, and a
map `a` from the valuation ring `W` of `L` to that of `N` that is a homomorphism modulo `p ^ n` for all
`n`. -/
structure Approximation (p : ℕ) {L : Type} [Field L] (W : ValuationSubring L) (N : Type) [Field N]
    where
  /-- The formula. -/
  D : ∀ (F : Type) [Field F], F → Prop
  isRingPredicate : IsRingPredicate D
  /-- The valuation ring defined by `D`. -/
  ring : ∀ M : ElemExt N, ValuationSubring M
  mem_ring : ∀ (M : ElemExt N) (x : M), x ∈ ring M ↔ D M x
  henselian : ∀ M : ElemExt N, HenselianLocalRing (ring M)
  valuation_lt_one : ∀ M : ElemExt N, (ring M).valuation (p : M) < 1
  /-- The approximate homomorphism. -/
  a : L → N
  a_mem : ∀ b ∈ W, D N (a b)
  a_one : ∀ n : ℕ, ValueLE D N (a 1 - 1) (p ^ n)
  a_add : ∀ b ∈ W, ∀ c ∈ W, ∀ n : ℕ, ValueLE D N (a (b + c) - (a b + a c)) (p ^ n)
  a_mul : ∀ b ∈ W, ∀ c ∈ W, ∀ n : ℕ, ValueLE D N (a (b * c) - a b * a c) (p ^ n)

namespace Approximation

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] {W : ValuationSubring L} {N : Type} [Field N]
  [CharZero N] (T : Approximation p W N)

/-- The coarse valuation ring of `M`. -/
def coarseRing (M : ElemExt N) : ValuationSubring M :=
  coarse (T.ring M) (p : M) (natCast_mem _ p)

theorem charZero (M : ElemExt N) : CharZero M := charZero_of_injective_ringHom M.hom.injective

omit [Fact p.Prime] [CharZero N] in
theorem valueLE_iff (M : ElemExt N) (x y : M) :
    ValueLE T.D M x y ↔ (T.ring M).valuation x ≤ (T.ring M).valuation y :=
  Standard.valueLE_iff (T.mem_ring M) x y

theorem natCast_ne_zero (M : ElemExt N) : (p : M) ≠ 0 :=
  have := charZero M
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

theorem lt_iff (M : ElemExt N) {x y : M} (hy : y ≠ 0) :
    (T.coarseRing M).valuation x < (T.coarseRing M).valuation y ↔
      ∀ n : ℕ, ValueLE T.D M x (p ^ n * y) := by
  simp only [T.valueLE_iff]
  exact valuation_coarse_lt_iff _ (natCast_ne_zero M) (T.valuation_lt_one M) hy

theorem lt_one_iff (M : ElemExt N) {x : M} :
    (T.coarseRing M).valuation x < 1 ↔ ∀ n : ℕ, ValueLE T.D M x (p ^ n) := by
  have := T.lt_iff M (x := x) one_ne_zero
  simpa only [map_one, mul_one] using this

omit [Fact p.Prime] [CharZero N] in
theorem valueLE_hom {N : Type} [Field N] (M : ElemExt N) (x y : N) :
    ValueLE T.D M (M.hom x) (M.hom y) ↔ ValueLE T.D N x y :=
  ElemExt.iff_of_isRingFormula (α := Bool) (P := fun F _ v ↦ ValueLE T.D F (v true) (v false))
    (T.isRingPredicate.valueLE (.var _) (.var _)) M fun b ↦ bif b then x else y

theorem valuation_transHom_lt_one {M : ElemExt N} (M' : ElemExt M) {x : M} :
    (T.coarseRing (M.trans M')).valuation (M.transHom M' x) < 1 ↔
      (T.coarseRing M).valuation x < 1 := by
  rw [T.lt_one_iff, T.lt_one_iff]
  refine forall_congr' fun n ↦ ?_
  have := T.valueLE_hom M' x ((p : M) ^ n)
  rw [map_pow, map_natCast] at this
  exact this

theorem valuation_hom_lt_one (M : ElemExt N) {x : N} :
    (T.coarseRing M).valuation (M.hom x) < 1 ↔ ∀ n : ℕ, ValueLE T.D N x (p ^ n) := by
  rw [T.lt_one_iff]
  refine forall_congr' fun n ↦ ?_
  have := T.valueLE_hom M x ((p : N) ^ n)
  rwa [map_pow, map_natCast] at this

/-- The homomorphism of residue fields. -/
theorem exists_residueHom (M : ElemExt N) :
    ∃ ψ : coarse W (p : L) (natCast_mem _ p) →+* IsLocalRing.ResidueField (T.coarseRing M),
      ∀ b ∈ W, Rel (coarse W (p : L) (natCast_mem _ p)) (T.coarseRing M) ψ b (M.hom (T.a b)) := by
  have hmem : ∀ b ∈ W, M.hom (T.a b) ∈ T.coarseRing M := fun b hb ↦ by
    refine le_coarse _ ((T.mem_ring M _).mpr ?_)
    exact (ElemExt.iff_of_isRingFormula (α := Unit) T.isRingPredicate M fun _ ↦ T.a b).mpr
      (T.a_mem b hb)
  have heq : ∀ {x y : M} (hx : x ∈ T.coarseRing M) (hy : y ∈ T.coarseRing M),
      (T.coarseRing M).valuation (x - y) < 1 → IsLocalRing.residue (T.coarseRing M) ⟨x, hx⟩ =
        IsLocalRing.residue (T.coarseRing M) ⟨y, hy⟩ := by
    intro x y hx hy h
    rw [← sub_eq_zero, ← map_sub]
    exact (residue_eq_zero_iff (sub_mem hx hy)).mpr h
  have h1 : (T.coarseRing M).valuation (M.hom (T.a 1) - 1) < 1 := by
    rw [← map_one M.hom, ← map_sub, T.valuation_hom_lt_one]
    exact T.a_one
  have hadd : ∀ b ∈ W, ∀ c ∈ W, (T.coarseRing M).valuation
      (M.hom (T.a (b + c)) - (M.hom (T.a b) + M.hom (T.a c))) < 1 := fun b hb c hc ↦ by
    rw [← map_add, ← map_sub, T.valuation_hom_lt_one]
    exact T.a_add b hb c hc
  have hmul : ∀ b ∈ W, ∀ c ∈ W, (T.coarseRing M).valuation
      (M.hom (T.a (b * c)) - (M.hom (T.a b) * M.hom (T.a c))) < 1 := fun b hb c hc ↦ by
    rw [← map_mul, ← map_sub, T.valuation_hom_lt_one]
    exact T.a_mul b hb c hc
  let r : W → T.coarseRing M := fun b ↦ ⟨M.hom (T.a b), hmem b b.2⟩
  let ψ₀ : W →+* IsLocalRing.ResidueField (T.coarseRing M) := RingHom.mk'
    { toFun := fun b ↦ IsLocalRing.residue _ (r b)
      map_one' := (heq _ (one_mem _) h1).trans (map_one _)
      map_mul' := fun b c ↦ (heq _ (mul_mem (hmem b b.2) (hmem c c.2))
        (hmul b b.2 c c.2)).trans (map_mul _ (r b) (r c)) }
    fun b c ↦ (heq _ (add_mem (hmem b b.2) (hmem c c.2)) (hadd b b.2 c c.2)).trans
      (map_add _ (r b) (r c))
  have hp : ψ₀ ⟨p, natCast_mem _ p⟩ ≠ 0 := by
    have h2 : (⟨p, natCast_mem _ p⟩ : W) = (p : W) := Subtype.ext (by simp)
    have h3 : IsLocalRing.residue (T.coarseRing M) ⟨(p : M), natCast_mem _ p⟩ = p := by
      rw [← map_natCast (IsLocalRing.residue (T.coarseRing M))]
      exact congrArg _ (Subtype.ext (by simp))
    rw [h2, map_natCast, ← h3, Ne, residue_eq_zero_iff]
    exact (valuation_coarse_self (W := T.ring M) _ (natCast_ne_zero M)).not_lt
  obtain ⟨ψ, hψ⟩ := exists_coarse_lift (natCast_mem _ p) ψ₀ hp
  exact ⟨ψ, fun b hb ↦ ⟨le_coarse _ hb, hmem b hb, (hψ ⟨b, hb⟩).symm⟩⟩

omit [Fact p.Prime] [CharZero N] in
theorem valuation_a_natCast_mul (M : ElemExt N) {b : L} (hb : b ∈ W) (n m : ℕ) :
    (T.ring M).valuation (M.hom (T.a (m * b)) - m * M.hom (T.a b)) ≤
      (T.ring M).valuation ((p : M) ^ n) := by
  have hadd : ∀ b ∈ W, ∀ c ∈ W, (T.ring M).valuation
      (M.hom (T.a (b + c)) - (M.hom (T.a b) + M.hom (T.a c))) ≤
        (T.ring M).valuation ((p : M) ^ n) := fun b hb c hc ↦ by
    have := (T.valueLE_hom M _ _).mpr (T.a_add b hb c hc n)
    rwa [T.valueLE_iff, map_pow, map_natCast, map_sub, map_add] at this
  induction m with
  | zero =>
    have := hadd 0 (zero_mem _) 0 (zero_mem _)
    rw [add_zero, sub_add_cancel_left, Valuation.map_neg] at this
    simpa using this
  | succ m ih =>
    have h1 := hadd (m * b) (mul_mem (natCast_mem _ m) hb) b hb
    rw [show (((m + 1 : ℕ) : L)) * b = m * b + b by push_cast; ring,
      show M.hom (T.a (m * b + b)) - ((m + 1 : ℕ) : M) * M.hom (T.a b) =
        (M.hom (T.a (m * b + b)) - (M.hom (T.a (m * b)) + M.hom (T.a b))) +
          (M.hom (T.a (m * b)) - m * M.hom (T.a b)) by push_cast; ring]
    exact Valuation.map_add_le _ h1 ih

variable [CharZero L] (hpW : W.valuation (p : L) < 1)

omit [CharZero N] in
include hpW in
theorem residueHom_eq_zero {M : ElemExt N}
    {ψ : coarse W (p : L) (natCast_mem _ p) →+* IsLocalRing.ResidueField (T.coarseRing M)}
    (hψ : ∀ b ∈ W, Rel (coarse W (p : L) (natCast_mem _ p)) (T.coarseRing M) ψ b (M.hom (T.a b)))
    (hM : ∀ x : M, (T.coarseRing M).valuation x < 1 ↔ ∀ n : ℕ, ValueLE T.D M x (p ^ n))
    (b : coarse W (p : L) (natCast_mem _ p))
    (hb : (coarse W (p : L) (natCast_mem _ p)).valuation (b : L) < 1) : ψ b = 0 := by
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [valuation_coarse_lt_one_iff _ hp0 hpW] at hb
  have hbW : (b : L) ∈ W := by simpa using hb 0
  obtain ⟨h1, h2, h3⟩ := hψ b hbW
  refine h3.symm.trans ((residue_eq_zero_iff h2).mpr ((hM _).mpr fun n ↦ ?_))
  rw [T.valueLE_iff]
  have h4 := T.valuation_a_natCast_mul M (hb n) n (p ^ n)
  have h5 : ((p ^ n : ℕ) : L) * (b / p ^ n) = b := by
    push_cast; field_simp
  rw [h5] at h4
  have h6 : (T.ring M).valuation (((p ^ n : ℕ) : M) * M.hom (T.a (b / p ^ n))) ≤
      (T.ring M).valuation ((p : M) ^ n) := by
    rw [map_mul]
    push_cast
    refine mul_le_of_le_one_right zero_le ?_
    rw [ValuationSubring.valuation_le_one_iff, T.mem_ring]
    exact (ElemExt.iff_of_isRingFormula (α := Unit) T.isRingPredicate M fun _ ↦ T.a _).mpr
      (T.a_mem _ (hb n))
  have := Valuation.map_add_le _ h4 h6
  rwa [sub_add_cancel] at this

/-- `φ` agrees with `a` modulo all powers of `p`. -/
def IsApprox {M : ElemExt N} {F : Subfield L} (φ : F →+* M) : Prop :=
  ∀ b : F, (b : L) ∈ W → ∀ n : ℕ, ValueLE T.D M (φ b - M.hom (T.a b)) (p ^ n)

include hpW in
theorem isApprox_iff_good {M : ElemExt N}
    {ψ : coarse W (p : L) (natCast_mem _ p) →+* IsLocalRing.ResidueField (T.coarseRing M)}
    (hψ : ∀ b ∈ W, Rel (coarse W (p : L) (natCast_mem _ p)) (T.coarseRing M) ψ b (M.hom (T.a b)))
    {F : Subfield L} (φ : F →+* M) :
    T.IsApprox φ ↔ Good (coarse W (p : L) (natCast_mem _ p)) (T.coarseRing M) ψ φ := by
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hψ0 := T.residueHom_eq_zero hpW hψ fun x ↦ T.lt_one_iff M
  constructor
  · intro h
    have h1 : ∀ b : F, (b : L) ∈ W → Rel (coarse W (p : L) (natCast_mem _ p)) (T.coarseRing M) ψ
        b (φ b) := fun b hb ↦
      (hψ b hb).of_sub_lt hψ0 (by simp) ((T.lt_one_iff M).mpr (h b hb))
    rintro b ⟨n, hn⟩
    have h2 := h1 (p ^ n) (by push_cast; exact pow_mem (natCast_mem _ p) n)
    have h3 := h2.inv hψ0 (by
      push_cast
      rw [map_pow, valuation_coarse_self _ hp0, one_pow])
    have h4 := h3.mul (h1 (p ^ n * b) (by push_cast; exact hn))
    have h5 : (p : F) ≠ 0 := fun h ↦ hp0 (by simpa using congrArg Subtype.val h)
    have h6 : (((p ^ n : F) : L))⁻¹ * ((p ^ n * b : F) : L) = b := by
      push_cast; field_simp
    have h7 : (φ (p ^ n))⁻¹ * φ (p ^ n * b) = φ b := by
      rw [← map_inv₀, ← map_mul]
      congr 1
      field_simp
    rwa [h6, h7] at h4
  · intro h b hb
    have h1 := (h b (le_coarse _ hb)).sub (hψ b hb)
    rw [sub_self] at h1
    exact (T.lt_one_iff M).mp ((h1.lt_one_iff hψ0).mpr (by simp))

omit [Fact p.Prime] [CharZero N] [CharZero L] in
theorem IsApprox.trans {M : ElemExt N} {F : Subfield L} {φ : F →+* M} (h : T.IsApprox φ)
    (M' : ElemExt M) : T.IsApprox ((M.transHom M').comp φ) := fun b hb n ↦ by
  have := (T.valueLE_hom M' _ _).mpr (h b hb n)
  rw [map_pow, map_natCast, map_sub] at this
  exact this

variable {K : Type} [Field K] (i : K →+* L) (e : K →+* N)

/-- There is an embedding of `F` in an elementary extension of `N` that agrees with `a` modulo all
powers of `p`, and with a given homomorphism on `K`. -/
def Embeddable (F : Subfield L) : Prop :=
  ∃ (M : ElemExt N) (φ : F →+* M), T.IsApprox φ ∧ ∀ (κ : K) (h : i κ ∈ F), φ ⟨i κ, h⟩ = M.hom (e κ)

variable {i e}

omit [Fact p.Prime] [CharZero N] [CharZero L] in
theorem Embeddable.mono {F G : Subfield L} (hG : T.Embeddable i e G) (h : F ≤ G) :
    T.Embeddable i e F := by
  obtain ⟨M, φ, h1, h2⟩ := hG
  exact ⟨M, φ.comp (Subfield.inclusion h), fun b hb ↦ h1 ⟨b, h b.2⟩ hb, fun κ hκ ↦ h2 κ (h hκ)⟩

omit [Fact p.Prime] [CharZero N] [CharZero L] in
/-- Embeddability is of finite character, by compactness. -/
theorem embeddable_of_finite {F : Subfield L}
    (h : ∀ s : Finset F, ∃ G : Subfield L, T.Embeddable i e G ∧ (∀ κ, i κ ∈ G) ∧
      ∀ b ∈ s, (b : L) ∈ G) : T.Embeddable i e F := by
  classical
  let P : F × F × ℕ × K → ∀ (F' : Type) [Field F'], (N ⊕ F → F') → Prop :=
    fun q F' _ v ↦ (v (.inr (q.1 + q.2.1)) = v (.inr q.1) + v (.inr q.2.1) ∧
      v (.inr (q.1 * q.2.1)) = v (.inr q.1) * v (.inr q.2.1)) ∧ v (.inr 1) = 1 ∧
      ((q.1 : L) ∈ W → ValueLE T.D F' (v (.inr q.1) - v (.inl (T.a q.1))) (p ^ q.2.2.1)) ∧
      ∀ h : i q.2.2.2 ∈ F, v (.inr ⟨_, h⟩) = v (.inl (e q.2.2.2))
  obtain ⟨M, x, hx⟩ := ElemExt.exists_of_finite P
    (fun q ↦ by
      refine ((IsRingFormula.eq (.var _) (.add (.var _) (.var _))).and
        (.eq (.var _) (.mul (.var _) (.var _)))).and ((IsRingFormula.eq (.var _) .one).and
        (((IsRingFormula.const _).imp (T.isRingPredicate.valueLE (.sub (.var _) (.var _))
          (.pow (.natCast p) _))).and ?_))
      by_cases hκ : i q.2.2.2 ∈ F
      · exact (IsRingFormula.eq (.var (.inr ⟨_, hκ⟩)) (.var (.inl (e q.2.2.2)))).congr
          fun _ _ _ ↦ ⟨fun h _ ↦ h, fun h ↦ h hκ⟩
      · exact (IsRingFormula.const True).congr fun _ _ _ ↦
          ⟨fun _ h ↦ absurd h hκ, fun _ ↦ trivial⟩)
    (fun s ↦ by
      obtain ⟨G, ⟨M, φ, h1, h2⟩, hκ, hG⟩ := h (s.image (fun q ↦ q.1) ∪ s.image fun q ↦ q.2.1)
      let x : F → M := fun b ↦ if h : (b : L) ∈ G then φ ⟨b, h⟩ else 0
      have hx : ∀ (b : F) (h : (b : L) ∈ G), x b = φ ⟨b, h⟩ := fun b h ↦ dite_eq_left h
      refine ⟨M, x, fun q hq ↦ ?_⟩
      have hb : (q.1 : L) ∈ G := hG _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
      have hc : (q.2.1 : L) ∈ G := hG _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun q ↦ q.2.1) hq))
      refine ⟨⟨?_, ?_⟩, ?_, fun hW ↦ ?_, fun hF ↦ ?_⟩
      · change x _ = x _ + x _
        rw [hx _ hb, hx _ hc, hx _ (add_mem hb hc), ← map_add]; rfl
      · change x _ = x _ * x _
        rw [hx _ hb, hx _ hc, hx _ (mul_mem hb hc), ← map_mul]; rfl
      · change x _ = 1
        rw [hx 1 (one_mem G)]
        exact map_one φ
      · change ValueLE T.D M (x _ - M.hom _) _
        rw [hx _ hb]
        exact h1 _ hW _
      · change x _ = M.hom _
        rw [hx _ (hκ _)]
        exact h2 _ _)
  let φ : F →+* M := RingHom.mk'
    { toFun := x
      map_one' := (hx ⟨0, 0, 0, 0⟩).2.1
      map_mul' := fun b c ↦ (hx ⟨b, c, 0, 0⟩).1.2 } fun b c ↦ (hx ⟨b, c, 0, 0⟩).1.1
  exact ⟨M, φ, fun b hb n ↦ (hx ⟨b, 0, n, 0⟩).2.2.1 hb, fun κ hκ ↦ (hx ⟨0, 0, 0, κ⟩).2.2.2 hκ⟩

omit [Fact p.Prime] [CharZero N] [CharZero L] in
/-- The union of a chain of embeddable subfields is embeddable. -/
theorem embeddable_sSup {c : Set (Subfield L)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (h : ∀ G ∈ c, T.Embeddable i e G ∧ ∀ κ, i κ ∈ G) : T.Embeddable i e (sSup c) := by
  classical
  refine T.embeddable_of_finite fun s ↦ ?_
  suffices ∃ G ∈ c, ∀ b ∈ s, (b : L) ∈ G by
    obtain ⟨G, hG, hs⟩ := this
    exact ⟨G, (h G hG).1, (h G hG).2, hs⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨_, hne.some_mem, by simp⟩
  | insert b s _ ih =>
    obtain ⟨G, hG, hs⟩ := ih
    obtain ⟨G', hG', hb⟩ := (Subfield.mem_sSup_of_directedOn hne hc.directedOn).mp b.2
    rcases hc.total hG hG' with h1 | h1
    · refine ⟨G', hG', fun b' hb' ↦ ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact hb
      · exact h1 (hs b' hb')
    · refine ⟨G, hG, fun b' hb' ↦ ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact h1 hb
      · exact hs b' hb'

end Approximation

end SectionConjecture.Standard
