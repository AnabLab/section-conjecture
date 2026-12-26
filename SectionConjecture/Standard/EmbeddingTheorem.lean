import SectionConjecture.Standard.RingCompactness
import SectionConjecture.Standard.SimpleEmbedding
import SectionConjecture.Standard.ValuationRingFormula

/-!
# An embedding theorem for Henselian fields with a coarsening of residue characteristic zero

Let `W` be a Henselian valuation ring of a field `L` of characteristic zero, with `|p| < 1`, and let
`D` be a formula that defines a valuation ring with the same properties in each elementary extension
of the field `N`. An `Approximation` is a map `a : W → N` that is a homomorphism of rings modulo
`p ^ n` for all `n`. It induces a homomorphism between the residue fields of `W[1/p]` and of the
corresponding valuation ring in each elementary extension `M` of `N`.

We show (`Approximation.exists_ringHom`) that there is an embedding `φ` of `L` in an elementary
extension of `N` with `φ(b) ≡ a(b)` modulo all powers of `p`, for all `b ∈ W`. This is the embedding
theorem of Ax–Kochen and Ershov for the coarse valuations; see L. van den Dries, *Lectures on the
model theory of valued fields*, LNM 2111, for the case of residue characteristic zero. Instead of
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

/-- A formula `D` that defines a Henselian valuation ring in every elementary extension of `N`, and
a map `a` from the valuation ring `W` of `L` to that of `N` that is a homomorphism modulo `p ^ n`
for all `n`. -/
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

section Steps

variable {M : ElemExt N} {F : Subfield L} {φ : F →+* M}

/-- The coarse valuation ring of `L`. -/
local notation "𝒱" => coarse W (p : L) (natCast_mem W p)

include hpW

/-- An approximation compares values in the same way. -/
theorem IsApprox.lt_iff (hφ : T.IsApprox φ) (b c : F) :
    (T.coarseRing M).valuation (φ b) < (T.coarseRing M).valuation (φ c) ↔
      (𝒱).valuation (b : L) < (𝒱).valuation (c : L) := by
  obtain ⟨ψ, hψ⟩ := T.exists_residueHom M
  exact ((T.isApprox_iff_good hpW hψ φ).mp hφ).lt_iff
    (T.residueHom_eq_zero hpW hψ fun x ↦ T.lt_one_iff M) b c

omit hpW [CharZero N] [CharZero L] [Fact p.Prime] in
/-- An extension of an approximation shows that a bigger field is embeddable. -/
theorem embeddable_of_extension (hκ : ∀ κ, i κ ∈ F) (hφκ : ∀ κ, φ ⟨i κ, hκ κ⟩ = M.hom (e κ))
    {F' : Subfield L} (hF : F ≤ F') {φ' : F' →+* M} (hφ' : T.IsApprox φ')
    (h : ∀ a : F, φ' ⟨a, hF a.2⟩ = φ a) : T.Embeddable i e F' :=
  ⟨M, φ', hφ', fun κ _ ↦ (h ⟨i κ, hκ κ⟩).trans (hφκ κ)⟩

/-- If `x` has no best approximation in `F`, some element of an elementary extension of `M` has the
same approximations. -/
theorem exists_same_approximations (hφ : T.IsApprox φ) {x : L}
    (hclose : ∀ a : F, ∃ b : F, (𝒱).valuation (x - b) < (𝒱).valuation (x - a)) :
    ∃ (M' : ElemExt M) (y : M.trans M'), ∀ a b : F,
      (𝒱).valuation (x - b) < (𝒱).valuation (x - a) →
        (T.coarseRing (M.trans M')).valuation (y - M.transHom M' (φ b)) <
          (T.coarseRing (M.trans M')).valuation (M.transHom M' (φ b) - M.transHom M' (φ a)) := by
  classical
  have hsub : ∀ {a b c : F}, (𝒱).valuation (x - b) < (𝒱).valuation (x - a) →
      (𝒱).valuation ((b - a : F) : L) = (𝒱).valuation (x - a) := by
    intro a b c h
    push_cast
    rw [show (b - a : L) = (x - a) - (x - b) by ring]
    exact Valuation.map_sub_eq_of_lt_left _ h
  have hne : ∀ {a b : F}, (𝒱).valuation (x - b) < (𝒱).valuation (x - a) → φ b - φ a ≠ 0 := by
    intro a b h h0
    rw [sub_eq_zero] at h0
    rw [φ.injective h0] at h
    exact lt_irrefl _ h
  let P : F × F × ℕ → ∀ (F' : Type) [Field F'], (M ⊕ Unit → F') → Prop := fun q F' _ v ↦
    (𝒱).valuation (x - q.2.1) < (𝒱).valuation (x - q.1) →
      ValueLE T.D F' (v (.inr ()) - v (.inl (φ q.2.1)))
        (p ^ q.2.2 * (v (.inl (φ q.2.1)) - v (.inl (φ q.1))))
  obtain ⟨M', y, hy⟩ := ElemExt.exists_of_finite P
    (fun q ↦ (IsRingFormula.const _).imp (T.isRingPredicate.valueLE (.sub (.var _) (.var _))
      (.mul (.pow (.natCast p) _) (.sub (.var _) (.var _)))))
    (fun s ↦ by
      obtain ⟨c, hc⟩ : ∃ c : F, ∀ q ∈ s, (𝒱).valuation (x - c) < (𝒱).valuation (x - q.2.1) := by
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert q s _ ih =>
          obtain ⟨c, hc⟩ := ih
          obtain ⟨c', hc'⟩ := hclose q.2.1
          rcases le_total ((𝒱).valuation (x - c)) ((𝒱).valuation (x - c')) with h | h
          · exact ⟨c, fun r hr ↦ (Finset.mem_insert.mp hr).elim
              (fun h' ↦ h' ▸ h.trans_lt hc') (hc r)⟩
          · exact ⟨c', fun r hr ↦ (Finset.mem_insert.mp hr).elim
              (fun h' ↦ h' ▸ hc') fun h' ↦ h.trans_lt (hc r h')⟩
      refine ⟨ElemExt.refl M, fun _ ↦ φ c, fun q hq h ↦ ?_⟩
      have h1 := (hφ.lt_iff T hpW (c - q.2.1) (q.2.1 - q.1)).mpr (by
        rw [hsub (c := 0) h, hsub (c := 0) (hc q hq)]
        exact h)
      rw [map_sub φ, map_sub φ, T.lt_iff M (hne h)] at h1
      exact h1 q.2.2)
  refine ⟨M', y (), fun a b h ↦ (T.lt_iff (M.trans M') ?_).mpr fun n ↦ hy ⟨a, b, n⟩ h⟩
  rw [← map_sub]
  exact (_root_.map_ne_zero (M.transHom M')).mpr (hne h)

/-- If the value of `x` is not a value of `F`, some element of an elementary extension of `M` lies
in the same cut. -/
theorem exists_same_cut (hφ : T.IsApprox φ)
    (hdiv : ∀ a : F, a ≠ 0 → ∀ n : ℕ, n ≠ 0 → ∃ b : F, (𝒱).valuation (a : L) =
      (𝒱).valuation (b : L) ^ n) {x : L} :
    ∃ (M' : ElemExt M) (y : M.trans M'), y ≠ 0 ∧ ∀ c : F, c ≠ 0 →
      ((𝒱).valuation x < (𝒱).valuation (c : L) → (T.coarseRing (M.trans M')).valuation y <
        (T.coarseRing (M.trans M')).valuation (M.transHom M' (φ c))) ∧
      ((𝒱).valuation (c : L) < (𝒱).valuation x →
        (T.coarseRing (M.trans M')).valuation (M.transHom M' (φ c)) <
          (T.coarseRing (M.trans M')).valuation y) := by
  classical
  have hp0 := natCast_ne_zero (p := p) M
  let P : F × ℕ → ∀ (F' : Type) [Field F'], (M ⊕ Unit → F') → Prop := fun q F' _ v ↦
    v (.inr ()) ≠ 0 ∧ (q.1 ≠ 0 → ((𝒱).valuation x < (𝒱).valuation (q.1 : L) →
      ValueLE T.D F' (v (.inr ())) (p ^ q.2 * v (.inl (φ q.1)))) ∧
      ((𝒱).valuation (q.1 : L) < (𝒱).valuation x →
        ValueLE T.D F' (v (.inl (φ q.1))) (p ^ q.2 * v (.inr ()))))
  obtain ⟨M', y, hy⟩ := ElemExt.exists_of_finite P
    (fun q ↦ (IsRingFormula.eq (.var _) .zero).not.and ((IsRingFormula.const _).imp
      (((IsRingFormula.const _).imp (T.isRingPredicate.valueLE (.var _)
        (.mul (.pow (.natCast p) _) (.var _)))).and
      ((IsRingFormula.const _).imp (T.isRingPredicate.valueLE (.var _)
        (.mul (.pow (.natCast p) _) (.var _)))))))
    (fun s ↦ by
      let s₁ := s.filter fun q ↦ q.1 ≠ 0 ∧ (𝒱).valuation (q.1 : L) < (𝒱).valuation x
      let s₂ := s.filter fun q ↦ q.1 ≠ 0 ∧ (𝒱).valuation x < (𝒱).valuation (q.1 : L)
      suffices ∃ y : M, y ≠ 0 ∧ (∀ q ∈ s₁, ValueLE T.D M (φ q.1) (p ^ q.2 * y)) ∧
          ∀ q ∈ s₂, ValueLE T.D M y (p ^ q.2 * φ q.1) by
        obtain ⟨y, hy0, h1, h2⟩ := this
        exact ⟨ElemExt.refl M, fun _ ↦ y, fun q hq ↦ ⟨hy0, fun hq0 ↦
          ⟨fun h ↦ h2 q (Finset.mem_filter.mpr ⟨hq, hq0, h⟩),
            fun h ↦ h1 q (Finset.mem_filter.mpr ⟨hq, hq0, h⟩)⟩⟩⟩
      have hφ0 : ∀ {c : F}, c ≠ 0 → φ c ≠ 0 := fun h ↦ (_root_.map_ne_zero φ).mpr h
      rcases s₁.eq_empty_or_nonempty with h₁ | h₁ <;> rcases s₂.eq_empty_or_nonempty with h₂ | h₂
      · exact ⟨1, one_ne_zero, by simp [h₁], by simp [h₂]⟩
      · -- only upper bounds
        obtain ⟨q, hq, hmin⟩ := s₂.exists_min_image
          (fun q ↦ (T.ring M).valuation ((p : M) ^ q.2 * φ q.1)) h₂
        exact ⟨p ^ q.2 * φ q.1, mul_ne_zero (pow_ne_zero _ hp0)
          (hφ0 (Finset.mem_filter.mp hq).2.1), by simp [h₁], fun r hr ↦
          (T.valueLE_iff M _ _).mpr (hmin r hr)⟩
      · -- only lower bounds
        obtain ⟨q, hq, hmax⟩ := s₁.exists_max_image
          (fun q ↦ (T.ring M).valuation (φ q.1 / (p : M) ^ q.2)) h₁
        refine ⟨φ q.1 / p ^ q.2, div_ne_zero (hφ0 (Finset.mem_filter.mp hq).2.1)
          (pow_ne_zero _ hp0), fun r hr ↦ (T.valueLE_iff M _ _).mpr ?_, by simp [h₂]⟩
        have h3 := hmax r hr
        have h4 : 0 < (T.ring M).valuation ((p : M) ^ r.2) :=
          (Valuation.pos_iff _).mpr (pow_ne_zero _ hp0)
        rwa [map_div₀, div_le_iff₀ h4, ← map_mul, mul_comm (φ q.1 / _)] at h3
      · -- both
        obtain ⟨q₁, hq₁, hmax⟩ := s₁.exists_max_image (fun q ↦ (𝒱).valuation (q.1 : L)) h₁
        obtain ⟨q₂, hq₂, hmin⟩ := s₂.exists_min_image (fun q ↦ (𝒱).valuation (q.1 : L)) h₂
        obtain ⟨-, h10, h11⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨-, h20, h21⟩ := Finset.mem_filter.mp hq₂
        obtain ⟨b, hb⟩ := hdiv (q₁.1 * q₂.1) (mul_ne_zero h10 h20) 2 two_ne_zero
        have hlt := h11.trans h21
        have hpos : 0 < (𝒱).valuation (q₁.1 : L) :=
          (Valuation.pos_iff _).mpr fun h ↦ h10 (Subtype.ext h)
        have hpos' := hpos.trans hlt
        push_cast at hb
        rw [map_mul] at hb
        have hb1 : (𝒱).valuation (q₁.1 : L) < (𝒱).valuation (b : L) := by
          refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
          rw [← hb, pow_two]
          exact mul_lt_mul_of_pos_left hlt hpos
        have hb2 : (𝒱).valuation (b : L) < (𝒱).valuation (q₂.1 : L) := by
          refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
          rw [← hb, pow_two]
          exact mul_lt_mul_of_pos_right hlt hpos'
        have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
        refine ⟨φ b, hφ0 hb0, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · exact (T.lt_iff M (hφ0 hb0)).mp ((hφ.lt_iff T hpW q.1 b).mpr
            ((hmax q hq).trans_lt hb1)) q.2
        · exact (T.lt_iff M (hφ0 (Finset.mem_filter.mp hq).2.1)).mp ((hφ.lt_iff T hpW b q.1).mpr
            (hb2.trans_le (hmin q hq))) q.2)
  have hy0 : (y () : M') ≠ 0 := (hy ⟨0, 0⟩).1
  exact ⟨M', y (), hy0, fun c hc ↦
    ⟨fun h ↦ (T.lt_iff (M.trans M') ((_root_.map_ne_zero (M.transHom M')).mpr
      ((_root_.map_ne_zero φ).mpr hc))).mpr fun n ↦ ((hy ⟨c, n⟩).2 hc).1 h,
    fun h ↦ (T.lt_iff (M.trans M') hy0).mpr fun n ↦ ((hy ⟨c, n⟩).2 hc).2 h⟩⟩

theorem valuation_natCast {n : ℕ} (hn : n ≠ 0) : (𝒱).valuation (n : L) = 1 :=
  valuation_coarse_natCast Fact.out hpW _ hn

omit T [CharZero N] in
/-- If `F` has the residues of `L`, and the value group of `L` is divisible, every `s ∈ L` is an
`n`-th power up to a factor in `F`. -/
theorem exists_pow_eq_mul [HenselianLocalRing W]
    (hres : ∀ b ∈ 𝒱, ∃ c : F, (𝒱).valuation (b - c) < 1)
    (hdiv : ∀ a : L, a ≠ 0 → ∀ n : ℕ, n ≠ 0 → ∃ b : L, (𝒱).valuation a = (𝒱).valuation b ^ n)
    {s : L} (hs : s ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ (t : L) (d : F), t ≠ 0 ∧ d ≠ 0 ∧ t ^ n = d * s := by
  have hV := hasStableExtension_coarse W (natCast_mem W p)
  obtain ⟨u, hu⟩ := hdiv s hs n hn
  have hsv := (Valuation.pos_iff (𝒱).valuation).mpr hs
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow hn] at hu
    exact hsv.ne' hu
  have h1 : (𝒱).valuation (s / u ^ n) = 1 := by
    rw [map_div₀, map_pow, ← hu, div_self hsv.ne']
  obtain ⟨d, hd⟩ := hres (s / u ^ n) ((𝒱).mem_of_valuation_le_one _ h1.le)
  have hd1 : (𝒱).valuation (d : L) = 1 := by
    have := Valuation.map_sub_eq_of_lt_left (𝒱).valuation (hd.trans_eq h1.symm)
    rwa [sub_sub_cancel, h1] at this
  have hd0 : (d : L) ≠ 0 := fun h ↦ by rw [h, map_zero] at hd1; exact zero_ne_one hd1
  obtain ⟨w, hw, hw1⟩ := hV.exists_pow_eq (valuation_natCast hpW hn) (u := s / u ^ n / d) (by
    rw [div_sub_one hd0, map_div₀, hd1, div_one]; exact hd)
  have hun : u ^ n ≠ 0 := pow_ne_zero _ hu0
  have h2 : (u * w) ^ n = (d⁻¹ : F) * s := by
    rw [mul_pow, hw]; push_cast; field_simp
  refine ⟨u * w, d⁻¹, fun h ↦ ?_, inv_ne_zero fun h ↦ hd0 (by rw [h]; rfl), h2⟩
  rw [h, zero_pow hn, eq_comm, mul_eq_zero] at h2
  refine h2.elim (fun h3 ↦ ?_) hs
  push_cast at h3
  exact inv_ne_zero hd0 h3

/-- The subfields that we consider: embeddable, containing `K`, with divisible value group. -/
structure IsAdmissible (i : K →+* L) (e : K →+* N) (F : Subfield L) : Prop where
  embeddable : T.Embeddable i e F
  mem : ∀ κ, i κ ∈ F
  divisible : ∀ a : F, a ≠ 0 → ∀ n : ℕ, n ≠ 0 → ∃ b : F, (𝒱).valuation (a : L) =
    (𝒱).valuation (b : L) ^ n

omit hpW [Fact p.Prime] [CharZero N] [CharZero L] in
/-- An embeddable extension with the same values is admissible. -/
theorem IsAdmissible.of_values {T : Approximation p W N} (hF : T.IsAdmissible i e F)
    {F' : Subfield L} (h : F ≤ F') (hF' : T.Embeddable i e F')
    (hval : ∀ z ∈ F', z ≠ 0 → ∃ c : F, (𝒱).valuation z = (𝒱).valuation (c : L)) :
    T.IsAdmissible i e F' := by
  refine ⟨hF', fun κ ↦ h (hF.mem κ), fun a ha n hn ↦ ?_⟩
  have ha' : (a : L) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  obtain ⟨c, hc⟩ := hval a a.2 ha'
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [ZeroMemClass.coe_zero, map_zero, map_eq_zero] at hc
    exact ha' hc
  obtain ⟨b, hb⟩ := hF.divisible c hc0 n hn
  exact ⟨⟨b, h b.2⟩, hc.trans hb⟩

variable [HenselianLocalRing W]

/-- An admissible subfield can be enlarged by a given residue. -/
theorem IsAdmissible.exists_residue {T : Approximation p W N} (hF : T.IsAdmissible i e F) {r : L}
    (hr : r ∈ 𝒱) : ∃ F' : Subfield L, F ≤ F' ∧ T.IsAdmissible i e F' ∧
      ∃ x ∈ F', (𝒱).valuation (x - r) < 1 := by
  obtain ⟨M, φ, hφ, hκ⟩ := hF.embeddable
  obtain ⟨ψ, hψ⟩ := T.exists_residueHom M
  have hψ0 := T.residueHom_eq_zero hpW hψ fun x ↦ T.lt_one_iff M
  have := charZero M
  have := T.henselian M
  obtain ⟨F', h, φ', h1, h2, h3, h4⟩ := ((T.isApprox_iff_good hpW hψ φ).mp hφ).exists_residue hψ0
    (hasStableExtension_coarse W _) (hasStableExtension_coarse (T.ring M) _)
    (fun n hn ↦ valuation_natCast hpW hn) hr
  exact ⟨F', h, hF.of_values h (T.embeddable_of_extension hF.mem (fun κ ↦ hκ κ _) h
    ((T.isApprox_iff_good hpW hψ φ').mpr h1) h2) h4, h3⟩

/-- An admissible subfield with the residues of `L` can be enlarged to its relative algebraic
closure. -/
theorem IsAdmissible.exists_algebraic {T : Approximation p W N} (hF : T.IsAdmissible i e F)
    (hres : ∀ b ∈ 𝒱, ∃ c : F, (𝒱).valuation (b - c) < 1) :
    ∃ F' : Subfield L, F ≤ F' ∧ T.IsAdmissible i e F' ∧ ∀ x, IsAlgebraic F x → x ∈ F' := by
  obtain ⟨M, φ, hφ, hκ⟩ := hF.embeddable
  obtain ⟨ψ, hψ⟩ := T.exists_residueHom M
  have hψ0 := T.residueHom_eq_zero hpW hψ fun x ↦ T.lt_one_iff M
  have := charZero M
  have := T.henselian M
  obtain ⟨F', h, φ', h1, h2, h3⟩ := ((T.isApprox_iff_good hpW hψ φ).mp hφ).exists_algebraic hψ0
    (hasStableExtension_coarse W _) (hasStableExtension_coarse (T.ring M) _)
    (fun n hn ↦ valuation_natCast hpW hn) hres hF.divisible
  refine ⟨F', h, hF.of_values h (T.embeddable_of_extension hF.mem (fun κ ↦ hκ κ _) h
    ((T.isApprox_iff_good hpW hψ φ').mpr h1) h2) fun z hz hz0 ↦ ?_, fun x hx ↦ (h3 x).mpr hx⟩
  obtain ⟨f, hf, hfz⟩ := (h3 z).mp hz
  exact exists_valuation_eq_of_algebraic hF.divisible hf hfz hz0

/-- An admissible subfield that is relatively algebraically closed can be enlarged by an element
without a best approximation. -/
theorem IsAdmissible.exists_immediate {T : Approximation p W N} (hF : T.IsAdmissible i e F)
    (halg : ∀ z : L, IsAlgebraic F z → z ∈ F) {x : L} (hx : x ∉ F)
    (hclose : ∀ a : F, ∃ b : F, (𝒱).valuation (x - b) < (𝒱).valuation (x - a)) :
    ∃ F' : Subfield L, F ≤ F' ∧ T.IsAdmissible i e F' ∧ x ∈ F' := by
  obtain ⟨M₀, φ₀, hφ₀, hκ₀⟩ := hF.embeddable
  obtain ⟨M', y, hy⟩ := T.exists_same_approximations hpW hφ₀ hclose
  let M := M₀.trans M'
  let φ : F →+* M := (M₀.transHom M').comp φ₀
  have hφ : T.IsApprox φ := hφ₀.trans T M'
  have hκ : ∀ κ, φ ⟨i κ, hF.mem κ⟩ = M.hom (e κ) := fun κ ↦
    congrArg (M₀.transHom M') (hκ₀ κ _)
  obtain ⟨ψ, hψ⟩ := T.exists_residueHom M
  have hψ0 := T.residueHom_eq_zero hpW hψ fun x ↦ T.lt_one_iff M
  have := T.henselian M
  obtain ⟨F', h, φ', h1, h2, h3, h4⟩ :=
    ((T.isApprox_iff_good hpW hψ φ).mp hφ).exists_immediate hψ0
      (hasStableExtension_coarse W _) (hasStableExtension_coarse (T.ring M) _)
      (fun n hn ↦ valuation_natCast hpW hn) halg hx hclose hy
  exact ⟨F', h, hF.of_values h (T.embeddable_of_extension hF.mem hκ h
    ((T.isApprox_iff_good hpW hψ φ').mpr h1) h2) h4, h3⟩

omit [HenselianLocalRing W] in
/-- An admissible subfield can be enlarged by an element `x` with a new value, but the result need
not be admissible. -/
theorem IsAdmissible.exists_value {T : Approximation p W N} (hF : T.IsAdmissible i e F) {x : L}
    (hx0 : x ≠ 0) (hx : ∀ c : F, (𝒱).valuation x ≠ (𝒱).valuation (c : L)) :
    ∃ F' : Subfield L, F ≤ F' ∧ T.Embeddable i e F' ∧ x ∈ F' ∧ ∀ z ∈ F', z ≠ 0 →
      ∃ (c : F) (m : ℤ), c ≠ 0 ∧ (𝒱).valuation z = (𝒱).valuation (c * x ^ m) := by
  obtain ⟨M₀, φ₀, hφ₀, hκ₀⟩ := hF.embeddable
  obtain ⟨M', y, hy0, hy⟩ := T.exists_same_cut hpW hφ₀ hF.divisible (x := x)
  let M := M₀.trans M'
  let φ : F →+* M := (M₀.transHom M').comp φ₀
  have hφ : T.IsApprox φ := hφ₀.trans T M'
  have hκ : ∀ κ, φ ⟨i κ, hF.mem κ⟩ = M.hom (e κ) := fun κ ↦
    congrArg (M₀.transHom M') (hκ₀ κ _)
  obtain ⟨ψ, hψ⟩ := T.exists_residueHom M
  have hψ0 := T.residueHom_eq_zero hpW hψ fun x ↦ T.lt_one_iff M
  obtain ⟨F', h, φ', h1, h2, h3, h4⟩ :=
    ((T.isApprox_iff_good hpW hψ φ).mp hφ).exists_value hψ0 hF.divisible hx0 hy0 hx
      (fun c hc ↦ (hy c hc).1) fun c hc ↦ (hy c hc).2
  exact ⟨F', h, T.embeddable_of_extension hF.mem hκ h
    ((T.isApprox_iff_good hpW hψ φ').mpr h1) h2, h3, h4⟩

/-- An admissible subfield with the residues of `L` can be enlarged by an element with a new value.
We adjoin a divisible system `x = t₀, t₁, …`, where `t_{k+1} ^ (k+1)` is `t_k` up to a factor in
`F`. -/
theorem IsAdmissible.exists_value' {T : Approximation p W N} (hF : T.IsAdmissible i e F)
    (hres : ∀ b ∈ 𝒱, ∃ c : F, (𝒱).valuation (b - c) < 1)
    (hdiv : ∀ a : L, a ≠ 0 → ∀ n : ℕ, n ≠ 0 → ∃ b : L, (𝒱).valuation a = (𝒱).valuation b ^ n)
    {x : L} (hx0 : x ≠ 0) (hx : ∀ c : F, (𝒱).valuation x ≠ (𝒱).valuation (c : L)) :
    ∃ F' : Subfield L, F ≤ F' ∧ T.IsAdmissible i e F' ∧ x ∈ F' := by
  -- the divisible system
  have hstep : ∀ (k : ℕ) (s : {s : L // s ≠ 0}), ∃ t : {s : L // s ≠ 0}, ∃ d : F, d ≠ 0 ∧
      (t : L) ^ (k + 1) = d * s := fun k s ↦ by
    obtain ⟨t, d, h1, h2, h3⟩ := exists_pow_eq_mul hpW hres hdiv s.2 (Nat.succ_ne_zero k)
    exact ⟨⟨t, h1⟩, d, h2, h3⟩
  choose f d hd hf using hstep
  let t' : ℕ → {s : L // s ≠ 0} := fun k ↦ Nat.rec ⟨x, hx0⟩ f k
  let t : ℕ → L := fun k ↦ (t' k).1
  have ht0 : t 0 = x := rfl
  have htne : ∀ k, t k ≠ 0 := fun k ↦ (t' k).2
  have ht : ∀ k, ∃ d : F, d ≠ 0 ∧ t (k + 1) ^ (k + 1) = d * t k := fun k ↦ ⟨_, hd k _, hf k _⟩
  clear_value t
  clear t' hd hf f d
  have hnew : ∀ k, ∀ c : F, (𝒱).valuation (t k) ≠ (𝒱).valuation (c : L) := by
    intro k
    induction k with
    | zero => rw [ht0]; exact hx
    | succ k ih =>
      intro c hc
      obtain ⟨d, hd, h⟩ := ht k
      have hd' : (d : L) ≠ 0 := fun h ↦ hd (Subtype.ext h)
      refine ih (c ^ (k + 1) / d) ?_
      push_cast
      rw [map_div₀, map_pow, ← hc, ← map_pow, h, ← map_div₀, mul_div_cancel_left₀ _ hd']
  choose G' hFG' hG' htG' hvG' using fun k ↦ hF.exists_value hpW (htne k) (hnew k)
  let G : ℕ → Subfield L := fun k ↦ Subfield.closure (insert (t k) (F : Set L))
  have hFG : ∀ k, F ≤ G k := fun k a ha ↦ Subfield.subset_closure (Set.mem_insert_of_mem _ ha)
  have htG : ∀ k, t k ∈ G k := fun k ↦ Subfield.subset_closure (Set.mem_insert _ _)
  have hGle : ∀ k (F' : Subfield L), F ≤ F' → t k ∈ F' → G k ≤ F' := fun k F' h h' ↦
    Subfield.closure_le.mpr (Set.insert_subset h' h)
  have hGG' : ∀ k, G k ≤ G' k := fun k ↦ hGle k _ (hFG' k) (htG' k)
  have hmono : Monotone G := monotone_nat_of_le_succ fun k ↦ hGle k _ (hFG _) (by
    obtain ⟨d, hd, h⟩ := ht k
    have hd' : (d : L) ≠ 0 := fun h ↦ hd (Subtype.ext h)
    rw [show t k = t (k + 1) ^ (k + 1) / d by rw [h, mul_div_cancel_left₀ _ hd']]
    exact div_mem (pow_mem (htG _) _) (hFG _ d.2))
  have hchain : IsChain (· ≤ ·) (Set.range G) := hmono.isChain_range
  have hmem : ∀ z, z ∈ sSup (Set.range G) ↔ ∃ k, z ∈ G k := fun z ↦ by
    rw [Subfield.mem_sSup_of_directedOn (Set.range_nonempty G) hchain.directedOn]
    simp
  have hle : ∀ k, G k ≤ sSup (Set.range G) := fun k ↦ le_sSup ⟨k, rfl⟩
  -- values of `t k` in terms of a later one
  have hlater : ∀ k j, k ≤ j → ∃ (a : F) (m : ℕ), a ≠ 0 ∧ t k = a * t j ^ m := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact ⟨1, 1, one_ne_zero, by simp⟩
    | succ j _ ih =>
      obtain ⟨a, m, ha, h⟩ := ih
      obtain ⟨d, hd, h'⟩ := ht j
      have hd' : (d : L) ≠ 0 := fun h ↦ hd (Subtype.ext h)
      refine ⟨a / d ^ m, (j + 1) * m, div_ne_zero ha (pow_ne_zero _ hd), ?_⟩
      rw [h, pow_mul, h', mul_pow]
      push_cast
      field_simp
  have hroot : ∀ k n, n ≠ 0 → ∃ w ∈ sSup (Set.range G),
      (𝒱).valuation (t k) = (𝒱).valuation w ^ n := by
    intro k n hn
    have hpos : 0 < n * (k + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hn) k.succ_pos
    obtain ⟨j, hj⟩ : ∃ j, n * (k + 1) = j + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hkj : k ≤ j := by
      have : 1 * (k + 1) ≤ n * (k + 1) := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hn)
      omega
    obtain ⟨a, m, ha, h⟩ := hlater k j hkj
    obtain ⟨d, hd, h'⟩ := ht j
    have hd' : (d : L) ≠ 0 := fun h ↦ hd (Subtype.ext h)
    obtain ⟨b, hb⟩ := hF.divisible (a / d ^ m) (div_ne_zero ha (pow_ne_zero _ hd)) n hn
    refine ⟨b * t (j + 1) ^ ((k + 1) * m), mul_mem (hle 0 (hFG 0 b.2))
      (pow_mem (hle _ (htG _)) _), ?_⟩
    have h2 : t k = ((a / d ^ m : F) : L) * (t (j + 1) ^ ((k + 1) * m)) ^ n := by
      rw [← pow_mul, show (k + 1) * m * n = (j + 1) * m by rw [← hj]; ring, pow_mul, h', mul_pow, h]
      push_cast
      field_simp
    rw [h2, map_mul, hb, map_mul, mul_pow, map_pow _ (t (j + 1) ^ _)]
  refine ⟨sSup (Set.range G), (hFG 0).trans (hle 0), ⟨?_, fun κ ↦ hle 0 (hFG 0 (hF.mem κ)), ?_⟩,
    hle 0 (ht0 ▸ htG 0)⟩
  · refine T.embeddable_sSup hchain (Set.range_nonempty G) ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(hG' k).mono T (hGG' k), fun κ ↦ hFG k (hF.mem κ)⟩
  · intro a ha n hn
    have ha' : (a : L) ≠ 0 := fun h ↦ ha (Subtype.ext h)
    obtain ⟨k, hk⟩ := (hmem a).mp a.2
    obtain ⟨c, m, hc, h⟩ := hvG' k a (hGG' k hk) ha'
    obtain ⟨b, hb⟩ := hF.divisible c hc n hn
    obtain ⟨w, hw, hw'⟩ := hroot k n hn
    refine ⟨⟨b * w ^ m, mul_mem (hle 0 (hFG 0 b.2)) (zpow_mem hw m)⟩, ?_⟩
    rw [h, map_mul, map_zpow₀, hb, hw', map_mul, map_zpow₀, mul_pow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_natCast, zpow_comm]

/-- **The embedding theorem.** If the value groups of `K` and `L` are divisible for the coarse
valuations, and `a` agrees with `e` on `K`, some embedding of `L` in an elementary extension of `N`
agrees with `a` modulo all powers of `p`, and with `e` on `K`. -/
theorem exists_ringHom
    (hdiv : ∀ a : L, a ≠ 0 → ∀ n : ℕ, n ≠ 0 → ∃ b : L, (𝒱).valuation a = (𝒱).valuation b ^ n)
    (hdivK : ∀ a : K, a ≠ 0 → ∀ n : ℕ, n ≠ 0 → ∃ b : K, (𝒱).valuation (i a) =
      (𝒱).valuation (i b) ^ n)
    (hae : ∀ κ, i κ ∈ W → ∀ n : ℕ, ValueLE T.D N (e κ - T.a (i κ)) (p ^ n)) :
    ∃ (M : ElemExt N) (φ : L →+* M), (∀ κ, φ (i κ) = M.hom (e κ)) ∧
      ∀ b ∈ W, ∀ n : ℕ, ValueLE T.D M (φ b - M.hom (T.a b)) (p ^ n) := by
  -- the subfield `K` is admissible
  have hK : T.IsAdmissible i e i.fieldRange := by
    let θ : i.fieldRange →+* K := i.rangeRestrictFieldEquiv.symm
    have hθ : ∀ b, i (θ b) = b := fun b ↦
      congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply b)
    refine ⟨⟨ElemExt.refl N, e.comp θ, fun b hb n ↦ ?_, fun κ h ↦ ?_⟩, fun κ ↦ ⟨κ, rfl⟩,
      fun a ha n hn ↦ ?_⟩
    · have := hae (θ b) (by rwa [hθ]) n
      rw [hθ] at this
      exact this
    · exact congrArg e (i.injective (hθ ⟨i κ, h⟩))
    · obtain ⟨b, hb⟩ := hdivK (θ a) ((_root_.map_ne_zero θ).mpr ha) n hn
      exact ⟨⟨i b, b, rfl⟩, by rw [← hb, hθ]⟩
  obtain ⟨F, -, hF, hmax⟩ := zorn_le_nonempty₀ {F | T.IsAdmissible i e F}
    (fun c hc hchain G hG ↦ by
      have hne : c.Nonempty := ⟨G, hG⟩
      refine ⟨sSup c, ⟨T.embeddable_sSup hchain hne fun G hG ↦ ⟨(hc hG).embeddable, (hc hG).mem⟩,
        fun κ ↦ le_sSup hG ((hc hG).mem κ), fun a ha n hn ↦ ?_⟩, fun G hG ↦ le_sSup hG⟩
      obtain ⟨G', hG', haG⟩ := (Subfield.mem_sSup_of_directedOn hne hchain.directedOn).mp a.2
      obtain ⟨b, hb⟩ := (hc hG').divisible ⟨a, haG⟩
        (fun h ↦ ha (Subtype.ext (congrArg (Subtype.val : G' → L) h))) n hn
      exact ⟨⟨b, le_sSup hG' b.2⟩, hb⟩) _ hK
  replace hF : T.IsAdmissible i e F := hF
  replace hmax : ∀ F' : Subfield L, F ≤ F' → T.IsAdmissible i e F' → F' ≤ F :=
    fun F' h h' ↦ hmax h' h
  have hres : ∀ b ∈ 𝒱, ∃ c : F, (𝒱).valuation (b - c) < 1 := by
    intro b hb
    obtain ⟨F', h, h', x, hx, hxb⟩ := hF.exists_residue hpW hb
    exact ⟨⟨x, hmax F' h h' hx⟩, by rwa [Valuation.map_sub_swap]⟩
  have halg : ∀ z : L, IsAlgebraic F z → z ∈ F := by
    intro z hz
    obtain ⟨F', h, h', hF'⟩ := hF.exists_algebraic hpW hres
    exact hmax F' h h' (hF' z hz)
  have htop : ∀ x : L, x ∈ F := by
    intro x
    by_contra hx
    by_cases hclose : ∀ a : F, ∃ b : F, (𝒱).valuation (x - b) < (𝒱).valuation (x - a)
    · obtain ⟨F', h, h', hF'⟩ := hF.exists_immediate hpW halg hx hclose
      exact hx (hmax F' h h' hF')
    push Not at hclose
    obtain ⟨a, ha⟩ := hclose
    have hxa : x - a ≠ 0 := fun h ↦ hx (by rw [sub_eq_zero.mp h]; exact a.2)
    obtain ⟨F', h, h', hF'⟩ := hF.exists_value' hpW hres hdiv hxa fun c hc ↦ by
      -- otherwise `x - a` is close to `c d` for some `d ∈ F`
      have hcv : 0 < (𝒱).valuation (c : L) := hc ▸ (Valuation.pos_iff _).mpr hxa
      have hc0 : (c : L) ≠ 0 := (Valuation.pos_iff _).mp hcv
      obtain ⟨d, hd⟩ := hres ((x - a) / c) ((𝒱).mem_of_valuation_le_one _ (by
        rw [map_div₀, hc, div_self hcv.ne']))
      refine (ha (a + c * d)).not_gt ?_
      rw [show x - ((a + c * d : F) : L) = c * ((x - a) / c - d) by push_cast; field_simp; ring,
        map_mul, hc]
      exact mul_lt_of_lt_one_right hcv hd
    refine hx ?_
    have := add_mem (hmax F' h h' hF') a.2
    rwa [sub_add_cancel] at this
  obtain ⟨M, φ, h1, h2⟩ := hF.embeddable
  let ι : L →+* F := (RingHom.id L).codRestrict F htop
  exact ⟨M, φ.comp ι, fun κ ↦ h2 κ _, fun b hb n ↦ h1 (ι b) hb n⟩

end Steps

end Approximation

end SectionConjecture.Standard
