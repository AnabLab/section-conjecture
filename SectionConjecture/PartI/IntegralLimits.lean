import SectionConjecture.Foundations.CpExtensions

/-!
# Limits in the integers of closed subfields of `ℂ_p`

For the diagonal argument in draft §2, Lemma 2.5, the congruences are measured
in the ambient ring of integers modulo successive powers of `p`. Closedness
keeps the unique limit in the original subfield.
-/

namespace SectionConjecture.LocalCover

open CpExt Filter Topology

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (E : IntermediateField k ℂ_[p])

/-- The inclusion of the integers of `E` into the integers of `ℂ_p`. -/
noncomputable def intSubringToPadicComplexInt : intSubring p E →+* PadicComplexInt p :=
  ((E.val : E →+* ℂ_[p]).comp (intSubring p E).subtype).codRestrict
    (PadicComplexInt p).toSubring fun x => x.property

/-- Reduction of an integer of `E` into the integers of `ℂ_p` modulo `p^(i+1)`. -/
noncomputable def intSubringReduction (i : ℕ) :
    intSubring p E →+* (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) :=
  (Ideal.Quotient.mk _).comp (intSubringToPadicComplexInt p E)

private theorem mem_padicComplexInt_iff_norm (x : ℂ_[p]) :
    x ∈ PadicComplexInt p ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (Γ₀ := NNReal)).symm

private theorem mem_span_padicComplexInt_pow_iff (n : ℕ) (x : PadicComplexInt p) :
    x ∈ Ideal.span {(p : PadicComplexInt p) ^ n} ↔ ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
    have he : (x : ℂ_[p]) = (p : ℂ_[p]) ^ n * (y : ℂ_[p]) := by
      simpa using congrArg (algebraMap (PadicComplexInt p) ℂ_[p]) hy
    rw [he, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) ((mem_padicComplexInt_iff_norm p _).mp y.property)
  · intro hx
    have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hy : (x : ℂ_[p]) / (p : ℂ_[p]) ^ n ∈ PadicComplexInt p := by
      rw [mem_padicComplexInt_iff_norm, norm_div, norm_pow,
        div_le_iff₀ (pow_pos (norm_pos_iff.mpr hp) n), one_mul]
      exact hx
    refine Ideal.mem_span_singleton.mpr ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    change (x : ℂ_[p]) = (p : ℂ_[p]) ^ n * ((x : ℂ_[p]) / (p : ℂ_[p]) ^ n)
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hp)]

private theorem intSubringReduction_eq_iff_norm {i : ℕ} {a b : intSubring p E} :
    intSubringReduction p E i a = intSubringReduction p E i b ↔
      ‖((a : E) : ℂ_[p]) - ((b : E) : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ (i + 1) := by
  rw [intSubringReduction, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq,
    mem_span_padicComplexInt_pow_iff]
  rfl

/-- A sequence of integers in a closed subfield of `ℂ_p` whose consecutive terms agree modulo
`p^(i+1)` has a unique simultaneous lift of those reductions. This is the completeness step
in §2 of the draft, at the passage to the unramified limit. -/
theorem existsUnique_intSubringReduction_limit (hE : IsClosed (E : Set ℂ_[p]))
    (s : ℕ → intSubring p E)
    (hs : ∀ i, intSubringReduction p E i (s (i + 1)) = intSubringReduction p E i (s i)) :
    ∃! a : intSubring p E, ∀ i, intSubringReduction p E i a = intSubringReduction p E i (s i) := by
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    have he : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
      rw [← PadicComplex.norm_extends']
      congr 1
      exact (map_natCast (algebraMap ℚ_[p] ℂ_[p]) p).symm
    rw [he, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpow : Tendsto (fun i : ℕ => ‖(p : ℂ_[p])‖ ^ (i + 1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const ‖(p : ℂ_[p])‖
  have hstable {i j : ℕ} (hij : i ≤ j) :
      intSubringReduction p E i (s j) = intSubringReduction p E i (s i) := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      refine Eq.trans ?_ ih
      apply Ideal.Quotient.eq.mpr
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.succ_le_succ hij))
        (Ideal.Quotient.eq.mp (hs j))
  let u (i : ℕ) : ℂ_[p] := ((s i : E) : ℂ_[p])
  have hd {i j : ℕ} (hij : i ≤ j) : ‖u j - u i‖ ≤ ‖(p : ℂ_[p])‖ ^ (i + 1) :=
    (intSubringReduction_eq_iff_norm p E).mp (hstable hij)
  have hc : CauchySeq u := cauchySeq_of_le_tendsto_0' _ (fun i j hij => by
    rw [dist_comm, dist_eq_norm]
    exact hd hij) hpow
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have haE : a ∈ E := hE.mem_of_tendsto ha (Eventually.of_forall fun i => (s i : E).property)
  have ha₁ : ‖a‖ ≤ 1 := le_of_tendsto_of_tendsto' ha.norm tendsto_const_nhds fun i =>
    (mem_padicComplexInt_iff_norm p (u i)).mp (s i).property
  let a' : intSubring p E := ⟨⟨a, haE⟩, (mem_padicComplexInt_iff_norm p a).mpr ha₁⟩
  have hred (i : ℕ) : intSubringReduction p E i a' = intSubringReduction p E i (s i) := by
    apply (intSubringReduction_eq_iff_norm p E).mpr
    exact le_of_tendsto_of_tendsto (ha.sub_const (u i)).norm tendsto_const_nhds
      ((eventually_ge_atTop i).mono fun _ hj => hd hj)
  refine ⟨a', hred, fun b hb => ?_⟩
  have hzero : ‖((b : E) : ℂ_[p]) - a‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hpow fun i =>
      (intSubringReduction_eq_iff_norm p E).mp ((hb i).trans (hred i).symm)
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))))

/-- Inclusion of the integers of a subfield into the integers of `ℂ_p` reflects units:
membership of an inverse in the smaller valuation ring is defined by the comap. -/
theorem isLocalHom_intSubringToPadicComplexInt : IsLocalHom (intSubringToPadicComplexInt p E) := by
  refine ⟨fun x hx ↦ ?_⟩
  by_contra hu
  have hsrc : (x : E) ∈ (intSubring p E).nonunits :=
    ValuationSubring.coe_mem_nonunits_iff.mpr hu
  have htar : ((intSubringToPadicComplexInt p E x) : ℂ_[p]) ∈ (PadicComplexInt p).nonunits := by
    change E.val (x : E) ∈ (PadicComplexInt p).nonunits
    rw [ValuationSubring.mem_nonunits_iff_or] at hsrc ⊢
    rcases hsrc with hzero | hinv
    · exact Or.inl (hzero ▸ map_zero E.val)
    · refine Or.inr fun hxinv ↦ hinv ?_
      change E.val ((x : E)⁻¹) ∈ PadicComplexInt p
      rwa [map_inv₀]
  exact (ValuationSubring.coe_mem_nonunits_iff.mp htar) hx

/-- The quotient of the integers of `ℂ_p` by a positive power of `p` is nontrivial. -/
private theorem nontrivial_padicComplexInt_mod
    (hp : (p : PadicComplexInt p) ∈ IsLocalRing.maximalIdeal (PadicComplexInt p)) (i : ℕ) :
    Nontrivial (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) := by
  have hle : Ideal.span {(p : PadicComplexInt p) ^ (i + 1)} ≤
      IsLocalRing.maximalIdeal (PadicComplexInt p) := by
    refine Ideal.span_le.mpr ?_
    rintro _ rfl
    exact (IsLocalRing.maximalIdeal _).pow_mem_of_mem
      hp _ (Nat.succ_pos i)
  exact Ideal.Quotient.nontrivial_iff.mpr
    ((hle.trans_lt (IsLocalRing.maximalIdeal.isMaximal _).lt_top).ne)

/-- The quotient of the integers of `ℂ_p` by a positive power of `p` is a local ring. -/
theorem isLocalRing_padicComplexInt_mod
    (hp : (p : PadicComplexInt p) ∈ IsLocalRing.maximalIdeal (PadicComplexInt p)) (i : ℕ) :
    IsLocalRing (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) := by
  let : Nontrivial (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) :=
    nontrivial_padicComplexInt_mod p hp i
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- Reduction of integers from a subfield of `ℂ_p` modulo a positive power of `p`
is a local homomorphism. -/
theorem isLocalHom_intSubringReduction
    (hp : (p : PadicComplexInt p) ∈ IsLocalRing.maximalIdeal (PadicComplexInt p)) (i : ℕ) :
    IsLocalHom (intSubringReduction p E i) := by
  let : Nontrivial (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ (i + 1)}) :=
    nontrivial_padicComplexInt_mod p hp i
  let : IsLocalHom (intSubringToPadicComplexInt p E) := isLocalHom_intSubringToPadicComplexInt p E
  let : IsLocalHom (Ideal.Quotient.mk (Ideal.span {(p : PadicComplexInt p) ^ (i + 1)})) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  exact RingHom.isLocalHom_comp _ _

end SectionConjecture.LocalCover
